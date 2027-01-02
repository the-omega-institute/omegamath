import Lean

/-!
# Cached data in stored expressions

Lean stores a hash in every name, and a hash and some flags in every universe level and expression.
One flag says, for example, that the expression contains a universe parameter. The kernel relies on
these values. If one flag in a compiled file is wrong, a later module can prove every proposition.

So compute the value of each stored node again from its parts and compare. Lean computes the value
of a node from the stored values of its children. If every node passes, all values are right, by
induction on the size of the nodes. The order of the visits does not matter.

* A name with a wrong hash is another name to the kernel, but prints like the right one. A theorem
  could then speak about another constant than the one that a reader sees.
* A number has one normal form, and the runtime compares numbers in that form only. To the kernel, a
  5 in the form of a large number differs from 5, which again proves every proposition.
* A string has no stored hash. The expression or the name around it has one, and the kernel compares
  and reads strings by their bytes.

What remains trusted is the memory layout of the file: constructor tags, object headers, sizes and
pointers. Names in binders and metadata are not compared, since the kernel does not use them. Neither
are the entries of environment extensions, which the kernel does not read.
-/

open Lean

namespace OmegaChecks.StoredData

/-! Each function makes one new node. They have to stay separate functions. Where a node was just taken
apart, the compiler uses it in place of a new one with the same parts, and nothing would be compared. -/

@[noinline] private def strHash (p : Name) (s : String) : UInt64 := (Name.str p s).hash
@[noinline] private def numHash (p : Name) (i : Nat) : UInt64 := (Name.num p i).hash
@[noinline] private def succData (u : Level) : Level.Data := (Level.succ u).data
@[noinline] private def maxData (u v : Level) : Level.Data := (Level.max u v).data
@[noinline] private def imaxData (u v : Level) : Level.Data := (Level.imax u v).data
@[noinline] private def paramData (n : Name) : Level.Data := (Level.param n).data
@[noinline] private def levelMVarData (n : LMVarId) : Level.Data := (Level.mvar n).data
@[noinline] private def bvarData (i : Nat) : Expr.Data := (Expr.bvar i).data
@[noinline] private def fvarData (n : FVarId) : Expr.Data := (Expr.fvar n).data
@[noinline] private def mvarData (n : MVarId) : Expr.Data := (Expr.mvar n).data
@[noinline] private def sortData (u : Level) : Expr.Data := (Expr.sort u).data
@[noinline] private def constData (n : Name) (us : List Level) : Expr.Data := (Expr.const n us).data
@[noinline] private def appData (f a : Expr) : Expr.Data := (Expr.app f a).data
@[noinline] private def lamData (n : Name) (t b : Expr) (i : BinderInfo) : Expr.Data := (Expr.lam n t b i).data
@[noinline] private def forallData (n : Name) (t b : Expr) (i : BinderInfo) : Expr.Data := (Expr.forallE n t b i).data
@[noinline] private def letData (n : Name) (t v b : Expr) (c : Bool) : Expr.Data := (Expr.letE n t v b c).data
@[noinline] private def litData (l : Literal) : Expr.Data := (Expr.lit l).data
@[noinline] private def mdataData (m : MData) (e : Expr) : Expr.Data := (Expr.mdata m e).data
@[noinline] private def projData (n : Name) (i : Nat) (e : Expr) : Expr.Data := (Expr.proj n i e).data

/-- The same number in normal form, since it is put together again from words of 32 bits. -/
@[noinline] private partial def again (n : Nat) (shift sum : Nat := 0) : Nat :=
  let sum := sum + (n % 2^32) <<< shift
  if n < 2^32 then sum else again (n >>> 32) (shift + 32) sum

private def normal (n : Nat) : Bool := n == again n

/-- The nodes of one type: the addresses that were met, and the nodes that still have to be compared.
Explicit stacks keep a deep expression from using up the stack of the program. Each type has its own
addresses, since a file could use one object both as a name and as a level. -/
private structure Nodes (α : Type) where
  seen : Std.HashSet USize := {}
  waiting : Array α := #[]

private unsafe def Nodes.add : Nodes α → α → Nodes α
  | ⟨seen, waiting⟩, node =>
    let (old, seen) := seen.containsThenInsert (ptrAddrUnsafe node)
    ⟨seen, if old then waiting else waiting.push node⟩

private structure Walk where
  names : Nodes Name := {}
  levels : Nodes Level := {}
  exprs : Nodes Expr := {}

private unsafe def Walk.name : Walk → Name → Walk
  | ⟨names, levels, exprs⟩, n => ⟨names.add n, levels, exprs⟩

private unsafe def Walk.level : Walk → Level → Walk
  | ⟨names, levels, exprs⟩, u => ⟨names, levels.add u, exprs⟩

private unsafe def Walk.expr : Walk → Expr → Walk
  | ⟨names, levels, exprs⟩, e => ⟨names, levels, exprs.add e⟩

private unsafe def Walk.checkName (w : Walk) (n : Name) : Option Walk :=
  match n with
  | .anonymous => some w
  | .str p s => if n.hash == strHash p s then some (w.name p) else none
  | .num p i => if normal i && n.hash == numHash p i then some (w.name p) else none

private unsafe def Walk.checkLevel (w : Walk) (u : Level) : Option Walk :=
  match u with
  | .zero => some w
  | .succ v => if u.data == succData v then some (w.level v) else none
  | .max v v' => if u.data == maxData v v' then some ((w.level v).level v') else none
  | .imax v v' => if u.data == imaxData v v' then some ((w.level v).level v') else none
  | .param n => if u.data == paramData n then some (w.name n) else none
  | .mvar n => if u.data == levelMVarData n then some (w.name n.name) else none

private unsafe def Walk.checkExpr (w : Walk) (e : Expr) : Option Walk :=
  match e with
  | .bvar i => if normal i && e.data == bvarData i then some w else none
  | .fvar n => if e.data == fvarData n then some (w.name n.name) else none
  | .mvar n => if e.data == mvarData n then some (w.name n.name) else none
  | .sort u => if e.data == sortData u then some (w.level u) else none
  | .const n us => if e.data == constData n us then some (us.foldl Walk.level (w.name n)) else none
  | .app f a => if e.data == appData f a then some ((w.expr f).expr a) else none
  | .lam n t b i => if e.data == lamData n t b i then some ((w.expr t).expr b) else none
  | .forallE n t b i => if e.data == forallData n t b i then some ((w.expr t).expr b) else none
  | .letE n t v b c => if e.data == letData n t v b c then some (((w.expr t).expr v).expr b) else none
  | .lit l =>
    let normal := match l with | .natVal n => normal n | .strVal _ => true
    if normal && e.data == litData l then some w else none
  | .mdata m b => if e.data == mdataData m b then some (w.expr b) else none
  | .proj n i b => if normal i && e.data == projData n i b then some ((w.name n).expr b) else none

/-- Compare everything that is waiting. An error names the kind of the node. -/
private unsafe def Walk.run (w : Walk) : Except String Walk := do
  let mut w := w
  repeat
    if let some e := w.exprs.waiting.back? then
      let some next := {w with exprs.waiting := w.exprs.waiting.pop}.checkExpr e | throw "an expression"
      w := next
    else if let some u := w.levels.waiting.back? then
      let some next := {w with levels.waiting := w.levels.waiting.pop}.checkLevel u | throw "a universe level"
      w := next
    else if let some n := w.names.waiting.back? then
      let some next := {w with names.waiting := w.names.waiting.pop}.checkName n | throw "a name"
      w := next
    else break
  return w

/-- Everything in a constant that the kernel reads. -/
private unsafe def Walk.constant (w : Walk) (info : ConstantInfo) : Walk :=
  let w := info.levelParams.foldl Walk.name (w.name info.name)
  let w := info.all.foldl Walk.name (w.expr info.type)
  let w := match info.value? (allowOpaque := true) with
    | some value => w.expr value
    | none => w
  match info with
  | .inductInfo i => i.ctors.foldl Walk.name w
  | .ctorInfo c => w.name c.induct
  | .recInfo r => r.rules.foldl (fun w rule => (w.name rule.ctor).expr rule.rhs) w
  | _ => w

private unsafe def checkImpl (module : Name) (parts : Array ModuleData) : Except String Unit := do
  let run := fun (w : Walk) (owner : String) => w.run.mapError fun node =>
    s!"{node} in {owner} of {module} has a stored hash, flag or number that does not fit its parts"
  let mut w : Walk := {}
  for data in parts do
    w ← run (data.imports.foldl (fun w dep => w.name dep.module) w) "the imports"
    w ← run (data.constNames.foldl Walk.name w) "the list of declarations"
    for info in data.constants do
      w ← run (w.constant info) s!"{info.name}"
  return ()

/-- Compare the cached data in the constants and names that the given parts of a module store. -/
@[implemented_by checkImpl]
opaque check (module : Name) (parts : Array ModuleData) : Except String Unit

end OmegaChecks.StoredData
