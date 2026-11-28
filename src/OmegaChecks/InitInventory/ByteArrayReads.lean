module
public import Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Basic
public import Init.Data.UInt.Lemmas
public import Lean

/-! Bounds required by the first read of the two machine-word byte array helpers. -/

namespace OmegaChecks.InitBoundaries.ByteArrayReads

private def last : USize :=
  USize.ofFin ⟨1, by
    cases USize.size_eq with
    | inl h => rw [h]; decide
    | inr h => rw [h]; decide⟩

private theorem less : (0 : USize) < last :=
  Nat.zero_lt_succ 0

private theorem ne : (0 : USize) ≠ last := fun e =>
  Nat.noConfusion (congrArg USize.toNat e)

public theorem noForInBound (read : ∀ (xs : ByteArray) (stop i : USize), i < stop → i.toNat < xs.size) : False :=
  Nat.not_lt_zero _ (read ByteArray.empty last 0 less)

public theorem noFoldBound (read : ∀ (xs : ByteArray) (i stop : USize), i ≠ stop → i.toNat < xs.size) : False :=
  Nat.not_lt_zero _ (read ByteArray.empty 0 last ne)

/-- The running branch of the pinned fold is the false branch of its Boolean equality. -/
public theorem noFoldBranchBound
    (read : ∀ (xs : ByteArray) (i stop : USize), ¬ ((i == stop) = true) → i.toNat < xs.size) : False := by
  apply noFoldBound
  intro xs i stop h
  exact read xs i stop fun eq => h (eq_of_beq eq)

/-- Every choice for an out-of-bounds byte agrees with the pinned read on its domain. -/
private def readWithDefault (d : UInt8) (xs : ByteArray) (i : USize) : UInt8 :=
  if h : i.toNat < xs.size then xs.uget i h else d

private theorem readWithDefault_inBounds (d : UInt8) (xs : ByteArray) (i : USize) (h : i.toNat < xs.size) :
    readWithDefault d xs i = xs.uget i h := dite_eq_left h

/-- The for-in worker with an arbitrary total byte read and the pinned early exit. -/
public def forInWith (read : ByteArray → USize → UInt8) : type_of% @ByteArray.forInUnsafe.loop.{v,w} := by
  intro β m mm xs f stop i b
  let rec scan (fuel : Nat) (i : USize) (b : β) : m β :=
    match fuel with
    | 0 => pure b
    | fuel + 1 => do
      match ← f (read xs i) b with
      | .done c => pure c
      | .yield c => scan fuel (i + 1) c
  exact scan (stop.toNat - i.toNat) i b

/-- The machine counter wraps when the initial index is above the independent stop. -/
public def foldWith (read : ByteArray → USize → UInt8) : type_of% @ByteArray.foldlMUnsafe.fold.{v,w} := by
  intro β m mm f xs i stop b
  let rec scan (fuel : Nat) (i : USize) (b : β) : m β :=
    match fuel with
    | 0 => pure b
    | fuel + 1 => do scan fuel (i + 1) (← f b (read xs i))
  let count := if i.toNat ≤ stop.toNat then stop.toNat - i.toNat
    else USize.size - i.toNat + stop.toNat
  exact scan count i b

/-- The same index and empty array distinguish two total extensions through both
original callback types. Both underlying readers agree with every in-bounds read. -/
public theorem distinctTotalExtensions {a b : UInt8} (different : a ≠ b) :
    ∃ (p q : ByteArray → USize → UInt8) (stop : USize), stop.toNat = 1 ∧
      (∀ (xs : ByteArray) (i : USize) (h : i.toNat < xs.size),
        p xs i = xs.uget i h ∧ q xs i = xs.uget i h) ∧
      @forInWith p UInt8 Id _ ByteArray.empty (fun byte _ => .done byte) stop 0 0 ≠
        @forInWith q UInt8 Id _ ByteArray.empty (fun byte _ => .done byte) stop 0 0 ∧
      @foldWith p UInt8 Id _ (fun _ byte => byte) ByteArray.empty 0 stop 0 ≠
        @foldWith q UInt8 Id _ (fun _ byte => byte) ByteArray.empty 0 stop 0 :=
  ⟨readWithDefault a, readWithDefault b, last, rfl,
    fun xs i h => ⟨readWithDefault_inBounds a xs i h, readWithDefault_inBounds b xs i h⟩,
    different, different⟩

open Lean Meta

private def first : USize := USize.ofFin ⟨0, USize.size_pos⟩

private def firstByte (run : type_of% @ByteArray.forInUnsafe.loop.{0,0}) (stop : USize) : UInt8 :=
  @run UInt8 Id _ ByteArray.empty (fun byte _ => ForInStep.done byte) stop first 0

private def foldByte (run : type_of% @ByteArray.foldlMUnsafe.fold.{0,0}) (stop : USize) : UInt8 :=
  Except.casesOn (motive := fun _ => UInt8)
    (@run UInt8 (Except UInt8) _ (fun _ byte => .error byte) ByteArray.empty first stop 0) id id

/-- The first callback returns the read byte immediately, using a completed step
or an exception. At stop zero both workers return their accumulator. At stop one
both publicly reduce to a False eliminator whose argument uses lcProof. The check
compares the kernel terms to every literal byte without executing an invalid read. -/
private def checkEmptyReads : MetaM Unit := do
  let official ← importModules #[{module := `Init.Data.ByteArray.Basic}, {module := `Init.Data.UInt.Lemmas}]
    {} (level := .exported)
  let byte := fun n => mkApp (mkConst `UInt8.ofNat) (mkNatLit n)
  for (probeName, workerName) in [(``firstByte, `ByteArray.forInUnsafe.loop),
      (``foldByte, `ByteArray.foldlMUnsafe.fold)] do
    let probe ← getConstInfo probeName
    let worker := mkConst workerName [0, 0]
    let call := fun stop => deltaExpand (probe.value!.beta #[worker, mkConst stop])
      (fun n => n == ``first || n == ``last) (allowOpaque := true)
    let done ← call ``first
    unless Kernel.isDefEqGuarded official {} done (byte 0) do
      throwError "zero-stop {workerName} did not return its initial byte"
    let read ← call ``last
    let reduced ← ofExceptKernelException (Kernel.whnf official {} read)
    unless reduced.isAppOfArity `False.rec 3 do
      throwError "unexpected empty-read reduction of {workerName}: {reduced.getAppFn}"
    let refutation := reduced.getAppArgs[1]!
    let type ← withEnv official (inferType refutation)
    unless Kernel.isDefEqGuarded official {} type (mkConst `False) &&
        refutation.getUsedConstants.contains `lcProof do
      throwError "the {workerName} empty read does not expose the impossible bound"
    for n in [:256] do
      if Kernel.isDefEqGuarded official {} reduced (byte n) then
        throwError "{workerName} computes literal byte {n} on the empty array"

run_meta checkEmptyReads

/-- Recover the bound and its branch condition from the worker's own uget call and
match them against the zero-axiom empty-array counterexample. -/
public def readAxiom (witnesses : Environment) (source : ConstantInfo) : MetaM Name := do
  let indexed := source.name == `ByteArray.forInUnsafe.loop
  let .defnInfo d := source | throwError "expected a byte array worker"
  unless (indexed || d.name == `ByteArray.foldlMUnsafe.fold) && d.safety == .unsafe do
    throwError "unexpected byte array worker {source.name}"
  lambdaTelescope d.value fun xs body => do
    unless xs.size == 8 && body.isAppOfArity `ite 5 do throwError "unexpected byte array loop guard"
    let args := body.getAppArgs
    let branch := args[if indexed then 3 else 4]!
    let other := args[if indexed then 4 else 3]!
    let some read := branch.find? (·.isAppOfArity `ByteArray.uget 3)
      | throwError "expected a byte array read"
    unless (other.find? (·.isAppOfArity `ByteArray.uget 3)).isNone && read.appArg!.isAppOfArity `lcProof 1 do
      throwError "unexpected guard or proof of byte array read"
    let array := xs[if indexed then 3 else 4]!
    let i := xs[if indexed then 6 else 5]!
    let stop := xs[if indexed then 5 else 6]!
    unless read.getAppArgs[0]! == array && read.getAppArgs[1]! == i do
      throwError "unexpected byte array read arguments"
    let test := if indexed then args[1]! else mkNot args[1]!
    let bound := ← mkArrow test read.appArg!.appArg!
    let law ← mkForallFVars (if indexed then #[array, stop, i] else #[array, i, stop]) bound
    let name := if indexed then ``noForInBound else ``noFoldBranchBound
    let some proof := witnesses.find? name | throwError "missing bound refutation {name}"
    unless proof.type.isForall && proof.type.bindingBody!.isConstOf `False &&
        Kernel.isDefEqGuarded (← getEnv) {} proof.type.bindingDomain! law do
      throwError "byte array branch differs from {name}"
    return `lcProof

end OmegaChecks.InitBoundaries.ByteArrayReads
