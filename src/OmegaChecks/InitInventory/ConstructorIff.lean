module
public import Lean
import OmegaChecks.InitCompiler.Equivalence
import OmegaChecks.InitPort.Translation
meta import OmegaChecks.InitInventory.Replay

open Lean
namespace OmegaChecks.InitInventory

/-- Keep the binders and both operands of the official constructor law.
Recover its two implication proofs from the pinned implementation. -/
private def constructorIff? (official : Environment) (ctor : Name) (type value : Expr) :
    Option (Expr × Expr) := do
  match type, value with
  | .forallE n d t bi, .lam _ _ v _ =>
    let (target, proof) ← constructorIff? official ctor t v
    return (.forallE n d target bi, .lam n d proof bi)
  | _, _ =>
    let (_, lhs, rhs) ← type.eq?
    let (_, a, b) ← lhs.eq?
    guard (a.getAppFn.isConstOf ctor && a.getAppFn == b.getAppFn)
    let proof ← OmegaChecks.InitCompiler.logicalEquivalence? official lhs rhs value {}
    return (mkApp2 (mkConst ``Iff) lhs rhs, proof)

/-- Check the fully quantified equivalence in this specific strict product.
Partial products may omit a constructor or one of the proof's dependencies. -/
public def hasStrictConstructorIff (official strict : Environment) (ci : ConstantInfo) : Bool := Id.run do
  let .str ctor "injEq" := ci.name | return false
  unless (official.find? ctor).any (· matches .ctorInfo _) do return false
  let .thmInfo law := ci | return false
  let some (target, proof) := constructorIff? official ctor law.type law.value | return false
  let port := InitKernelPort.translate InitKernelPort.portName
  let .ok inferred := Kernel.check strict {} (port proof) | return false
  return Kernel.isDefEqGuarded strict {} inferred (port target)

end OmegaChecks.InitInventory

public section
namespace OmegaChecks.InitInventory.ErrorInjection
open Lean Meta

/-- Interpret the carriers in the error constructors and their field equalities.
The code of an equality retains its carrier's tag. Decoding gives ordinary equality. -/
inductive Carrier where
  | error | text | optionalText | osCode

@[expose] def Carrier.El : Carrier → Type
  | .error => IO.Error
  | .text => String
  | .optionalText => Option String
  | .osCode => UInt32

structure Code where
  proposition : Prop
  tag : Bool

@[expose] def equal (c : Carrier) (x y : c.El) : Code :=
  ⟨x = y, match c with
    | .error => true
    | .text => false
    | .optionalText => false
    | .osCode => false⟩

@[expose] def conjunction (x y : Code) : Code := ⟨x.proposition ∧ y.proposition, false⟩

/-- Equality on every carrier retains dependent elimination and its reflexivity computation. -/
@[expose] def transport {c : Carrier} {a b : c.El} (motive : c.El → Sort v)
    (h : (equal c a b).proposition) (x : motive a) : motive b := h ▸ x

theorem transportRefl {c : Carrier} {a : c.El} (motive : c.El → Sort v) (x : motive a) :
    transport motive (rfl : (equal c a a).proposition) x = x := rfl

theorem separate {p q : Code} (hp : p.tag = true) (hq : q.tag = false) : p ≠ q := by
  intro eq
  exact Bool.noConfusion (hp.symm.trans ((congrArg Code.tag eq).trans hq))

private def carrier? (type : Expr) : Option Name :=
  if type.isConstOf ``IO.Error then some ``Carrier.error
  else if type.isConstOf ``String then some ``Carrier.text
  else if type.isConstOf ``UInt32 then some ``Carrier.osCode
  else if type.isAppOfArity ``Option 1 && type.appArg!.isConstOf ``String then some ``Carrier.optionalText
  else none

/-- Translate the complete field formula, retaining the actual binder arguments. -/
private partial def encode (formula : Expr) : MetaM Expr := do
  if let some (carrier, a, b) := formula.eq? then
    let some c := carrier? carrier | throwError "unexpected error-constructor carrier {carrier}"
    return mkApp3 (mkConst ``equal) (mkConst c) a b
  if formula.isAppOfArity ``And 2 then
    return mkApp2 (mkConst ``conjunction) (← encode formula.appFn!.appArg!) (← encode formula.appArg!)
  throwError "unexpected error-constructor field equality {formula}"

/-- At all original binder values, both decoded formulas convert to the official
operands. The ordinary equality of their codes is refuted by their distinct tags. -/
private def checkSite (env : Environment) (ctor : Name) (ci : ConstantInfo) : MetaM Unit :=
  forallTelescope ci.type fun xs formula => do
    let some (_, left, right) := formula.eq? | throwError "expected proposition equality at {ci.name}"
    let some (carrier, a, b) := left.eq? | throwError "expected constructor equality at {ci.name}"
    unless carrier.isConstOf ``IO.Error && a.getAppFn.isConstOf ctor && b.getAppFn.isConstOf ctor do
      throwError "wrong constructor at {ci.name}"
    let p ← encode left
    let q ← encode right
    let ctx ← getLCtx
    for (code, original) in [(p, left), (q, right)] do
      let prop := mkApp (mkConst ``Code.proposition) code
      let _ ← ofExceptKernelException (Kernel.check env ctx prop)
      unless Kernel.isDefEqGuarded env ctx prop original do throwError "changed operand of {ci.name}"
    let refuter := mkApp4 (mkConst ``separate) p q
      (← mkEqRefl (mkConst ``Bool.true)) (← mkEqRefl (mkConst ``Bool.false))
    let proof ← mkLambdaFVars xs refuter
    let type ← ofExceptKernelException (Kernel.check env {} proof)
    let expected ← mkForallFVars xs (mkNot (← mkEq p q))
    unless Kernel.isDefEqGuarded env {} type expected do throwError "wrong code refutation for {ci.name}"

run_cmd
  let env ← getEnv
  let official ← importModules #[{module := `Init.System.IOError, importAll := true}] {} (level := .private)
  let clean ← OmegaChecks.InitBoundaries.replayBoundaryDependencies official env
    [``equal, ``conjunction, ``separate, ``transportRefl, ``Code.proposition]
  let family ← getConstInfoInduct ``IO.Error
  let mut count := 0
  for ctor in family.ctors do
    let constructor ← getConstInfoCtor ctor
    if constructor.numFields == 0 then continue
    let site := ctor.str "injEq"
    unless env.getModuleIdxFor? site == env.getModuleIdx? `Init.System.IOError do
      throwError "wrong owner for {site}"
    let ci ← getConstInfo site
    Elab.Command.liftTermElabM (checkSite clean ctor ci)
    count := count + 1
  unless count == 18 do throwError "expected eighteen non-nullary pinned error constructors"

end OmegaChecks.InitInventory.ErrorInjection
