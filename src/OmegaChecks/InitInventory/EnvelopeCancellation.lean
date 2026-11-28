module
public import Lean
import OmegaChecks.InitInventory.Replay
import all Init.Grind.Ring.Envelope
import all Init.Grind.Ring.CommSemiringAdapter
import all Init.Grind.Module.Envelope
import Init.GrindInstances.Ring.Nat

namespace OmegaChecks.InitBoundaries.EnvelopeCancellation
open Lean Lean.Grind Std

private abbrev ringPoint := Ring.OfSemiring.Q.mk (α := Nat) (1, 0)
private abbrev modulePoint := IntModule.OfNatModule.Q.mk (α := Nat) (1, 0)

/-- The pinned natural-cast equation lives in the iterated envelope. An arbitrary semiring
on the first envelope suffices when its natural cast has the specified value. -/
public theorem nestedNatCast {α : Type u} [Semiring α] (s : Semiring (Ring.OfSemiring.Q α))
    (cast : ∀ n, @NatCast.natCast _ s.natCast n = Ring.OfSemiring.natCast (α := α) n) (n : Nat) :
    @Ring.OfSemiring.toQ _ s (Ring.OfSemiring.natCast (α := α) n) = @Ring.OfSemiring.natCast _ s n :=
  congrArg (fun x => @Ring.OfSemiring.toQ _ s x) (cast n).symm

example : type_of% @Ring.OfSemiring.toQ_natCast.{u} :=
  fun n => nestedNatCast Ring.OfSemiring.ofSemiring.toSemiring (fun _ => rfl) n

private theorem ringLaw :
    Ring.OfSemiring.add (Ring.OfSemiring.neg ringPoint) ringPoint = Ring.OfSemiring.natCast 0 := Ring.OfSemiring.neg_add_cancel ringPoint
private theorem moduleLaw :
    IntModule.OfNatModule.add (IntModule.OfNatModule.neg modulePoint) modulePoint = IntModule.OfNatModule.zero := IntModule.OfNatModule.neg_add_cancel modulePoint

private theorem ringProjection : type_of% ringLaw :=
  @Ring.neg_add_cancel _ (Ring.OfSemiring.ofSemiring (α := Nat)) ringPoint

private theorem commRingProjection : type_of% ringLaw :=
  @Ring.neg_add_cancel _ (CommRing.OfCommSemiring.ofCommSemiring (α := Nat)).toRing ringPoint

private theorem moduleProjection : type_of% moduleLaw :=
  @AddCommGroup.neg_add_cancel _ (IntModule.OfNatModule.ofNatModule (α := Nat)).toAddCommGroup modulePoint

private abbrev diagonal := IntModule.OfNatModule.Q.mk (α := Nat) (1, 1)
private abbrev zeroPoint := IntModule.OfNatModule.Q.mk (α := Nat) (0, 0)

/-- Both envelope comparisons on these inputs reduce to the reflexive comparison 1 ≤ 1. -/
private theorem partialAntisymmetry : diagonal = zeroPoint :=
  @IsPartialOrder.le_antisymm _ _ (@IntModule.OfNatModule.instIsPartialOrderQ Nat _ _ _ _)
    diagonal zeroPoint (Nat.le_refl 1) (Nat.le_refl 1)

private theorem linearAntisymmetry : diagonal = zeroPoint :=
  @IsPartialOrder.le_antisymm _ _ (@IntModule.OfNatModule.instIsLinearOrderQ Nat _ _ _ _).toIsPartialOrder
    diagonal zeroPoint (Nat.le_refl 1) (Nat.le_refl 1)

private theorem scalarCancellation :
    IntModule.OfNatModule.add (IntModule.OfNatModule.zsmul 1 modulePoint)
      (IntModule.OfNatModule.zsmul (-1) modulePoint) = IntModule.OfNatModule.zsmul (1 + -1) modulePoint :=
  (IntModule.OfNatModule.add_zsmul 1 (-1) modulePoint).symm

private def observations := [
  (`Init.Grind.Ring.Envelope, ``Ring.OfSemiring.neg_add_cancel, ``ringLaw),
  (`Init.Grind.Module.Envelope, ``IntModule.OfNatModule.neg_add_cancel, ``moduleLaw),
  (`Init.Grind.Ring.Envelope, ``Ring.OfSemiring.ofSemiring, ``ringProjection),
  (`Init.Grind.Ring.Envelope, ``CommRing.OfCommSemiring.ofCommSemiring, ``commRingProjection),
  (`Init.Grind.Module.Envelope, ``IntModule.OfNatModule.ofNatModule, ``moduleProjection),
  (`Init.Grind.Module.Envelope, ``IntModule.OfNatModule.add_zsmul, ``scalarCancellation),
  (`Init.Grind.Module.Envelope, ``IntModule.OfNatModule.instIsPartialOrderQ, ``partialAntisymmetry),
  (`Init.Grind.Module.Envelope, ``IntModule.OfNatModule.instIsLinearOrderQ, ``linearAntisymmetry)]

public def observation? (owner name : Name) : Option Name := do
  let (_, _, observation) ← observations.find? fun (m, n, _) => m == owner && n == name
  return observation

private def pair (a b : Nat) :=
  mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Nat) (mkConst ``Nat) (mkRawNatLit a) (mkRawNatLit b)

private abbrev natRing : Semiring Nat := inferInstance
private abbrev natModule : NatModule Nat := inferInstance

private theorem relatedAt (n : Nat) : ∃ k : Nat, n + k = n + k := ⟨0, rfl⟩

public def liftOperation? (owner name : Name) : Option Name := do
  let ops ← match owner with
    | `Init.Grind.Ring.Envelope => some [``Ring.OfSemiring.add, ``Ring.OfSemiring.sub,
        ``Ring.OfSemiring.mul, ``Ring.OfSemiring.neg]
    | `Init.Grind.Module.Envelope => some [``IntModule.OfNatModule.add, ``IntModule.OfNatModule.sub,
        ``IntModule.OfNatModule.neg, ``IntModule.OfNatModule.nsmul, ``IntModule.OfNatModule.zsmul]
    | _ => none
  let n := privateToUserName name
  ops.find? fun op => n == op || n == op.str "eq_1"

private def scalarOperation (op : Name) : Bool :=
  [``Ring.OfSemiring.npow, ``Ring.OfSemiring.nsmul, ``Ring.OfSemiring.zsmul].contains op

public def hasPublicRingLift (owner op : Name) : Bool :=
  owner == `Init.Grind.Ring.Envelope && (liftOperation? owner op == some op || scalarOperation op)

private def primitiveCoherence (visible witnesses : Environment) (op : Name) (primitive : Expr) : MetaM Expr := do
  let ctx ← getLCtx
  let partialLift := primitive.appFn!.appFn!
  let type ← ofExceptKernelException (Kernel.check visible ctx partialLift)
  let .forallE _ required _ _ ← ofExceptKernelException (Kernel.whnf visible ctx type)
    | throwError "expected the primitive coherence argument of {op}"
  unless !required.hasFVar do throwError "uninstantiated operand in the coherence of {op}"
  Meta.withLocalDeclD `respect required fun respect => do
    let related := mkApp (mkConst ``relatedAt) (mkRawNatLit 1)
    let claim ← ofExceptKernelException (Kernel.check witnesses (← getLCtx)
      (mkApp3 respect (pair 1 1) (pair 0 0) related))
    unless !claim.hasFVar do throwError "coherence test returned an open equality for {op}"
    return claim

section
open Ring.OfSemiring
private abbrev zeroRep := Q.mk (α := Nat) (0, 0)
private abbrev unitRep := Q.mk (α := Nat) (1, 0)
private abbrev additionAssociates (q : Q Nat) := add_assoc q zeroRep zeroRep
private abbrev additionCommutes (q : Q Nat) := add_comm q zeroRep
private abbrev addZero (q : Q Nat) := add_zero q
private abbrev castNegative (i : Int) := intCast_neg (α := Nat) i
private abbrev distributeLeft (q : Q Nat) := left_distrib q unitRep zeroRep
private abbrev multiplicationAssociates (q : Q Nat) := mul_assoc q unitRep unitRep
private abbrev multiplyOne (q : Q Nat) := mul_one q
private abbrev negativeScalar (q : Q Nat) := neg_zsmul 1 q
private abbrev oneMultiply (q : Q Nat) := one_mul q
private abbrev powerSuccessor (q : Q Nat) := pow_succ q 0
private abbrev distributeRight (q : Q Nat) := right_distrib unitRep zeroRep q
private abbrev subtract (q : Q Nat) := sub_eq_add_neg q zeroRep
private abbrev unfoldScalar (q : Q Nat) := zsmul.eq_1 (α := Nat) 1 q
private abbrev multiplicationCommutes (q : Q Nat) := CommRing.OfCommSemiring.mul_comm q unitRep

-- Keep the first expression open. The second input is the additive or multiplicative unit.
private abbrev addDenotation (e : CommRing.Expr) :=
  CommRing.Expr.denoteSAsRing.eq_4 (.leaf (0 : Nat)) e (.natCast 0)
private abbrev mulDenotation (e : CommRing.Expr) :=
  CommRing.Expr.denoteSAsRing.eq_5 (.leaf (0 : Nat)) e (.natCast 1)
private abbrev powDenotation (e : CommRing.Expr) :=
  CommRing.Expr.denoteSAsRing.eq_6 (.leaf (0 : Nat)) e 1
private abbrev casesDenotation (e : CommRing.Expr) :=
  CommRing.Expr.denoteSAsRing.eq_def (.leaf (0 : Nat)) (.add e (.natCast 0))

end

/-- A Boolean flag selects the right endpoint of the instantiated equality. -/
private def equalitySamples : List (Name × Name × Bool) := [
  (``Ring.OfSemiring.add_assoc, ``additionAssociates, true),
  (``Ring.OfSemiring.add_comm, ``additionCommutes, false),
  (``Ring.OfSemiring.add_zero, ``addZero, false),
  (``Ring.OfSemiring.intCast_neg, ``castNegative, true),
  (``Ring.OfSemiring.left_distrib, ``distributeLeft, false),
  (``Ring.OfSemiring.mul_assoc, ``multiplicationAssociates, true),
  (``Ring.OfSemiring.mul_one, ``multiplyOne, false),
  (``Ring.OfSemiring.neg_zsmul, ``negativeScalar, false),
  (``Ring.OfSemiring.one_mul, ``oneMultiply, false),
  (``Ring.OfSemiring.pow_succ, ``powerSuccessor, false),
  (``Ring.OfSemiring.right_distrib, ``distributeRight, false),
  (``Ring.OfSemiring.sub_eq_add_neg, ``subtract, false),
  (``Ring.OfSemiring.zsmul.eq_1, ``unfoldScalar, false),
  (``CommRing.OfCommSemiring.mul_comm, ``multiplicationCommutes, false)]

private def interpreterSamples : List (Name × Name × Bool) := [
  (``CommRing.Expr.denoteSAsRing.eq_4, ``addDenotation, true),
  (``CommRing.Expr.denoteSAsRing.eq_5, ``mulDenotation, true),
  (``CommRing.Expr.denoteSAsRing.eq_6, ``powDenotation, true),
  (``CommRing.Expr.denoteSAsRing.eq_def, ``casesDenotation, true)]

private def hasInterpreterEquation (owner op : Name) : Bool :=
  owner == `Init.Grind.Ring.CommSemiringAdapter && interpreterSamples.any (·.1 == op)

public def hasPublicRingLiftEquality (owner op : Name) : Bool :=
  owner == `Init.Grind.Ring.Envelope && equalitySamples.any (·.1 == op)

/-- Start from a fully applied public theorem. Its type reduces to Eq on quotient data,
so conversion of the whole type preserves both endpoints. The selected endpoint itself
reduces to a primitive lift with the unspecialized variable in its scrutinee. -/
private def equalityLiftClaim (visible witnesses : Environment) (source : ConstantInfo) : MetaM Expr := do
  let op := source.name
  let samples := equalitySamples ++ interpreterSamples
  let some (_, sample, useRight) := samples.find? (·.1 == op) | throwError "no public equation {op}"
  let some test := witnesses.find? sample | throwError "missing sample {sample}"
  let some body := test.value? | throwError "missing sample body {sample}"
  let owner := if interpreterSamples.any (·.1 == op) then
      `Init.Grind.Ring.CommSemiringAdapter else `Init.Grind.Ring.Envelope
  unless source.isTheorem && !source.isUnsafe && !source.isPartial &&
      visible.getModuleIdxFor? op == visible.getModuleIdx? owner &&
      (visible.find? op).any (·.type.equal source.type) do throwError "wrong public theorem {op}"
  Meta.forallTelescope test.type fun xs _ => do
    let #[q] := xs | throwError "expected a single open input to {op}"
    let call := (body.beta xs).replace fun t => do
      guard (t.isConst && [``zeroRep, ``unitRep].contains t.constName!)
      (witnesses.find? t.constName!).bind ConstantInfo.value?
    unless call.getAppFn.isConstOf op do throwError "sample does not apply {op} directly"
    let ctx ← getLCtx
    let type ← ofExceptKernelException (Kernel.check visible ctx call)
    let whole ← ofExceptKernelException (Kernel.whnf visible ctx type)
    let some (carrier, lhs, rhs) := whole.eq? | throwError "expected a public equality for {op}"
    let some ring := (witnesses.find? ``natRing).bind ConstantInfo.value? | throwError "missing natural semiring"
    unless Kernel.isDefEqGuarded visible ctx carrier (mkApp2 (mkConst ``Ring.OfSemiring.Q [.zero]) (mkConst ``Nat) ring) do
      throwError "not an equality of natural envelope elements: {op}"
    let primitive ← ofExceptKernelException (Kernel.whnf visible ctx (if useRight then rhs else lhs))
    unless primitive.isAppOfArity ``Quot.lift 6 && (primitive.appArg!.find? (· == q)).isSome do
      throwError "no primitive lift on an open argument in the whole type of {op}"
    primitiveCoherence visible witnesses op primitive

/-- At exponent or scalar one the quotient input stays variable. The exposed operation
reduces to the inner primitive lift of multiplication by the class of (1,0). -/
private def unitScalarClaim (visible witnesses : Environment) (source : ConstantInfo) : MetaM Expr := do
  let op := source.name
  let some (.defnInfo exported) := visible.find? op | throwError "operation {op} has no public body"
  unless visible.getModuleIdxFor? op == visible.getModuleIdx? `Init.Grind.Ring.Envelope &&
      scalarOperation op && exported.type.equal source.type do throwError "wrong scalar operation {op}"
  let some inst := (witnesses.find? ``natRing).bind ConstantInfo.value? | throwError "missing natural semiring"
  let params := #[mkConst ``Nat, inst]
  let opType := exported.type.instantiateLevelParams exported.levelParams [.zero]
  let rest := params.foldl (fun (ty : Expr) arg => ty.bindingBody!.instantiate1 arg) opType
  Meta.forallTelescope rest fun xs _ => do
    let #[first, second] := xs | throwError "expected a scalar and a quotient for {op}"
    let power := op == ``Ring.OfSemiring.npow
    let arg := if power then first else second
    let one := if op == ``Ring.OfSemiring.zsmul then mkApp (mkConst ``Int.ofNat) (mkRawNatLit 1) else mkRawNatLit 1
    let args := if power then #[arg, one] else #[one, arg]
    let call := mkAppN (mkConst op [.zero]) (params ++ args)
    let ctx ← getLCtx
    let type ← ofExceptKernelException (Kernel.check visible ctx call)
    unless Kernel.isDefEqGuarded visible ctx type (mkAppN (mkConst ``Ring.OfSemiring.Q [.zero]) params) do
      throwError "unexpected result type of {op}"
    let primitive ← ofExceptKernelException (Kernel.whnf visible ctx call)
    unless primitive.isAppOfArity ``Quot.lift 6 && primitive.appArg! == arg do
      throwError "expected a primitive lift on the open quotient argument of {op}"
    primitiveCoherence visible witnesses op primitive

/-- Reduce on open quotient arguments as an importing client can. A definitionally equal
implementation must expose the same primitive lift, even if it uses a different wrapper.
Its unary coherence at two related representatives must yield the recorded equality. -/
private def publicRingLiftClaim (visible witnesses : Environment) (source : ConstantInfo)
    (params : Array Expr) (fixed : Nat) : MetaM Expr := do
  let op := source.name
  let owner := `Init.Grind.Ring.Envelope
  let some (.defnInfo exported) := visible.find? op | throwError "operation {op} has no public body"
  unless visible.getModuleIdxFor? op == visible.getModuleIdx? owner && liftOperation? owner op == some op &&
      exported.type.equal source.type do throwError "wrong public operation {op}"
  let some eqn := visible.find? (op.str "eq_1") | throwError "missing public unfolding for {op}"
  let eqType := eqn.type.instantiateLevelParams eqn.levelParams [.zero]
  let rest := params.foldl (fun (ty : Expr) arg => ty.bindingBody!.instantiate1 arg) eqType
  Meta.forallTelescope rest fun qs conclusion => do
    let some (_, lhs, rhs) := conclusion.eq? | throwError "expected unfolding equality for {op}"
    let ctx ← getLCtx
    let call := mkAppN (mkConst op [.zero]) (params ++ qs)
    let arity := if op == ``Ring.OfSemiring.neg then 1 else 2
    unless qs.size == arity && lhs == call &&
        Kernel.isDefEqGuarded visible ctx call rhs do throwError "wrong public unfolding for {op}"
    let primitive ← ofExceptKernelException (Kernel.whnf visible ctx call)
    let equationBody ← ofExceptKernelException (Kernel.whnf visible ctx rhs)
    unless primitive.isAppOfArity ``Quot.lift 6 && primitive.appArg! == qs[0]! &&
        equationBody.isAppOfArity ``Quot.lift 6 && equationBody.appArg! == qs[0]! &&
        Kernel.isDefEqGuarded visible ctx primitive equationBody do
      throwError "expected a primitive lift on the first open quotient argument of {op}"
    let primitive := if qs.size == 1 then primitive else
      primitive.replaceFVar qs[1]! (mkAppN (mkConst ``Ring.OfSemiring.Q.mk [.zero]) (params.push (pair fixed 0)))
    primitiveCoherence visible witnesses op primitive

/-- Check the pinned operation and its unfolding equation at variable quotient arguments.
The bare operation signatures also admit constant functions. The coherence proof for the
specified representative computation must identify the classes of (1,1) and (0,0). -/
private def liftEquationClaim (official witnesses : Environment) (owner op : Name)
    (source : ConstantInfo) (visible? : Option Environment) : IO Expr := do
  let ring := owner == `Init.Grind.Ring.Envelope
  let fixture := if ring then ``natRing else ``natModule
  let some inst := (witnesses.find? fixture).bind ConstantInfo.value? | throw <| IO.userError s!"missing {fixture}"
  let some (.defnInfo impl) := official.find? op | throw <| IO.userError s!"missing pinned operation {op}"
  let equationName := if ring then op.str "eq_1" else mkPrivateNameCore owner (op.str "eq_1")
  let some (.thmInfo equation) := official.find? equationName | throw <| IO.userError s!"missing {equationName}"
  unless source.name == op || source.name == equationName do throw <| IO.userError s!"wrong site {source.name}"
  -- At scalar one both lifted actions return the class of the input representative.
  let scalar := if op == ``IntModule.OfNatModule.nsmul then #[mkRawNatLit 1]
    else if op == ``IntModule.OfNatModule.zsmul then #[mkApp (mkConst ``Int.ofNat) (mkRawNatLit 1)]
    else #[]
  let params := #[mkConst ``Nat, inst] ++ scalar
  let unary := !scalar.isEmpty || op.getString! == "neg"
  let lift := if unary then ``Quot.liftOn else if ring then ``Ring.OfSemiring.Q.liftOn₂ else ``IntModule.OfNatModule.Q.liftOn₂
  -- Multiplication fixes (1,0), its unit representative. Addition and subtraction fix (0,0).
  let fixed := if op == ``Ring.OfSemiring.mul then 1 else 0
  let evidence (n : Nat) := mkApp (mkConst ``relatedAt) (mkRawNatLit n)
  let args := if unary then #[pair 1 1, pair 0 0, evidence 1]
    else #[pair 1 1, pair fixed 0, pair 0 0, pair fixed 0, evidence 1, evidence fixed]
  let clean ← replayBoundaryDependencies official witnesses (args.toList.flatMap (·.getUsedConstantsAsSet.toList))
  for arg in args do
    if let .error _ := Kernel.check clean {} arg then throw <| IO.userError "invalid coherence test input"
  let test := do
    let equationType := equation.type.instantiateLevelParams equation.levelParams [0]
    let rest := params.foldl (fun (t : Expr) arg => t.bindingBody!.instantiate1 arg) equationType
    Meta.forallTelescope rest fun qs conclusion => do
      let some (_, lhs, rhs) := conclusion.eq? | throwError "expected an unfolding equality"
      unless qs.size == (if unary then 1 else 2) && lhs == mkAppN (mkConst op [0]) (params ++ qs) &&
          rhs.getAppFn.isConstOf lift do
        throwError "unexpected unfolding equation for {source.name}"
      let body := (impl.value.instantiateLevelParams impl.levelParams [0]).beta (params ++ qs)
      unless body.getAppFn.isConstOf lift && Kernel.isDefEqGuarded official (← getLCtx) body rhs do
        throwError "pinned body and unfolding equation disagree for {op}"
      let .forallE _ required _ _ ← Meta.whnf (← Meta.inferType rhs.appFn!) | throwError "missing coherence argument"
      let ctx ← getLCtx
      unless Kernel.isDefEqGuarded witnesses ctx (← Meta.inferType rhs.appArg!) required && !required.hasFVar do
        throwError "unexpected coherence type for {source.name}"
      Meta.withLocalDeclD `respect required fun respect => do
        let claim ← ofExceptKernelException (Kernel.check witnesses (← getLCtx) (mkAppN respect args))
        unless !claim.hasFVar do throwError "coherence result depends on the supplied proof"
        return claim
  let claim ← (Meta.MetaM.run' test).toIO' {fileName := "<envelope lift coherence>", fileMap := default} {env := witnesses}
  if let some visible := visible? then
    unless ring && source.name == op do throw <| IO.userError s!"expected a direct ring operation, found {source.name}"
    let primitive ← ((publicRingLiftClaim visible witnesses source params fixed).run').toIO'
      {fileName := "<public primitive lift>", fileMap := default} {env := visible}
    unless Kernel.isDefEqGuarded official {} primitive claim do
      throw <| IO.userError s!"public primitive and wrapper coherence differ for {op}"
    return primitive
  return claim

/-- Obtain an equality by applying the physical declaration or its cancellation field.
Reduce both sides to the pinned quotient constructor and check its relation and payload.
The returned equality is the observation in the representative model. -/
public def counterexample (official witnesses : Environment) (source : ConstantInfo) (modelPoint : Name)
    (visible? : Option Environment := none) : IO Expr := do
  let some idx := official.getModuleIdxFor? source.name | throw <| IO.userError s!"missing owner for {source.name}"
  let owner := official.header.moduleNames[idx]!
  let claim ← if hasPublicRingLiftEquality owner source.name || hasInterpreterEquation owner source.name then do
    let some visible := visible? | throw <| IO.userError s!"missing public kernel for {source.name}"
    let _ ← replayBoundaryDependencies official witnesses [``relatedAt]
    ((equalityLiftClaim visible witnesses source).run').toIO'
      {fileName := "<public envelope equality>", fileMap := default} {env := visible}
  else if scalarOperation source.name then do
    let some visible := visible? | throw <| IO.userError s!"missing public kernel for {source.name}"
    let _ ← replayBoundaryDependencies official witnesses [``relatedAt]
    ((unitScalarClaim visible witnesses source).run').toIO'
      {fileName := "<public scalar operation>", fileMap := default} {env := visible}
  else if let some op := liftOperation? owner source.name then liftEquationClaim official witnesses owner op source visible? else do
    let some probe := observation? owner source.name
      | throw <| IO.userError s!"unexpected envelope declaration {source.name}"
    let some (.thmInfo template) := witnesses.find? probe | throw <| IO.userError s!"missing {probe}"
    let call := template.value.replace fun e =>
      if [``ringPoint, ``modulePoint, ``diagonal, ``zeroPoint].any e.isConstOf then
        (witnesses.find? e.constName!).bind ConstantInfo.value?
      else none
    unless call.getUsedConstantsAsSet.contains source.name && (official.find? source.name).any (·.type.equal source.type) do
      throw <| IO.userError s!"probe does not use the declared envelope {source.name}"
    IO.ofExcept <| (Kernel.check official {} call).mapError fun _ => s!"failed to specialize {source.name}"
  let .ok claim := Kernel.whnf official {} claim | throw <| IO.userError s!"invalid cancellation type for {source.name}"
  let some (_, lhs, rhs) := claim.eq? | throw <| IO.userError s!"expected cancellation equality for {source.name}"
  let reduce (side : Expr) (value : Nat) := do
    let .ok root := Kernel.whnf official {} side | throw <| IO.userError s!"failed to reduce {source.name}"
    unless root.isAppOfArity ``Quot.mk 3 && Kernel.isDefEqGuarded official {} root.appArg! (pair value value) do
      throw <| IO.userError s!"unexpected cancellation endpoint for {source.name}"
    return root.appFn!
  let leftPoint ← reduce lhs 1
  let rightPoint ← reduce rhs 0
  unless Kernel.isDefEqGuarded official {} leftPoint rightPoint do
    throw <| IO.userError s!"cancellation endpoints of {source.name} use different quotient relations"
  let carrier := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat) (mkConst ``Nat)
  let relation := Expr.forallE `x carrier (.forallE `y carrier (.sort .zero) .default) .default
  let point := mkApp2 (mkConst modelPoint [1]) carrier (.bvar 0)
  let equality := mkApp3 (mkConst ``Eq [1]) carrier (mkApp point (pair 1 1)) (mkApp point (pair 0 0))
  return .forallE `r relation (.forallE `h equality (mkConst ``False) .default) .default

end OmegaChecks.InitBoundaries.EnvelopeCancellation

open Lean.Grind Ring.OfSemiring
namespace OmegaChecks.InitBoundaries.RingEnvelopeExact

/- The upstream Q.exact descends a proposition-valued relation via propositional
extensionality. The upstream toQ_inj applies exactness to (a, 0) and (b, 0).
The proofs below construct these conclusions when a row of the relation is
decidable or there is a separating additive map. The unrestricted types of
Q.exact and toQ_inj remain open. -/

variable {α : Type u} [Semiring α]

private def observe (p : α × α) [∀ x, Decidable (r α p x)] : Q α → Bool :=
  Quot.lift (fun x => decide (r α p x)) fun _ _ h =>
    decide_eq_decide.mpr ⟨fun hx => r_trans hx h, fun hy => r_trans hy (r_sym h)⟩

public theorem exactOfDecidable {p q : α × α} [∀ x, Decidable (r α p x)]
    (eq : Q.mk p = Q.mk q) : r α p q :=
  of_decide_eq_true ((congrArg (observe p) eq).symm.trans (decide_eq_true (r_rfl p)))

public theorem cancellativeRelation [AddRightCancel α] (p q : α × α) :
    r α p q ↔ p.1 + q.2 = p.2 + q.1 := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  constructor
  · rintro ⟨k, h⟩
    exact AddRightCancel.add_right_cancel _ _ k h
  · intro h
    exact ⟨0, congrArg (· + 0) h⟩

public theorem embeddingOfDecidableEq [AddRightCancel α] [DecidableEq α] {a b : α}
    (eq : toQ a = toQ b) : a = b := by
  let p : α × α := (a, 0)
  let q : α × α := (b, 0)
  letI (x : α × α) : Decidable (r α p x) :=
    decidable_of_iff' (p.1 + x.2 = p.2 + x.1) (cancellativeRelation p x)
  have h := (cancellativeRelation p q).mp (exactOfDecidable (p := p) (q := q) eq)
  exact (Semiring.add_zero a).symm.trans (h.trans (AddCommMonoid.zero_add b))

section
variable {G : Type v} [AddCommGroup G] (f : α → G)
variable (add : ∀ a b, f (a + b) = f a + f b)

private theorem regroup (a b d : G) :
    (a - b) + (b + d) = a + d := by
  rw [← AddCommMonoid.add_assoc, AddCommGroup.sub_add_cancel]

private theorem crossEq (a b c d : G) :
    a - b = c - d ↔ a + d = b + c := by
  have cancel := @AddCommGroup.add_left_inj G _ (a - b) (c - d) (b + d)
  rw [regroup, AddCommMonoid.add_comm b d, regroup, AddCommMonoid.add_comm c b] at cancel
  exact cancel.symm

private def difference : Q α → G :=
  Quot.lift (fun x : α × α => f x.1 - f x.2) fun ⟨a, b⟩ ⟨c, d⟩ ⟨k, h⟩ => by
    apply (crossEq _ _ _ _).mpr
    have e := congrArg f h
    change f (a + d + k) = f (b + c + k) at e
    simp only [add] at e
    exact (AddCommGroup.add_left_inj (f k)).mp e

include add

/-- Mapping each pair to its difference in an additive commutative group reflects
the envelope relation when the original additive map is injective. -/
public theorem exactOfAdditiveEmbedding (inj : ∀ {a b}, f a = f b → a = b)
    {p q : α × α} (e : Q.mk p = Q.mk q) : r α p q := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  have eq := congrArg (difference f add) e
  change f a - f b = f c - f d at eq
  replace eq := (crossEq _ _ _ _).mp eq
  have h : a + d = b + c := inj (((add _ _).trans eq).trans (add _ _).symm)
  exact ⟨0, congrArg (· + 0) h⟩

/-- The zero-class embedding reflects equality under the same hypothesis,
without a cancellation or decidability instance on the source. -/
public theorem embeddingOfAdditiveEmbedding (inj : ∀ {a b}, f a = f b → a = b)
    {a b : α} (e : toQ a = toQ b) : a = b := by
  have eq := congrArg (difference f add) e
  change f a - f 0 = f b - f 0 at eq
  replace eq := (crossEq _ _ _ _).mp eq
  rw [AddCommMonoid.add_comm (f 0) (f b)] at eq
  exact inj ((AddCommGroup.add_left_inj (f 0)).mp eq)

end

open Lean.Grind.CommRing

public abbrev ReflectsDisequality : Prop :=
  ∀ {α : Type u} [Semiring α] [AddRightCancel α] {a b : α}, a ≠ b → toQ a ≠ toQ b

/-- Two leaves recover arbitrary semiring elements from variable expressions.
The converse transports both sides of the interpreter agreement. -/
public theorem adapterIff :
    (type_of% @Ring.OfSemiring.of_diseq.{u}) ↔ ReflectsDisequality.{u} := by
  constructor
  · intro law α _ _ a b h
    exact law (.branch 1 (.leaf a) (.leaf b)) (.var 0) (.var 1) h
  · intro reflect α _ _ ctx lhs rhs h e
    apply reflect h
    exact (Expr.denoteAsRing_eq ctx lhs).symm.trans (e.trans (Expr.denoteAsRing_eq ctx rhs))

end OmegaChecks.InitBoundaries.RingEnvelopeExact
