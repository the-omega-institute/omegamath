module
public import OmegaChecks.InitInventory.Quotient
import all OmegaChecks.InitInventory.EnvelopeOrder
import all Init.Grind.Ring.Envelope
import OmegaChecks.InitInventory.Replay

/-! Negation and subtraction in the commutative semiring envelope select the pinned
quotient lift even when the caller supplies its own commutative ring. -/

open Lean Lean.Grind
namespace OmegaChecks.InitBoundaries.EnvelopeProjection
open Ring.OfSemiring CommRing.OfCommSemiring
attribute [local instance] Semiring.natCast Ring.intCast Ring.zsmul

@[instance_reducible] private def productRing {α : Type} [CommRing α] : CommRing (α × α) where
  add a b := (a.1 + b.1, a.2 + b.2)
  mul a b := (a.1 * b.1, a.2 * b.2)
  neg a := (-a.1, -a.2)
  sub a b := (a.1 - b.1, a.2 - b.2)
  ofNat n := ⟨(OfNat.ofNat n, OfNat.ofNat n)⟩
  natCast := ⟨fun n => ((n : α), (n : α))⟩
  intCast := ⟨fun n => ((n : α), (n : α))⟩
  nsmul := ⟨fun n a => (n • a.1, n • a.2)⟩
  zsmul := ⟨fun n a => (n • a.1, n • a.2)⟩
  npow := ⟨fun a n => (a.1 ^ n, a.2 ^ n)⟩
  add_zero _ := Prod.ext (Semiring.add_zero _) (Semiring.add_zero _)
  add_assoc _ _ _ := Prod.ext (Semiring.add_assoc ..) (Semiring.add_assoc ..)
  add_comm _ _ := Prod.ext (Semiring.add_comm ..) (Semiring.add_comm ..)
  mul_assoc _ _ _ := Prod.ext (Semiring.mul_assoc ..) (Semiring.mul_assoc ..)
  mul_comm _ _ := Prod.ext (CommSemiring.mul_comm ..) (CommSemiring.mul_comm ..)
  mul_one _ := Prod.ext (Semiring.mul_one _) (Semiring.mul_one _)
  one_mul _ := Prod.ext (Semiring.one_mul _) (Semiring.one_mul _)
  left_distrib _ _ _ := Prod.ext (Semiring.left_distrib ..) (Semiring.left_distrib ..)
  right_distrib _ _ _ := Prod.ext (Semiring.right_distrib ..) (Semiring.right_distrib ..)
  mul_zero _ := Prod.ext (Semiring.mul_zero _) (Semiring.mul_zero _)
  zero_mul _ := Prod.ext (Semiring.zero_mul _) (Semiring.zero_mul _)
  pow_zero _ := Prod.ext (Semiring.pow_zero _) (Semiring.pow_zero _)
  pow_succ _ _ := Prod.ext (Semiring.pow_succ ..) (Semiring.pow_succ ..)
  ofNat_succ _ := Prod.ext (Semiring.ofNat_succ _) (Semiring.ofNat_succ _)
  ofNat_eq_natCast _ := Prod.ext (Semiring.ofNat_eq_natCast _) (Semiring.ofNat_eq_natCast _)
  nsmul_eq_natCast_mul _ _ := Prod.ext (Semiring.nsmul_eq_natCast_mul ..) (Semiring.nsmul_eq_natCast_mul ..)
  neg_add_cancel _ := Prod.ext (Ring.neg_add_cancel _) (Ring.neg_add_cancel _)
  sub_eq_add_neg _ _ := Prod.ext (Ring.sub_eq_add_neg ..) (Ring.sub_eq_add_neg ..)
  neg_zsmul _ _ := Prod.ext (Ring.neg_zsmul ..) (Ring.neg_zsmul ..)
  zsmul_natCast_eq_nsmul _ _ := Prod.ext (Ring.zsmul_natCast_eq_nsmul ..) (Ring.zsmul_natCast_eq_nsmul ..)
  intCast_ofNat _ := Prod.ext (Ring.intCast_ofNat _) (Ring.intCast_ofNat _)
  intCast_neg _ := Prod.ext (Ring.intCast_neg _) (Ring.intCast_neg _)

private abbrev bits := private_decl% EnvelopeOrder.xorRing
private abbrev base := bits.toCommSemiring

/-- The extra commutative ring premise is inhabited on the representative carrier. -/
@[instance_reducible] private def representativeRing : CommRing (Bool × Bool) := @productRing Bool bits

private abbrev diagonal (b : Bool) := (b, b)

private theorem related : @r Bool base.toSemiring (diagonal true) (diagonal false) := ⟨false, rfl⟩

public theorem refuteProjection (r : Bool × Bool → Bool × Bool → Prop) :
    RepresentativeQuotient.point r (true, true) ≠ RepresentativeQuotient.point r (false, false) :=
  fun equal => Bool.noConfusion (congrArg Prod.fst equal)

private abbrev negSample {α : Type} [s : CommSemiring α] [extra : CommRing (Q α)] (q : Q α) :=
  @Neg.neg _ (@instNegQ α s extra) q

private abbrev subSample {α : Type} [s : CommSemiring α] [extra : CommRing (Q α)] (q : Q α) :=
  @Sub.sub _ (@instSubQ α s extra) (Q.mk (0, 0)) q

private abbrev negSignature.{u} := ∀ {α : Type u} [CommSemiring α] [CommRing (Q α)], Neg (Q α)
private abbrev subSignature.{u} := ∀ {α : Type u} [CommSemiring α] [CommRing (Q α)], Sub (Q α)

public def supports (owner name : Name) : Bool :=
  owner == `Init.Grind.Ring.Envelope && [``instNegQ, ``instSubQ].contains name

/-- Inspect the pinned lift at an open quotient argument and arbitrary caller instance.
Its coherence at the two related diagonal representatives would identify their payloads. -/
public def certifyDeclaration (official visible evidence : Environment) (owner : Name) (source : ConstantInfo) : IO Unit := do
  let name := source.name
  unless supports owner name && (source matches .defnInfo _) && !source.isUnsafe && !source.isPartial &&
      source.numLevelParams == 1 do throw <| IO.userError s!"unexpected envelope projection {owner}/{name}"
  let some idx := visible.getModuleIdx? owner | throw <| IO.userError s!"missing defining module {owner}"
  let some exported := visible.find? name | throw <| IO.userError s!"missing public declaration {name}"
  let (sample, signature) := if name == ``instNegQ then (``negSample, ``negSignature) else (``subSample, ``subSignature)
  let some sig := evidence.find? signature | throw <| IO.userError s!"missing projected signature {signature}"
  let expectedType := sig.instantiateValueLevelParams! (source.levelParams.map Level.param)
  unless visible.getModuleIdxFor? name == some idx && exported.type.equal source.type &&
      Kernel.isDefEqGuarded visible {} source.type expectedType do throw <| IO.userError s!"wrong public signature of {name}"
  let some test := evidence.find? sample | throw <| IO.userError s!"missing {sample}"
  let clean ← replayBoundaryDependencies official evidence [``representativeRing, ``base, ``related, ``refuteProjection]
  let some actualRing := clean.find? ``representativeRing | throw <| IO.userError "missing representative ring"
  let pair := mkApp2 (mkConst ``Prod [0,0]) (mkConst ``Bool) (mkConst ``Bool)
  unless Kernel.isDefEqGuarded clean {} actualRing.type (mkApp (mkConst ``CommRing [0]) pair) do
    throw <| IO.userError "incorrect commutative ring on the representative carrier"
  let some refuter := clean.find? ``refuteProjection | throw <| IO.userError "missing diagonal refutation"
  let relation := Expr.forallE `x pair (.forallE `y pair (.sort .zero) .default) .default
  let point := mkApp2 (mkConst ``RepresentativeQuotient.point [1]) pair (.bvar 0)
  let d (b : Name) := mkApp (mkConst ``diagonal) (mkConst b)
  let equality := mkApp3 (mkConst ``Eq [1]) pair (mkApp point (d ``Bool.true)) (mkApp point (d ``Bool.false))
  let expected := Expr.forallE `r relation (.forallE `equal equality (mkConst ``False) .default) .default
  unless Kernel.isDefEqGuarded clean {} refuter.type expected do throw <| IO.userError "wrong diagonal refutation"
  let testBody := test.value!
  let check : MetaM Unit := Meta.forallTelescope test.type fun args _ => do
    let #[α, s, extra, q] := args | throwError "expected the two class instances and one quotient input"
    let ctx ← getLCtx
    let call := testBody.beta args
    unless call.getUsedConstantsAsSet.contains name do throwError "missing public instance {name}"
    let extraType ← Meta.inferType extra
    let quotientType ← Meta.inferType q
    unless Kernel.isDefEqGuarded visible ctx extraType (mkApp (mkConst ``CommRing [0]) quotientType) do
      throwError "unexpected envelope class premise for {name}"
    let qType ← ofExceptKernelException (Kernel.whnf visible ctx quotientType)
    unless qType.isAppOfArity ``Quot 2 && Kernel.isDefEqGuarded visible ctx qType.getAppArgs[0]!
        (mkApp2 (mkConst ``Prod [0,0]) α α) do throwError "unexpected quotient carrier of {name}"
    let result ← ofExceptKernelException (Kernel.check visible ctx call)
    unless Kernel.isDefEqGuarded visible ctx result quotientType do throwError "unexpected projection result"
    let primitive ← ofExceptKernelException (Kernel.whnf visible ctx call)
    unless primitive.isAppOfArity ``Quot.lift 6 && primitive.appArg! == q do
      throwError "no public primitive lift on the variable quotient for {name}"
    let partialLift := primitive.appFn!.appFn!
    let type ← ofExceptKernelException (Kernel.check visible ctx partialLift)
    let .forallE _ coherence _ _ ← ofExceptKernelException (Kernel.whnf visible ctx type)
      | throwError "no primitive coherence for {name}"
    let specialized := (← Meta.mkLambdaFVars #[α,s] coherence).beta #[mkConst ``Bool, mkConst ``base]
    unless !specialized.hasFVar do throwError "coherence retained the arbitrary commutative ring or the variable"
    Meta.withLocalDeclD `respect specialized fun h => do
      let ctx ← getLCtx
      let claim ← ofExceptKernelException (Kernel.check evidence ctx
        (mkApp3 h (d ``Bool.true) (d ``Bool.false) (mkConst ``related)))
      let some (_, left, right) := (← ofExceptKernelException (Kernel.whnf evidence ctx claim)).eq?
        | throwError "coherence did not give an equality"
      for (side, bit) in [(left, ``Bool.true), (right, ``Bool.false)] do
        let value ← ofExceptKernelException (Kernel.whnf evidence ctx side)
        unless value.isAppOfArity ``Quot.mk 3 && Kernel.isDefEqGuarded evidence ctx value.appArg! (d bit) do
          throwError "wrong representative in the lift coherence of {name}"
  check.run' |>.toIO' {fileName := "<public commutative ring envelope>", fileMap := default} {env := evidence}

public def certify (official visible evidence : Environment) (name : Name) : IO Unit := do
  let some source := official.find? name | throw <| IO.userError s!"missing projection {name}"
  certifyDeclaration official visible evidence `Init.Grind.Ring.Envelope source

end OmegaChecks.InitBoundaries.EnvelopeProjection
