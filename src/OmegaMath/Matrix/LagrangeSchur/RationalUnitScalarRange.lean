/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.QuadraticExt.Operations
public import OmegaMath.Matrix.LagrangeSchur.RationalComplexNormOrder

/-!
Omega original.

The scalar coordinate of a rational complex unit
lies between minus one and one in the actual FiniteRatio order. Both endpoints
are characterized by QuadPoly.Equivalent to the actual positive/negative unit.
Proofs use canonical squared norms and public nonnegative-gap/zero-norm APIs.
No real trigonometry, new carrier, cross-module private theorem, or range premise
is used.
-/

noncomputable section
@[expose] public section

namespace Omega.LagrangeSchur.RationalUnitScalarRange

open Polynomial

private theorem coordinate_unit (z : RatQuadPoly Int.zero Int.one.neg)
    (hz : (QuadPoly.norm rationalRing z).Equivalent FiniteRatio.one) :
    (z.scalar.square.add z.linear.square).Equivalent FiniteRatio.one :=
  rationalRingLaws.trans
    (rationalRingLaws.symm (ComplexGram.norm_eq_normSq rationalRing rationalRingLaws z)) hz

/-- norm(1-z)=2*(1-Re z) for a unit, as rational representative congruence. -/
theorem norm_one_sub (z : RatQuadPoly Int.zero Int.one.neg)
    (hz : (QuadPoly.norm rationalRing z).Equivalent FiniteRatio.one) :
    (QuadPoly.norm rationalRing
      (QuadPoly.sub rationalRing (QuadPoly.one rationalRing) z)).Equivalent
      (rationalRing.two.mul (FiniteRatio.one.sub z.scalar)) :=
  let vars := Variables.cons z.scalar (.cons z.linear (Variables.nil rationalRing))
  rationalRingLaws.trans
    (ComplexGram.norm_eq_normSq rationalRing rationalRingLaws
      (QuadPoly.sub rationalRing (QuadPoly.one rationalRing) z))
    (rationalRingLaws.trans
      (prove rationalRing rationalRingLaws vars
        (.add (Expr.sub .one e0).square (Expr.sub .zero e1).square)
        (.sub (.add .one (.add e0.square e1.square)) (.add e0 e0)) rfl)
      (rationalRingLaws.trans
        (rationalRingLaws.sub_congr
          (rationalRingLaws.add_congr (rationalRingLaws.refl FiniteRatio.one) (coordinate_unit z hz))
          (rationalRingLaws.refl (z.scalar.add z.scalar)))
        (prove rationalRing rationalRingLaws vars
          (.sub .two (.add e0 e0)) (.mul .two (.sub .one e0)) rfl)))

/-- norm(1+z)=2*(1+Re z) for a unit. -/
theorem norm_one_add (z : RatQuadPoly Int.zero Int.one.neg)
    (hz : (QuadPoly.norm rationalRing z).Equivalent FiniteRatio.one) :
    (QuadPoly.norm rationalRing
      (QuadPoly.add rationalRing (QuadPoly.one rationalRing) z)).Equivalent
      (rationalRing.two.mul (FiniteRatio.one.add z.scalar)) :=
  let vars := Variables.cons z.scalar (.cons z.linear (Variables.nil rationalRing))
  rationalRingLaws.trans
    (ComplexGram.norm_eq_normSq rationalRing rationalRingLaws
      (QuadPoly.add rationalRing (QuadPoly.one rationalRing) z))
    (rationalRingLaws.trans
      (prove rationalRing rationalRingLaws vars
        (.add (Expr.add .one e0).square (Expr.add .zero e1).square)
        (.add (.add .one (.add e0.square e1.square)) (.add e0 e0)) rfl)
      (rationalRingLaws.trans
        (rationalRingLaws.add_congr
          (rationalRingLaws.add_congr (rationalRingLaws.refl FiniteRatio.one) (coordinate_unit z hz))
          (rationalRingLaws.refl (z.scalar.add z.scalar)))
        (prove rationalRing rationalRingLaws vars
          (.add .two (.add e0 e0)) (.mul .two (.add .one e0)) rfl)))

private def half : FiniteRatio := ⟨Int.one, Nat.zero.succ⟩

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem half_mul_two : (half.mul rationalRing.two).Equivalent FiniteRatio.one := rfl

private theorem half_twice (a : FiniteRatio) :
    (half.mul (rationalRing.two.mul a)).Equivalent a :=
  rationalRingLaws.trans (rationalRingLaws.symm (rationalRingLaws.mul_assoc half rationalRing.two a))
    (rationalRingLaws.trans
      (rationalRingLaws.mul_congr half_mul_two (rationalRingLaws.refl a))
      (rationalRingLaws.one_mul a))

/-- Upper endpoint bound from the nonnegative half of norm(1-z). -/
theorem scalar_le_one (z : RatQuadPoly Int.zero Int.one.neg)
    (hz : (QuadPoly.norm rationalRing z).Equivalent FiniteRatio.one) :
    z.scalar.Le FiniteRatio.one :=
  let d := QuadPoly.norm rationalRing (QuadPoly.sub rationalRing (QuadPoly.one rationalRing) z)
  have recover : (half.mul d).Equivalent (FiniteRatio.one.sub z.scalar) :=
    rationalRingLaws.trans
      (rationalRingLaws.mul_congr (rationalRingLaws.refl half) (norm_one_sub z hz))
      (half_twice (FiniteRatio.one.sub z.scalar))
  ratio_le_of_gap z.scalar FiniteRatio.one (half.mul d) (rationalRingLaws.symm recover)
    (ratio_nonneg_mul _ _ (Int.NonNeg.mk Nat.zero.succ)
      (RationalComplexNormOrder.norm_nonnegative
        (QuadPoly.sub rationalRing (QuadPoly.one rationalRing) z)))

/-- Lower endpoint bound from the nonnegative half of norm(1+z). -/
theorem neg_one_le_scalar (z : RatQuadPoly Int.zero Int.one.neg)
    (hz : (QuadPoly.norm rationalRing z).Equivalent FiniteRatio.one) :
    FiniteRatio.one.neg.Le z.scalar :=
  let d := QuadPoly.norm rationalRing (QuadPoly.add rationalRing (QuadPoly.one rationalRing) z)
  have recover : (half.mul d).Equivalent (FiniteRatio.one.add z.scalar) :=
    rationalRingLaws.trans
      (rationalRingLaws.mul_congr (rationalRingLaws.refl half) (norm_one_add z hz))
      (half_twice (FiniteRatio.one.add z.scalar))
  have normalize : (z.scalar.sub FiniteRatio.one.neg).Equivalent (FiniteRatio.one.add z.scalar) :=
    prove rationalRing rationalRingLaws (Variables.cons z.scalar (Variables.nil rationalRing))
      (.sub e0 (.neg .one)) (.add .one e0) rfl
  ratio_le_of_gap FiniteRatio.one.neg z.scalar (half.mul d)
    (rationalRingLaws.trans normalize (rationalRingLaws.symm recover))
    (ratio_nonneg_mul _ _ (Int.NonNeg.mk Nat.zero.succ)
      (RationalComplexNormOrder.norm_nonnegative
        (QuadPoly.add rationalRing (QuadPoly.one rationalRing) z)))

/-- A unit has scalar one exactly when it is equivalent to the actual unit. -/
theorem scalar_eq_one_iff (z : RatQuadPoly Int.zero Int.one.neg)
    (hz : (QuadPoly.norm rationalRing z).Equivalent FiniteRatio.one) :
    Iff (z.scalar.Equivalent FiniteRatio.one)
      (QuadPoly.Equivalent rationalRing z (QuadPoly.one rationalRing)) :=
  Iff.intro
    (fun hscalar =>
      let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
        QuadPoly.ring rationalRing
      let gl : gr.Laws := QuadPoly.ringLaws rationalRingLaws
      have normZero : (QuadPoly.norm rationalRing (gr.sub gr.one z)).Equivalent FiniteRatio.zero :=
        rationalRingLaws.trans (norm_one_sub z hz)
          (rationalRingLaws.trans
            (rationalRingLaws.mul_congr (rationalRingLaws.refl rationalRing.two)
              (rationalRingLaws.sub_congr (rationalRingLaws.refl FiniteRatio.one) hscalar))
            (prove rationalRing rationalRingLaws (Variables.nil rationalRing)
              (.mul .two (.sub .one .one)) .zero rfl))
      have differenceZero : gr.eqv (gr.sub gr.one z) gr.zero :=
        (RationalComplexNormOrder.norm_eqv_zero_iff (gr.sub gr.one z)).mp normZero
      let vars := Variables.cons z (Variables.nil gr)
      gl.trans (prove gr gl vars e0 (.sub .one (.sub .one e0)) rfl)
        (gl.trans (gl.sub_congr (gl.refl gr.one) differenceZero)
          (prove gr gl vars (.sub .one .zero) .one rfl)))
    (fun h => h.left)

/-- A unit has scalar minus one exactly when it is equivalent to the negative unit. -/
theorem scalar_eq_neg_one_iff (z : RatQuadPoly Int.zero Int.one.neg)
    (hz : (QuadPoly.norm rationalRing z).Equivalent FiniteRatio.one) :
    Iff (z.scalar.Equivalent FiniteRatio.one.neg)
      (QuadPoly.Equivalent rationalRing z (QuadPoly.neg rationalRing (QuadPoly.one rationalRing))) :=
  Iff.intro
    (fun hscalar =>
      let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
        QuadPoly.ring rationalRing
      let gl : gr.Laws := QuadPoly.ringLaws rationalRingLaws
      have normZero : (QuadPoly.norm rationalRing (gr.add gr.one z)).Equivalent FiniteRatio.zero :=
        rationalRingLaws.trans (norm_one_add z hz)
          (rationalRingLaws.trans
            (rationalRingLaws.mul_congr (rationalRingLaws.refl rationalRing.two)
              (rationalRingLaws.add_congr (rationalRingLaws.refl FiniteRatio.one) hscalar))
            (prove rationalRing rationalRingLaws (Variables.nil rationalRing)
              (.mul .two (.add .one (.neg .one))) .zero rfl))
      have sumZero : gr.eqv (gr.add gr.one z) gr.zero :=
        (RationalComplexNormOrder.norm_eqv_zero_iff (gr.add gr.one z)).mp normZero
      let vars := Variables.cons z (Variables.nil gr)
      gl.trans (prove gr gl vars e0 (.sub (.add .one e0) .one) rfl)
        (gl.trans (gl.sub_congr sumZero (gl.refl gr.one))
          (prove gr gl vars (.sub .zero .one) (.neg .one) rfl)))
    (fun h => h.left)

end Omega.LagrangeSchur.RationalUnitScalarRange
