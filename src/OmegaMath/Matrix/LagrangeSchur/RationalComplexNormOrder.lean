/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import all OmegaInit.Data.Int.Lemmas
public import OmegaMath.Matrix.LagrangeSchur.ComplexGram
public import OmegaMath.Matrix.LagrangeSchur.Order

/-!
Omega original.

The canonical Q(i) norm is nonnegative, vanishes exactly at the zero
equivalence class, and is strictly positive on every other class.
All coordinates are existing finite rational representatives, with arbitrary
positive denominators. No integer-coordinate or inverse premise is used.
-/

noncomputable section
@[expose] public section

namespace Omega.LagrangeSchur.RationalComplexNormOrder

private theorem ratio_eqv_zero_iff (x : FiniteRatio) :
    Iff (x.Equivalent FiniteRatio.zero) (Eq x.num Int.zero) :=
  Iff.intro
    (fun h => (Int.mul_one x.num).symm.trans
      (Eq.trans h (Int.zero_mul (IntRatio.denominator x.denPred))))
    (fun h => (Int.mul_one x.num).trans
      (h.trans (Int.zero_mul (IntRatio.denominator x.denPred)).symm))

private theorem ratio_nonnegative_congr {a b : FiniteRatio}
    (h : a.Equivalent b) (ha : RatioNonneg a) : RatioNonneg b :=
  (Int.nonneg_mul_ofNat_succ b.num a.denPred).mp
    (Eq.subst (motive := Int.NonNeg) h
      ((Int.nonneg_mul_ofNat_succ a.num b.denPred).mpr ha))

/-- Clearing the two positive denominators reduces to integer squares. -/
private theorem square_sum_zero (x y : FiniteRatio)
    (h : (x.square.add y.square).Equivalent FiniteRatio.zero) :
    And (x.Equivalent FiniteRatio.zero) (y.Equivalent FiniteRatio.zero) :=
  let dx := IntRatio.denominator x.denPred
  let dy := IntRatio.denominator y.denPred
  have numer : Eq (x.square.add y.square).num
      ((Int.square (x.num.mul dy)).add (Int.square (y.num.mul dx))) :=
    (Eq.map₂ Int.add
      (congrArg (Int.square x.num).mul (IntRatio.denominator_mul y.denPred y.denPred))
      (congrArg (Int.square y.num).mul (IntRatio.denominator_mul x.denPred x.denPred))).trans
      (Eq.map₂ Int.add (Int.square_mul x.num dy).symm (Int.square_mul y.num dx).symm)
  have cross : And (Eq (x.num.mul dy) Int.zero) (Eq (y.num.mul dx) Int.zero) :=
    (Int.sum_of_two_squares_eq_zero (x.num.mul dy) (y.num.mul dx)).mp
      (numer.symm.trans ((ratio_eqv_zero_iff (x.square.add y.square)).mp h))
  And.intro
    ((ratio_eqv_zero_iff x).mpr
      (Int.eq_of_mul_eq_mul_right (Int.ofNat_succ_ne_zero y.denPred)
        (cross.left.trans (Int.zero_mul dy).symm)))
    ((ratio_eqv_zero_iff y).mpr
      (Int.eq_of_mul_eq_mul_right (Int.ofNat_succ_ne_zero x.denPred)
        (cross.right.trans (Int.zero_mul dx).symm)))

private theorem norm_zero :
    (QuadPoly.norm rationalRing
      (QuadPoly.zero rationalRing : RatQuadPoly Int.zero Int.one.neg)).Equivalent
        FiniteRatio.zero :=
  rationalRingLaws.trans
    (ComplexGram.norm_eq_normSq rationalRing rationalRingLaws (QuadPoly.zero rationalRing))
    (rationalRingLaws.trans
      (rationalRingLaws.add_congr (rationalRingLaws.mul_zero rationalRing.zero)
        (rationalRingLaws.mul_zero rationalRing.zero))
      (rationalRingLaws.add_zero rationalRing.zero))

/-- This is the existing numerator-based nonnegativity predicate. -/
theorem norm_nonnegative (z : RatQuadPoly Int.zero Int.one.neg) :
    RatioNonneg (QuadPoly.norm rationalRing z) :=
  ratio_nonnegative_congr
    (rationalRingLaws.symm (ComplexGram.norm_eq_normSq rationalRing rationalRingLaws z))
    (ratio_nonneg_add _ _ (ratio_nonneg_square z.scalar) (ratio_nonneg_square z.linear))

/-- The zero test is equivalence of representatives, not equality of structures. -/
theorem norm_eqv_zero_iff (z : RatQuadPoly Int.zero Int.one.neg) :
    Iff ((QuadPoly.norm rationalRing z).Equivalent FiniteRatio.zero)
      (QuadPoly.Equivalent rationalRing z (QuadPoly.zero rationalRing)) :=
  Iff.intro
    (fun h => square_sum_zero z.scalar z.linear
      (rationalRingLaws.trans
        (rationalRingLaws.symm (ComplexGram.norm_eq_normSq rationalRing rationalRingLaws z)) h))
    (fun h => rationalRingLaws.trans (QuadPoly.norm_congr rationalRingLaws h) norm_zero)

/-- A nonzero Q(i) equivalence class has strictly positive canonical norm. -/
theorem norm_positive_of_ne_zero (z : RatQuadPoly Int.zero Int.one.neg)
    (hz : Not (QuadPoly.Equivalent rationalRing z (QuadPoly.zero rationalRing))) :
    FiniteRatio.zero.Lt (QuadPoly.norm rationalRing z) :=
  And.intro
    (ratio_le_of_gap FiniteRatio.zero (QuadPoly.norm rationalRing z)
      (QuadPoly.norm rationalRing z)
      (rationalRingLaws.trans
        (rationalRingLaws.add_congr
          (rationalRingLaws.refl (QuadPoly.norm rationalRing z)) rationalRingLaws.neg_zero)
        (rationalRingLaws.add_zero (QuadPoly.norm rationalRing z)))
      (norm_nonnegative z))
    (fun h => hz ((norm_eqv_zero_iff z).mp (rationalRingLaws.symm h)))

end Omega.LagrangeSchur.RationalComplexNormOrder
