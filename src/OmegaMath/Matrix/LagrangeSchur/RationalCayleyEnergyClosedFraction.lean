/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import all OmegaInit.Data.Nat.Lemmas
import all OmegaInit.Data.Int.Lemmas
public import OmegaMath.Matrix.LagrangeSchur.RationalCayleyEnergyClosedValue

/-!
Omega original.

The exact negative energy written with the single denominator
2(k-1)*product_(j<2k)(1+j^2). Only the existing rational inverse is used.
-/

noncomputable section
@[expose] public section

namespace Omega.LagrangeSchur.RationalCayleyEnergyClosedFraction

open Polynomial RationalCayleyHighestClosedValue

/-- Since k=n+2, this is 2(k-1), without a natural subtraction. -/
def halfNormalization (n : Nat) : FiniteRatio :=
  rationalRing.two.mul (FiniteRatio.ofInt (Int.ofNat n.succ))

/-- The exact denominator 2(k-1)*product_(j<2k)(1+j^2). -/
def combinedDenominator (n : Nat) : FiniteRatio :=
  (halfNormalization n).mul (normDenominator (n.succ.add n.succ).succ Nat.zero)

private theorem inverse_unique (x a b : FiniteRatio)
    (ha : (x.mul a).Equivalent FiniteRatio.one)
    (hb : (x.mul b).Equivalent FiniteRatio.one) : a.Equivalent b :=
  let vars := Variables.cons x (.cons a (.cons b (Variables.nil rationalRing)))
  rationalRingLaws.trans (rationalRingLaws.symm (rationalRingLaws.one_mul a))
    (rationalRingLaws.trans
      (rationalRingLaws.mul_congr (rationalRingLaws.symm hb) (rationalRingLaws.refl a))
      (rationalRingLaws.trans
        (prove rationalRing rationalRingLaws vars
          (.mul (.mul e0 e2) e1) (.mul (.mul e0 e1) e2) rfl)
        (rationalRingLaws.trans
          (rationalRingLaws.mul_congr ha (rationalRingLaws.refl b))
          (rationalRingLaws.one_mul b))))

private theorem inverse_product (a b : FiniteRatio)
    (ha : Not (Eq a.num Int.zero)) (hb : Not (Eq b.num Int.zero)) :
    (a.inv.mul b.inv).Equivalent (a.mul b).inv :=
  let vars := Variables.cons a (.cons b (.cons a.inv (.cons b.inv (Variables.nil rationalRing))))
  have left : ((a.mul b).mul (a.inv.mul b.inv)).Equivalent FiniteRatio.one :=
    rationalRingLaws.trans
      (prove rationalRing rationalRingLaws vars
        (.mul (.mul e0 e1) (.mul e2 e3)) (.mul (.mul e0 e2) (.mul e1 e3)) rfl)
      (rationalRingLaws.trans
        (rationalRingLaws.mul_congr (FiniteRatio.mul_inv_cancel a ha)
          (FiniteRatio.mul_inv_cancel b hb))
        (rationalRingLaws.one_mul FiniteRatio.one))
  inverse_unique (a.mul b) (a.inv.mul b.inv) (a.mul b).inv left
    (FiniteRatio.mul_inv_cancel (a.mul b) (Int.mul_ne_zero ha hb))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem four_eq_two_square :
    (FiniteRatio.ofInt (Int.ofNat Nat.zero.succ.succ.succ.succ)).Equivalent
      rationalRing.two.square := rfl

private theorem normalization_factor (n : Nat) :
    (RationalLaurentParameters.normalizationDenominator n).Equivalent
      (rationalRing.two.mul (halfNormalization n)) :=
  rationalRingLaws.trans
    (rationalRingLaws.mul_congr four_eq_two_square
      (rationalRingLaws.refl (FiniteRatio.ofInt (Int.ofNat n.succ))))
    (rationalRingLaws.mul_assoc rationalRing.two rationalRing.two
      (FiniteRatio.ofInt (Int.ofNat n.succ)))

private theorem num_zero_iff (x : FiniteRatio) :
    Iff (x.Equivalent FiniteRatio.zero) (Eq x.num Int.zero) :=
  Iff.intro
    (fun h => Eq.trans (Eq.symm (Int.mul_one x.num))
      (Eq.trans h (Int.zero_mul (IntRatio.denominator x.denPred))))
    (fun h => Eq.trans (Int.mul_one x.num)
      (Eq.trans h (Eq.symm (Int.zero_mul (IntRatio.denominator x.denPred)))))

private theorem half_normalization_num_ne_zero (n : Nat) :
    Not (Eq (halfNormalization n).num Int.zero) :=
  fun hz =>
    have productZero : (rationalRing.two.mul (halfNormalization n)).Equivalent FiniteRatio.zero :=
      (num_zero_iff (rationalRing.two.mul (halfNormalization n))).mpr
        (Eq.trans (congrArg (fun t : Int => rationalRing.two.num.mul t) hz)
          (Int.mul_zero rationalRing.two.num))
    have originalZero : (RationalLaurentParameters.normalizationDenominator n).Equivalent
        FiniteRatio.zero :=
      rationalRingLaws.trans (normalization_factor n) productZero
    ratio_positive_num_ne_zero (RationalLaurentParameters.normalizationDenominator n)
      (RationalLaurentParameters.normalization_denominator_positive n)
      ((num_zero_iff (RationalLaurentParameters.normalizationDenominator n)).mp originalZero)

/-- The factor 2/[4(k-1)] is exactly the inverse of 2(k-1). -/
theorem normalization_two_cancel (n : Nat) :
    ((RationalLaurentParameters.normalizationDenominator n).inv.mul rationalRing.two).Equivalent
      (halfNormalization n).inv :=
  let d := RationalLaurentParameters.normalizationDenominator n
  let h := halfNormalization n
  have left : (h.mul (d.inv.mul rationalRing.two)).Equivalent FiniteRatio.one :=
    let vars := Variables.cons h (.cons d.inv (.cons rationalRing.two (Variables.nil rationalRing)))
    rationalRingLaws.trans
      (prove rationalRing rationalRingLaws vars
        (.mul e0 (.mul e1 e2)) (.mul (.mul e2 e0) e1) rfl)
      (rationalRingLaws.trans
        (rationalRingLaws.mul_congr (rationalRingLaws.symm (normalization_factor n))
          (rationalRingLaws.refl d.inv))
        (FiniteRatio.mul_inv_cancel d
          (ratio_positive_num_ne_zero d
            (RationalLaurentParameters.normalization_denominator_positive n))))
  inverse_unique h (d.inv.mul rationalRing.two) h.inv left
    (FiniteRatio.mul_inv_cancel h (half_normalization_num_ne_zero n))

/-- Exact factorial/product negative value of the actual normalized witness.
For k=n+2 and s=2k-1, the RHS is
-epsilon * 2^(s+s) * (s!)^2 / [2(k-1)*product_(j<2k)(1+j^2)].
This is an equality; sign and injectivity conclusions are separate. -/
theorem normalized_energy_single_fraction (n : Nat) :
    (RationalFiniteGramEnergy.energy (RationalCayleyLaurentWitness.weights n.succ)
      (RationalLaurentNormalizedKernel.kernel n RationalCayleyIdentifications.node)
      (RationalCayleyLaurentWitness.sampleCount n.succ)).Equivalent
      (((RationalLaurentParameters.epsilon n).mul
        (normNumerator (n.succ.add n.succ).succ)).mul (combinedDenominator n).inv).neg :=
  let d := RationalLaurentParameters.normalizationDenominator n
  let e := RationalLaurentParameters.epsilon n
  let p := normNumerator (n.succ.add n.succ).succ
  let f := normDenominator (n.succ.add n.succ).succ Nat.zero
  have rearrange :
      (d.inv.mul (e.mul (rationalRing.two.mul (p.mul f.inv)))).Equivalent
        ((e.mul p).mul ((d.inv.mul rationalRing.two).mul f.inv)) :=
    let vars := Variables.cons d.inv (.cons e (.cons rationalRing.two
      (.cons p (.cons f.inv (Variables.nil rationalRing)))))
    prove rationalRing rationalRingLaws vars
      (.mul e0 (.mul e1 (.mul e2 (.mul e3 e4))))
      (.mul (.mul e1 e3) (.mul (.mul e0 e2) e4)) rfl
  have merged : ((d.inv.mul rationalRing.two).mul f.inv).Equivalent
      (combinedDenominator n).inv :=
    rationalRingLaws.trans
      (rationalRingLaws.mul_congr (normalization_two_cancel n) (rationalRingLaws.refl f.inv))
      (inverse_product (halfNormalization n) f (half_normalization_num_ne_zero n)
        (norm_denominator_num_ne_zero (n.succ.add n.succ).succ Nat.zero))
  rationalRingLaws.trans (RationalCayleyEnergyClosedValue.normalized_energy_closed n)
    (rationalRingLaws.neg_congr
      (rationalRingLaws.trans rearrange
        (rationalRingLaws.mul_congr (rationalRingLaws.refl (e.mul p)) merged)))

end Omega.LagrangeSchur.RationalCayleyEnergyClosedFraction
