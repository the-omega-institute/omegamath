/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import all OmegaInit.Data.Int.Lemmas
public import OmegaMath.Matrix.LagrangeSchur.RationalLaurentEpsilonPositive
public import OmegaMath.Matrix.LagrangeSchur.RationalCayleyWitnessNegative
public import OmegaMath.Matrix.LagrangeSchur.RationalLaurentPositivity
public import OmegaMath.Algebra.BigOperators.RangeRing

/-!
Omega original.

The concrete normalized Laurent kernel at k=n+2.
The exact normalization factor is the inverse of the positive denominator 4(n+1).
Real-weight Gram energies are nonnegative at every explicitly padded size k and
strictly negative on the existing 2k-position integer Cayley witness.
All order bridges concern existing FiniteRatio representatives and finite gaps.
No claim about the closed factorial value or a quaternion transport is added.
-/

noncomputable section
@[expose] public section

namespace Omega.LagrangeSchur.RationalLaurentNormalizedKernel

open Polynomial

/-- The raw Laurent numerator multiplied by the actual inverse of 4(k-1). -/
def kernel (n : Nat) (z : Nat → RatQuadPoly Int.zero Int.one.neg) (i j : Nat) : FiniteRatio :=
  (RationalLaurentParameters.normalizationDenominator n).inv.mul
    (RationalLaurentGramEnergy.laurentKernel
      (RationalLaurentParameters.leadingCoefficient n) (RationalLaurentParameters.epsilon n)
      z n.succ i j)

private theorem subtract_zero (x : FiniteRatio) : (x.sub FiniteRatio.zero).Equivalent x :=
  rationalRingLaws.trans
    (rationalRingLaws.add_congr (rationalRingLaws.refl x) rationalRingLaws.neg_zero)
    (rationalRingLaws.add_zero x)

private theorem inverse_nonnegative (x : FiniteRatio) (hx : RatioNonneg x) : RatioNonneg x.inv :=
  FiniteRatio.rec (motive := fun x => RatioNonneg x → RatioNonneg x.inv)
    (fun _num denPred h =>
      Int.NonNeg.rec (motive := fun num _ => RatioNonneg ((⟨num, denPred⟩ : FiniteRatio).inv))
        (fun n => Nat.rec (motive := fun n => RatioNonneg ((⟨Int.ofNat n, denPred⟩ : FiniteRatio).inv))
          (Int.NonNeg.mk Nat.zero) (fun _ _ => Int.NonNeg.mk denPred.succ) n) h) x hx

private theorem inverse_positive (x : FiniteRatio) (hx : FiniteRatio.zero.Lt x) :
    FiniteRatio.zero.Lt x.inv :=
  have nonnegative : RatioNonneg x.inv := inverse_nonnegative x (ratio_positive_nonneg x hx)
  have inverse : (x.mul x.inv).Equivalent FiniteRatio.one :=
    FiniteRatio.mul_inv_cancel x (ratio_positive_num_ne_zero x hx)
  have notEquivalent : Not (FiniteRatio.zero.Equivalent x.inv) :=
    fun h =>
      have oneZero : FiniteRatio.one.Equivalent FiniteRatio.zero :=
        rationalRingLaws.trans (rationalRingLaws.symm inverse)
          (rationalRingLaws.trans
            (rationalRingLaws.mul_congr (rationalRingLaws.refl x) (rationalRingLaws.symm h))
            (rationalRingLaws.mul_zero x))
      Int.ofNat_succ_ne_zero Nat.zero
        (Eq.trans (Eq.symm (Int.mul_one Int.one))
          (Eq.trans oneZero (Int.zero_mul Int.one)))
  And.intro
    (ratio_le_of_gap FiniteRatio.zero x.inv x.inv (subtract_zero x.inv) nonnegative)
    notEquivalent

private theorem num_zero_of_equivalent_zero (x : FiniteRatio)
    (h : x.Equivalent FiniteRatio.zero) : Eq x.num Int.zero :=
  Eq.trans (Eq.symm (Int.mul_one x.num))
    (Eq.trans h (Int.zero_mul (IntRatio.denominator x.denPred)))

private theorem positive_mul_negative (a b : FiniteRatio)
    (ha : FiniteRatio.zero.Lt a) (hb : b.Lt FiniteRatio.zero) :
    (a.mul b).Lt FiniteRatio.zero :=
  let vars := Variables.cons a (.cons b (Variables.nil rationalRing))
  have gap : (FiniteRatio.zero.sub (a.mul b)).Equivalent (a.mul (FiniteRatio.zero.sub b)) :=
    prove rationalRing rationalRingLaws vars (.sub .zero (.mul e0 e1))
      (.mul e0 (.sub .zero e1)) rfl
  have bNonzero : Not (Eq b.num Int.zero) :=
    fun h => hb.right
      (Eq.trans (Int.mul_one b.num)
        (Eq.trans h (Eq.symm (Int.zero_mul (IntRatio.denominator b.denPred)))))
  And.intro
    (ratio_le_of_gap (a.mul b) FiniteRatio.zero (a.mul (FiniteRatio.zero.sub b)) gap
      (ratio_nonneg_mul _ _ (ratio_positive_nonneg a ha)
        ((ratio_le_iff_nonneg_sub b FiniteRatio.zero).mp hb.left)))
    (fun h => Int.mul_ne_zero (ratio_positive_num_ne_zero a ha) bNonzero
      (num_zero_of_equivalent_zero (a.mul b) h))

/-- Exact finite Gram nonnegativity for the concrete normalized parameters.
Only the sampled nodes are required unit. n is the parameter k-2, not the sample size. -/
theorem energy_nonnegative (w : Nat → FiniteRatio)
    (z : Nat → RatQuadPoly Int.zero Int.one.neg) (sampleSize n extra : Nat)
    (hunit : sumRange True And
      (fun i => (QuadPoly.norm rationalRing (z i)).Equivalent FiniteRatio.one) sampleSize)
    (hcount : Eq (sampleSize.add extra) n.succ.succ) :
    FiniteRatio.zero.Le (RationalFiniteGramEnergy.energy w (kernel n z) sampleSize) :=
  let a := RationalLaurentParameters.leadingCoefficient n
  let e := RationalLaurentParameters.epsilon n
  let d := RationalLaurentParameters.normalizationDenominator n
  let rawKernel := RationalLaurentGramEnergy.laurentKernel a e z n.succ
  let raw := RationalFiniteGramEnergy.energy w rawKernel sampleSize
  let normalized := RationalFiniteGramEnergy.energy w (kernel n z) sampleSize
  have rawNonnegative : FiniteRatio.zero.Le raw :=
    RationalLaurentPositivity.energy_nonnegative w z sampleSize n.succ extra hunit hcount a e
      (RationalLaurentParameters.epsilon_nonnegative n)
      (RationalLaurentParameters.leading_gap_nonnegative n)
      (RationalLaurentParameters.band_gap_nonnegative n)
  have factorPositive : FiniteRatio.zero.Lt d.inv :=
    inverse_positive d (RationalLaurentParameters.normalization_denominator_positive n)
  have scale : normalized.Equivalent (d.inv.mul raw) :=
    RationalFiniteGramEnergy.energy_scale w d.inv rawKernel sampleSize
  let gap := d.inv.mul (raw.sub FiniteRatio.zero)
  ratio_le_of_gap FiniteRatio.zero normalized gap
    (rationalRingLaws.trans (subtract_zero normalized)
      (rationalRingLaws.trans scale
        (rationalRingLaws.mul_congr (rationalRingLaws.refl d.inv)
          (rationalRingLaws.symm (subtract_zero raw)))))
    (ratio_nonneg_mul _ _ (ratio_positive_nonneg d.inv factorPositive)
      ((ratio_le_iff_nonneg_sub FiniteRatio.zero raw).mp rawNonnegative))

/-- The actual integer witness has exactly 2k positions and strictly negative normalized energy. -/
theorem witness_energy_strictly_negative (n : Nat) :
    (RationalFiniteGramEnergy.energy (RationalCayleyLaurentWitness.weights n.succ)
      (kernel n RationalCayleyIdentifications.node)
      (RationalCayleyLaurentWitness.sampleCount n.succ)).Lt FiniteRatio.zero :=
  let a := RationalLaurentParameters.leadingCoefficient n
  let e := RationalLaurentParameters.epsilon n
  let d := RationalLaurentParameters.normalizationDenominator n
  let w := RationalCayleyLaurentWitness.weights n.succ
  let z := RationalCayleyIdentifications.node
  let count := RationalCayleyLaurentWitness.sampleCount n.succ
  let rawKernel := RationalLaurentGramEnergy.laurentKernel a e z n.succ
  let raw := RationalFiniteGramEnergy.energy w rawKernel count
  have rawNegative : raw.Lt FiniteRatio.zero :=
    RationalCayleyWitnessNegative.energy_strictly_negative n.succ a e
      (RationalLaurentEpsilonPositive.epsilon_positive n)
  have factorPositive : FiniteRatio.zero.Lt d.inv :=
    inverse_positive d (RationalLaurentParameters.normalization_denominator_positive n)
  have scaledNegative : (d.inv.mul raw).Lt FiniteRatio.zero :=
    positive_mul_negative d.inv raw factorPositive rawNegative
  have scale : (RationalFiniteGramEnergy.energy w (kernel n z) count).Equivalent (d.inv.mul raw) :=
    RationalFiniteGramEnergy.energy_scale w d.inv rawKernel count
  (IntRatio.lt_congr scale
    (show IntRatio.Equivalent FiniteRatio.zero.toRatio FiniteRatio.zero.toRatio from rfl)).mpr scaledNegative

/-- The actual normalization factor is strictly positive at every k=n+2. -/
theorem normalization_factor_positive (n : Nat) :
    FiniteRatio.zero.Lt (RationalLaurentParameters.normalizationDenominator n).inv :=
  inverse_positive (RationalLaurentParameters.normalizationDenominator n)
    (RationalLaurentParameters.normalization_denominator_positive n)

end Omega.LagrangeSchur.RationalLaurentNormalizedKernel
