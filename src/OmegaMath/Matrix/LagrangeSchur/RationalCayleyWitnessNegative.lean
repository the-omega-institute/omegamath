/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import all OmegaInit.Data.Int.Lemmas
public import OmegaMath.Matrix.LagrangeSchur.RationalComplexNormOrder
public import OmegaMath.Matrix.LagrangeSchur.RationalCayleyLaurentWitness

/-!
Omega original.

The actual integer-weight Cayley sample has
strictly negative UNNORMALIZED Laurent Gram energy whenever epsilon is strictly
positive. The constant coefficient is arbitrary because its zeroth moment
already vanishes. Negative moments use the proved real-weight conjugacy.
No denominator normalization, distinct-node theorem, or global order framework
is introduced. The sample has exactly 2m+2 stored positions, including m=0.
-/

noncomputable section
@[expose] public section

namespace Omega.LagrangeSchur.RationalCayleyWitnessNegative

open Polynomial RationalCayleyLaurentWitness

private theorem norm_conj (z : RatQuadPoly Int.zero Int.one.neg) :
    (QuadPoly.norm rationalRing (QuadPoly.conj rationalRing z)).Equivalent
      (QuadPoly.norm rationalRing z) :=
  let vars := Variables.cons z.scalar (.cons z.linear (Variables.nil rationalRing))
  rationalRingLaws.trans
    (ComplexGram.norm_eq_normSq rationalRing rationalRingLaws (QuadPoly.conj rationalRing z))
    (rationalRingLaws.trans
      (prove rationalRing rationalRingLaws vars
        (.add (Expr.add e0 (.mul .zero e1)).square (Expr.neg e1).square)
        (.add e0.square e1.square) rfl)
      (rationalRingLaws.symm (ComplexGram.norm_eq_normSq rationalRing rationalRingLaws z)))

/-- The two highest norms agree only after using the actual real-weight conjugacy. -/
theorem highest_norm_sum (m : Nat) :
    ((QuadPoly.norm rationalRing
      (RationalLaurentGramEnergy.positiveMoment (weights m) RationalCayleyIdentifications.node
        (sampleCount m) m.succ)).add
      (QuadPoly.norm rationalRing
        (RationalLaurentGramEnergy.negativeMoment (weights m) RationalCayleyIdentifications.node
          (sampleCount m) m.succ))).Equivalent
      (rationalRing.two.mul (QuadPoly.norm rationalRing
        (RationalLaurentGramEnergy.positiveMoment (weights m) RationalCayleyIdentifications.node
          (sampleCount m) m.succ))) :=
  let z := RationalLaurentGramEnergy.positiveMoment (weights m) RationalCayleyIdentifications.node
    (sampleCount m) m.succ
  let vars := Variables.cons (QuadPoly.norm rationalRing z) (Variables.nil rationalRing)
  rationalRingLaws.trans
    (rationalRingLaws.add_congr (rationalRingLaws.refl (QuadPoly.norm rationalRing z))
      (rationalRingLaws.trans
        (QuadPoly.norm_congr rationalRingLaws (negative_eq_conjugate_positive m m.succ)) (norm_conj z)))
    (prove rationalRing rationalRingLaws vars (.add e0 e0) (.mul .two e0) rfl)

theorem energy_eq_negative_twice_norm (m : Nat) (a epsilon : FiniteRatio) :
    (RationalFiniteGramEnergy.energy (weights m)
      (RationalLaurentGramEnergy.laurentKernel a epsilon RationalCayleyIdentifications.node m)
      (sampleCount m)).Equivalent
      ((epsilon.mul (rationalRing.two.mul (QuadPoly.norm rationalRing
        (RationalLaurentGramEnergy.positiveMoment (weights m) RationalCayleyIdentifications.node
          (sampleCount m) m.succ))))).neg :=
  rationalRingLaws.trans (laurent_energy_after_low_band m a epsilon)
    (rationalRingLaws.neg_congr
      (rationalRingLaws.mul_congr (rationalRingLaws.refl epsilon) (highest_norm_sum m)))

private theorem num_zero_of_zero_equivalent (x : FiniteRatio)
    (h : FiniteRatio.zero.Equivalent x) : Eq x.num Int.zero :=
  (Int.mul_one x.num).symm.trans
    (Eq.trans (Eq.symm h) (Int.zero_mul (IntRatio.denominator x.denPred)))

private theorem subtract_zero (x : FiniteRatio) : (x.sub FiniteRatio.zero).Equivalent x :=
  rationalRingLaws.trans
    (rationalRingLaws.add_congr (rationalRingLaws.refl x) rationalRingLaws.neg_zero)
    (rationalRingLaws.add_zero x)

/-- Only the two strict positive factors needed by the witness consumer are multiplied. -/
private theorem positive_mul (a b : FiniteRatio)
    (ha : FiniteRatio.zero.Lt a) (hb : FiniteRatio.zero.Lt b) :
    FiniteRatio.zero.Lt (a.mul b) :=
  And.intro
    (ratio_le_of_gap FiniteRatio.zero (a.mul b) (a.mul b) (subtract_zero (a.mul b))
      (ratio_nonneg_mul _ _ (ratio_positive_nonneg a ha) (ratio_positive_nonneg b hb)))
    (fun h => (Int.mul_ne_zero (ratio_positive_num_ne_zero a ha) (ratio_positive_num_ne_zero b hb))
      (num_zero_of_zero_equivalent (a.mul b) h))

private theorem two_positive : FiniteRatio.zero.Lt rationalRing.two :=
  And.intro
    (ratio_le_of_gap FiniteRatio.zero rationalRing.two rationalRing.two (subtract_zero rationalRing.two)
      (Int.NonNeg.mk Nat.zero.succ.succ))
    (fun h => Int.ofNat_succ_ne_zero Nat.zero.succ (num_zero_of_zero_equivalent rationalRing.two h))

private theorem neg_negative (x : FiniteRatio) (hx : FiniteRatio.zero.Lt x) :
    x.neg.Lt FiniteRatio.zero :=
  And.intro
    (ratio_le_of_gap x.neg FiniteRatio.zero x
      (rationalRingLaws.trans
        (rationalRingLaws.add_congr (rationalRingLaws.refl FiniteRatio.zero) (rationalRingLaws.neg_neg x))
        (rationalRingLaws.zero_add x))
      (ratio_positive_nonneg x hx))
    (fun h => hx.right (rationalRingLaws.symm
      (rationalRingLaws.trans (rationalRingLaws.symm (rationalRingLaws.neg_neg x))
        (rationalRingLaws.trans (rationalRingLaws.neg_congr h) rationalRingLaws.neg_zero))))

/-- Strict negativity of the complete actual finite energy, for every m including zero.
The constant a has no sign restriction; epsilon is strictly positive in FiniteRatio.Lt. -/
theorem energy_strictly_negative (m : Nat) (a epsilon : FiniteRatio)
    (hepsilon : FiniteRatio.zero.Lt epsilon) :
    (RationalFiniteGramEnergy.energy (weights m)
      (RationalLaurentGramEnergy.laurentKernel a epsilon RationalCayleyIdentifications.node m)
      (sampleCount m)).Lt FiniteRatio.zero :=
  let z := RationalLaurentGramEnergy.positiveMoment (weights m) RationalCayleyIdentifications.node
    (sampleCount m) m.succ
  have normPositive : FiniteRatio.zero.Lt (QuadPoly.norm rationalRing z) :=
    RationalComplexNormOrder.norm_positive_of_ne_zero z (positive_highest_ne_zero m)
  have magnitudePositive : FiniteRatio.zero.Lt
      (epsilon.mul (rationalRing.two.mul (QuadPoly.norm rationalRing z))) :=
    positive_mul epsilon (rationalRing.two.mul (QuadPoly.norm rationalRing z)) hepsilon
      (positive_mul rationalRing.two (QuadPoly.norm rationalRing z) two_positive normPositive)
  (IntRatio.lt_congr (energy_eq_negative_twice_norm m a epsilon)
    (show IntRatio.Equivalent FiniteRatio.zero.toRatio FiniteRatio.zero.toRatio from rfl)).mpr
      (neg_negative (epsilon.mul (rationalRing.two.mul (QuadPoly.norm rationalRing z))) magnitudePositive)

end Omega.LagrangeSchur.RationalCayleyWitnessNegative
