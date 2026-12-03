/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Matrix.LagrangeSchur.RationalCayleyHighestClosedValue
public import OmegaMath.Matrix.LagrangeSchur.RationalLaurentNormalizedKernel

/-!
Omega original.

Exact factorial/product values of the existing actual Cayley witness energy.
The factor two and the positive normalization denominator 4(k-1) remain
displayed separately. These statements are equalities, without sign hypotheses.
-/

noncomputable section
@[expose] public section

namespace Omega.LagrangeSchur.RationalCayleyEnergyClosedValue

open Polynomial
open RationalCayleyHighestClosedValue

/-- The squared norm of the actual integer-weight highest moment at 2m+2 positions. -/
theorem positive_moment_norm_closed (m : Nat) :
    (QuadPoly.norm rationalRing
      (RationalLaurentGramEnergy.positiveMoment
        (RationalCayleyLaurentWitness.weights m) RationalCayleyIdentifications.node
        (RationalCayleyLaurentWitness.sampleCount m) m.succ)).Equivalent
      ((normNumerator (m.add m).succ).mul
        (normDenominator (m.add m).succ Nat.zero).inv) :=
  Eq.subst (motive := fun z =>
    (QuadPoly.norm rationalRing z).Equivalent
      ((normNumerator (m.add m).succ).mul
        (normDenominator (m.add m).succ Nat.zero).inv))
    (Eq.symm (RationalCayleyLaurentWitness.positive_as_integer m m.succ))
    (integer_highest_norm_closed m)

/-- The complete ordered raw energy is exactly -epsilon*2*2^(2n)*(n!)^2/D,
where n=2m+1 and D=product_(j<2m+2)(1+j^2). -/
theorem raw_energy_closed (m : Nat) (a epsilon : FiniteRatio) :
    (RationalFiniteGramEnergy.energy (RationalCayleyLaurentWitness.weights m)
      (RationalLaurentGramEnergy.laurentKernel a epsilon RationalCayleyIdentifications.node m)
      (RationalCayleyLaurentWitness.sampleCount m)).Equivalent
      ((epsilon.mul (rationalRing.two.mul
        ((normNumerator (m.add m).succ).mul
          (normDenominator (m.add m).succ Nat.zero).inv)))).neg :=
  rationalRingLaws.trans
    (RationalCayleyWitnessNegative.energy_eq_negative_twice_norm m a epsilon)
    (rationalRingLaws.neg_congr
      (rationalRingLaws.mul_congr (rationalRingLaws.refl epsilon)
        (rationalRingLaws.mul_congr (rationalRingLaws.refl rationalRing.two)
          (positive_moment_norm_closed m))))

/-- Exact normalized factorial/product value at every k=n+2.
The displayed inverse of 4(n+1) multiplies the exact raw closed value.
No additional nonzero or strict-order premise is assumed. -/
theorem normalized_energy_closed (n : Nat) :
    (RationalFiniteGramEnergy.energy (RationalCayleyLaurentWitness.weights n.succ)
      (RationalLaurentNormalizedKernel.kernel n RationalCayleyIdentifications.node)
      (RationalCayleyLaurentWitness.sampleCount n.succ)).Equivalent
      (((RationalLaurentParameters.normalizationDenominator n).inv).mul
        ((RationalLaurentParameters.epsilon n).mul (rationalRing.two.mul
          ((normNumerator (n.succ.add n.succ).succ).mul
            (normDenominator (n.succ.add n.succ).succ Nat.zero).inv)))).neg :=
  let a := RationalLaurentParameters.leadingCoefficient n
  let e := RationalLaurentParameters.epsilon n
  let d := RationalLaurentParameters.normalizationDenominator n
  let w := RationalCayleyLaurentWitness.weights n.succ
  let z := RationalCayleyIdentifications.node
  let count := RationalCayleyLaurentWitness.sampleCount n.succ
  let rawKernel := RationalLaurentGramEnergy.laurentKernel a e z n.succ
  let closedMagnitude := e.mul (rationalRing.two.mul
    ((normNumerator (n.succ.add n.succ).succ).mul
      (normDenominator (n.succ.add n.succ).succ Nat.zero).inv))
  have scale :
      (RationalFiniteGramEnergy.energy w
        (RationalLaurentNormalizedKernel.kernel n z) count).Equivalent
        (d.inv.mul (RationalFiniteGramEnergy.energy w rawKernel count)) :=
    RationalFiniteGramEnergy.energy_scale w d.inv rawKernel count
  have moveNegation : (d.inv.mul closedMagnitude.neg).Equivalent
      (d.inv.mul closedMagnitude).neg :=
    let vars := Variables.cons d.inv (.cons closedMagnitude (Variables.nil rationalRing))
    prove rationalRing rationalRingLaws vars (.mul e0 (.neg e1))
      (.neg (.mul e0 e1)) rfl
  rationalRingLaws.trans scale
    (rationalRingLaws.trans
      (rationalRingLaws.mul_congr (rationalRingLaws.refl d.inv)
        (raw_energy_closed n.succ a e))
      moveNegation)

end Omega.LagrangeSchur.RationalCayleyEnergyClosedValue
