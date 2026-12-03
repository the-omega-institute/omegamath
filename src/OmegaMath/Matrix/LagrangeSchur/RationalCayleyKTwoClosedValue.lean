/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Matrix.LagrangeSchur.RationalCayleyEnergyClosedFraction

/-!
Omega original.

The k=2 member has the exact normalized value -72/125.
A closed representative calculation is followed by the existing factor-32
fraction scaling theorem. The final comparison does not expand the
288000-sized cross product.
-/

noncomputable section
@[expose] public section

namespace Omega.LagrangeSchur.RationalCayleyKTwoClosedValue

open RationalCayleyHighestClosedValue
open RationalCayleyEnergyClosedFraction

/-- The existing finite representative of -72/125: 72=8*9, 124=4*(5*6+1). -/
def value : FiniteRatio :=
  ⟨(Int.ofNat
      (Nat.zero.succ.succ.succ.succ.succ.succ.succ.succ.mul
        Nat.zero.succ.succ.succ.succ.succ.succ.succ.succ.succ)).neg,
    (Nat.zero.succ.succ.succ.succ.succ.mul
      Nat.zero.succ.succ.succ.succ.succ.succ).succ.mul
        Nat.zero.succ.succ.succ.succ⟩

private abbrev num72 : Nat :=
  Nat.zero.succ.succ.succ.succ.succ.succ.succ.succ.mul
    Nat.zero.succ.succ.succ.succ.succ.succ.succ.succ.succ

private abbrev scalePred : Nat :=
  (Nat.zero.succ.succ.succ.succ.succ.mul
    Nat.zero.succ.succ.succ.succ.succ.succ).succ

private abbrev denominatorPred : Nat :=
  scalePred.mul Nat.zero.succ.succ.succ.succ

set_option maxRecDepth 10000 in
set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- Exact representative equality: the positive magnitude is 2304/4000.
The right-hand representative keeps the common factor 32 visible. -/
private theorem magnitude_representative :
    Eq
      (((RationalLaurentParameters.epsilon Nat.zero).mul
        (normNumerator (Nat.zero.succ.add Nat.zero.succ).succ)).mul
          (combinedDenominator Nat.zero).inv)
      (⟨(Int.ofNat num72).mul (IntRatio.denominator scalePred),
        IntRatio.mulDenPred denominatorPred scalePred⟩ : FiniteRatio) :=
  rfl

/-- Cancel the displayed common factor by the proved IntRatio scaling theorem. -/
private theorem scaled_value :
    (⟨(Int.ofNat num72).mul (IntRatio.denominator scalePred),
      IntRatio.mulDenPred denominatorPred scalePred⟩ : FiniteRatio).Equivalent
      (⟨Int.ofNat num72, denominatorPred⟩ : FiniteRatio) :=
  Eq.subst (motive := fun d =>
    IntRatio.Equivalent
      (IntRatio.value ((Int.ofNat num72).mul (IntRatio.denominator scalePred)) d)
      (IntRatio.value (Int.ofNat num72) denominatorPred.succ))
    (IntRatio.nat_denominator_mul denominatorPred scalePred)
    (IntRatio.value_scale (Int.ofNat num72) denominatorPred.succ scalePred)

set_option maxRecDepth 10000 in
/-- Exact normalized energy of the actual four-position k=2 integer witness.
This specializes the general exact equality, not merely its strict sign. -/
theorem normalized_energy_k_two :
    (RationalFiniteGramEnergy.energy
      (RationalCayleyLaurentWitness.weights Nat.zero.succ)
      (RationalLaurentNormalizedKernel.kernel Nat.zero RationalCayleyIdentifications.node)
      (RationalCayleyLaurentWitness.sampleCount Nat.zero.succ)).Equivalent value :=
  have magnitude :
      (((RationalLaurentParameters.epsilon Nat.zero).mul
        (normNumerator (Nat.zero.succ.add Nat.zero.succ).succ)).mul
          (combinedDenominator Nat.zero).inv).Equivalent
      (⟨Int.ofNat num72, denominatorPred⟩ : FiniteRatio) :=
    Eq.subst (motive := fun x : FiniteRatio =>
      x.Equivalent (⟨Int.ofNat num72, denominatorPred⟩ : FiniteRatio))
      (Eq.symm magnitude_representative) scaled_value
  rationalRingLaws.trans (normalized_energy_single_fraction Nat.zero)
    (rationalRingLaws.neg_congr magnitude)

end Omega.LagrangeSchur.RationalCayleyKTwoClosedValue
