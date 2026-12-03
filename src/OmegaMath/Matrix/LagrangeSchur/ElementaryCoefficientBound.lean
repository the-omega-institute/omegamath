/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Matrix.LagrangeSchur.ElementaryCoefficientTerms
public import OmegaMath.Matrix.LagrangeSchur.UnitSequenceNormBound

/-!
Omega original.

The coefficient squared-norm bound follows from the exact number of unit-product
terms and the public rational complex Cauchy theorem. No degree framework is used.
-/

noncomputable section
@[expose] public section

namespace Omega.LagrangeSchur.ElementaryCoefficientBound

/-- The canonical squared modulus is at most choose(rootCount,j)^2.
Root values may repeat, and j may exceed the number of root positions. -/
theorem coefficient_norm_le_choose_square (roots : Sequence (RatQuadPoly Int.zero Int.one.neg))
    (hroots : Sequence.All (fun z => (QuadPoly.norm rationalRing z).Equivalent FiniteRatio.one) roots)
    (j : Nat) :
    let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
      QuadPoly.ring rationalRing
    (QuadPoly.norm rationalRing (ElementaryCoefficientTerms.coefficient gr roots j)).Le
      ((FiniteRatio.ofInt (Int.ofNat (Nat.choose
        (Sequence.sum Nat.zero Nat.add (fun _ : RatQuadPoly Int.zero Int.one.neg => Nat.zero.succ) roots) j))).square) :=
  let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
    QuadPoly.ring rationalRing
  let xs := ElementaryCoefficientTerms.terms gr roots j
  have unitTerms : Sequence.All (fun z => (QuadPoly.norm rationalRing z).Equivalent FiniteRatio.one) xs :=
    ElementaryCoefficientTerms.terms_norm_one roots hroots j
  have bound := UnitSequenceNormBound.unit_sum_norm_bound xs unitTerms
  Eq.subst (motive := fun count : Nat =>
    (QuadPoly.norm rationalRing (ElementaryCoefficientTerms.coefficient gr roots j)).Le
      ((UnitSequenceNormBound.scalarCount count).square))
    (ElementaryCoefficientTerms.terms_count gr roots j) bound

end Omega.LagrangeSchur.ElementaryCoefficientBound
