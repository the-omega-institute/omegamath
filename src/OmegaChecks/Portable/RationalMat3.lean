/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Matrix.RationalMat3

/-! Rational root coverage with strict gaps, and a missed root when the endpoints coincide. -/

noncomputable section
@[expose] public section

namespace OmegaChecks.Portable.CubicCoverage

open Omega
open Omega.FiniteRatio (zero one natDiv Equivalent Le)
open Omega.RatioInterval (Mem Rises Ordered mem_iff_of_ordered)

/-- The middle eigenvalue 2 is rational. The three bisection levels are independent. -/
theorem pathRoot (i j k : Nat) :
    let x := natDiv 2 1
    let A := RationalMat3.path
    Or (Mem x (A.risingEigenvalue ⟨zero, one⟩ i))
      (Or (Mem x (A.fallingEigenvalue ⟨natDiv 3 2, natDiv 5 2⟩ j))
        (Mem x (A.risingEigenvalue ⟨natDiv 3 1, natDiv 4 1⟩ k))) :=
  RationalMat3.mem_of_det_shifted_eq_zero RationalMat3.path_isolates (x := natDiv 2 1) rfl i j k

/-- For diag(0,2,3), even three ordered intervals with the prescribed weak signs can miss 2.
Both strict gaps in `Isolates` would be 0 < 0. -/
theorem missedRoot :
    let A : RationalMat3 := ⟨zero, zero, zero, zero, natDiv 2 1, zero, zero, zero, natDiv 3 1⟩
    let p := RatioPolynomial.value A.characteristic
    let I : RatioInterval := ⟨one.neg, zero⟩
    let J := RatioInterval.point zero
    let K : RatioInterval := ⟨zero, one⟩
    let x := natDiv 2 1
    And (And (Ordered I) (And (Ordered J) (Ordered K)))
      (And (And (Rises p I) (And (Rises (fun y => (p y).neg) J) (Rises p K)))
        (And (Not (A.Isolates I J K))
          (And (Equivalent (A.shifted x).det zero)
            (Not (Or (Mem x I) (Or (Mem x J) (Mem x K))))))) :=
  have lo := FiniteRatio.neg_nonpos FiniteRatio.zero_le_one
  have eq := FiniteRatio.le_refl zero
  have hi := FiniteRatio.zero_le_one
  have neg : Le (natDiv 12 1).neg zero := FiniteRatio.neg_nonpos (FiniteRatio.natDiv_nonneg _ _)
  have pos : Le zero (natDiv 2 1) := FiniteRatio.natDiv_nonneg _ _
  have outside : Not (Le (natDiv 2 1) one) := FiniteRatio.lt_iff_not_le.mp
    ((FiniteRatio.natDiv_lt_iff (m := 1) (m' := 2) Nat.zero_lt_one Nat.zero_lt_one).mpr
      (Nat.le_refl _))
  have outsideZero : Not (Le (natDiv 2 1) zero) :=
    fun h => outside (FiniteRatio.le_trans h hi)
  And.intro (And.intro lo (And.intro eq hi))
    (And.intro (And.intro (And.intro neg eq) (And.intro (And.intro eq eq) (And.intro eq pos)))
      (And.intro (fun h => FiniteRatio.lt_irrefl zero h.apartFirst)
        (And.intro rfl (fun h => h.elim
          (fun mem => outsideZero ((mem_iff_of_ordered (I := ⟨one.neg, zero⟩) lo).mp mem).right)
          (fun rest => rest.elim
            (fun mem => outsideZero ((mem_iff_of_ordered (I := ⟨zero, zero⟩) eq).mp mem).right)
            (fun mem => outside ((mem_iff_of_ordered (I := ⟨zero, one⟩) hi).mp mem).right))))))

end OmegaChecks.Portable.CubicCoverage
