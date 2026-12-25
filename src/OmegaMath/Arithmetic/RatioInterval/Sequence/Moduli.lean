/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Arithmetic.RatioInterval.Sequence.Basic
public import OmegaMath.Arithmetic.RatioInterval.Width
public import OmegaInit.Data.Nat.MinMax

/-!
Omega original.

Moduli of sums and products of sequences of intervals, computed from moduli of the terms and
bounds for their magnitudes.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioInterval.Sequence

open FiniteRatio (Le Lt zero equivalent_symm)

/-- The sum has the modulus that sends `ε` to the greater of the moduli of the two terms at
`ε / 2`. -/
theorem modulus_add {I J : Nat → RatioInterval} {μ ν : FiniteRatio → Nat} (hI : Modulus μ I)
    (hJ : Modulus ν J) : Modulus (fun ε => Nat.max (μ ε.half) (ν ε.half)) (add I J) :=
  fun ε hε k hk =>
    have half := FiniteRatio.half_pos hε
    FiniteRatio.le_trans (abs_width_add_le (I k) (J k)) (FiniteRatio.le_trans
      (FiniteRatio.add_le_add
        (hI ε.half half k (Nat.le_trans (Nat.le_max_left _ _) hk))
        (hJ ε.half half k (Nat.le_trans (Nat.le_max_right _ _) hk)))
      (FiniteRatio.le_of_equivalent (FiniteRatio.half_add_half ε)))

/-- From the index `μ (ε / (2 A))` on, `A` times the absolute width is at most `ε / 2`. For `A = 0`
that index carries no information, and the product is zero. -/
private theorem mul_abs_width_le_half {I : Nat → RatioInterval} {μ : FiniteRatio → Nat}
    (hI : Modulus μ I) {A ε : FiniteRatio} (hA : Le zero A) (hε : Lt zero ε) {k : Nat}
    (hk : Nat.le (μ (ε.mul (A.add A).inv)) k) : Le (A.mul (I k).width.abs) ε.half :=
  (FiniteRatio.equivalent_or_lt_of_le hA).elim
    (fun z => FiniteRatio.le_trans
      (FiniteRatio.le_of_equivalent (FiniteRatio.mul_eq_zero_iff.mpr
        (Or.inl (equivalent_symm z))))
      (FiniteRatio.half_pos hε).left)
    (fun pos => FiniteRatio.mul_le_half_of_pos pos (hI _
      (FiniteRatio.mul_pos hε (FiniteRatio.inv_pos_iff.mpr
        (FiniteRatio.lt_of_lt_of_le pos (FiniteRatio.lt_add_of_pos pos A).left))) k hk))

/-- When `A` and `B` bound the magnitudes of the factors, the product has the modulus that sends
`ε` to the greater of the first modulus at `ε / (2 B)` and the second at `ε / (2 A)`. The reciprocal
of zero is zero, which covers a factor that is constantly `[0, 0]`. -/
theorem modulus_mul {I J : Nat → RatioInterval} {μ ν : FiniteRatio → Nat} (hI : Modulus μ I)
    (hJ : Modulus ν J) {A B : FiniteRatio} (hA : ∀ k, Le (I k).magnitude A)
    (hB : ∀ k, Le (J k).magnitude B) :
    Modulus (fun ε => Nat.max (μ (ε.mul (B.add B).inv)) (ν (ε.mul (A.add A).inv))) (mul I J) :=
  fun ε hε k hk =>
    have A0 : Le zero A := FiniteRatio.le_trans (magnitude_nonneg (I k)) (hA k)
    have B0 : Le zero B := FiniteRatio.le_trans (magnitude_nonneg (J k)) (hB k)
    have widthI := mul_abs_width_le_half hI B0 hε (Nat.le_trans (Nat.le_max_left _ _) hk)
    have widthJ := mul_abs_width_le_half hJ A0 hε (Nat.le_trans (Nat.le_max_right _ _) hk)
    FiniteRatio.le_trans (abs_width_mul_le (I k) (J k)) (FiniteRatio.le_trans
      (FiniteRatio.add_le_add
        (FiniteRatio.le_trans
          (FiniteRatio.mul_le_mul_of_nonneg_right (FiniteRatio.abs_nonneg _) (hA k)) widthJ)
        (FiniteRatio.le_trans
          (FiniteRatio.mul_le_mul_of_nonneg_right (FiniteRatio.abs_nonneg _) (hB k)) widthI))
      (FiniteRatio.le_of_equivalent (FiniteRatio.half_add_half ε)))

end Omega.RatioInterval.Sequence
