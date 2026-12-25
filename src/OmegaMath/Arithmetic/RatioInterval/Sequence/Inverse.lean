/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Arithmetic.RatioInterval.Sequence.Bounds
public import OmegaMath.Arithmetic.RatioInterval.Inverse
public import OmegaInit.Data.Nat.MinMax

/-!
Omega original.

Inverses of sequences of intervals. Away from zero, a sequence keeps its bounds exactly when its
inverse does, and a modulus of the sequence gives one of the inverse.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioInterval.Sequence

open FiniteRatio (Le Lt zero)

/-- In a sequence that avoids zero and keeps its bounds, the sign at an index is the sign from some
index on. -/
theorem eventually_sign {I : Nat → RatioInterval} (s : AvoidsZero I) (h : Keeps I) (k : Nat) :
    Or
      (And (And (Lt zero (I k).lower) (Lt zero (I k).upper))
        (Exists (fun N => ∀ m, Nat.le N m →
          And (Lt zero (I m).lower) (Lt zero (I m).upper))))
      (And (And (Lt (I k).lower zero) (Lt (I k).upper zero))
        (Exists (fun N => ∀ m, Nat.le N m →
          And (Lt (I m).lower zero) (Lt (I m).upper zero)))) :=
  Or.elim (s k)
    (fun p => Or.inl (And.intro p
      (((h k zero).left (FiniteRatio.lt_iff_not_le.mp p.left)).elim (fun N hN =>
        Exists.intro N (fun m hm => Or.elim (s m) (fun q => q)
          (fun q => False.elim (hN m hm (FiniteRatio.le_of_lt q.left))))))))
    (fun n => Or.inr (And.intro n
      (((h k zero).right (FiniteRatio.lt_iff_not_le.mp n.right)).elim (fun N hN =>
        Exists.intro N (fun m hm => Or.elim (s m)
          (fun q => False.elim (hN m hm (FiniteRatio.le_of_lt q.right)))
          (fun q => q))))))

/-- A bound strictly below the inverse of an upper endpoint is kept when it has the sign of the
upper endpoints from some index on. -/
private theorem keeps_inv_lower {I : Nat → RatioInterval} (h : Keeps I) {k N : Nat}
    {x : FiniteRatio}
    (sk : Or (And (Lt zero (I k).upper) (Lt zero x))
      (And (Lt (I k).upper zero) (Lt x zero)))
    (sN : ∀ m, Nat.le N m → Or (And (Lt zero (I m).upper) (Lt zero x))
      (And (Lt (I m).upper zero) (Lt x zero)))
    (hx : Not (Le (I k).upper.inv x)) :
    Exists (fun M => ∀ m, Nat.le M m → Not (Le (I m).upper.inv x)) :=
  ((h k x.inv).right (fun g => hx ((FiniteRatio.inv_le_comm sk).mpr g))).elim (fun M hM =>
    Exists.intro (Nat.max N M) (fun m hm g =>
      hM m (Nat.le_trans (Nat.le_max_right N M) hm)
        ((FiniteRatio.inv_le_comm
          (sN m (Nat.le_trans (Nat.le_max_left N M) hm))).mp g)))

/-- A bound strictly above the inverse of a lower endpoint is kept when it has the sign of the
lower endpoints from some index on. -/
private theorem keeps_inv_upper {I : Nat → RatioInterval} (h : Keeps I) {k N : Nat}
    {x : FiniteRatio}
    (sk : Or (And (Lt zero (I k).lower) (Lt zero x))
      (And (Lt (I k).lower zero) (Lt x zero)))
    (sN : ∀ m, Nat.le N m → Or (And (Lt zero (I m).lower) (Lt zero x))
      (And (Lt (I m).lower zero) (Lt x zero)))
    (hx : Not (Le x (I k).lower.inv)) :
    Exists (fun M => ∀ m, Nat.le M m → Not (Le x (I m).lower.inv)) :=
  ((h k x.inv).left (fun g => hx ((FiniteRatio.le_inv_comm sk).mp g))).elim (fun M hM =>
    Exists.intro (Nat.max N M) (fun m hm g =>
      hM m (Nat.le_trans (Nat.le_max_right N M) hm)
        ((FiniteRatio.le_inv_comm
          (sN m (Nat.le_trans (Nat.le_max_left N M) hm))).mpr g)))

/-- The inverse of a sequence that avoids zero and keeps its bounds keeps its bounds. -/
theorem keeps_inv {I : Nat → RatioInterval} (s : AvoidsZero I) (h : Keeps I) :
    Keeps (inv I) := fun k x =>
  (eventually_sign s h k).elim
    (fun p => p.right.elim (fun N hN => And.intro
      (fun hx => (FiniteRatio.lt_or_le zero x).elim
        (fun x0 => keeps_inv_lower h (N := N)
          (Or.inl (And.intro p.left.right x0))
          (fun m hm => Or.inl (And.intro (hN m hm).right x0)) hx)
        (fun x0 => Exists.intro N (fun m hm g =>
          FiniteRatio.lt_iff_not_le.mp (FiniteRatio.inv_pos_iff.mpr (hN m hm).right)
            (FiniteRatio.le_trans g x0))))
      (fun hx =>
        have x0 : Lt zero x := FiniteRatio.lt_of_lt_of_le
          (FiniteRatio.inv_pos_iff.mpr p.left.left) (FiniteRatio.le_of_not_le hx)
        keeps_inv_upper h (N := N) (Or.inl (And.intro p.left.left x0))
          (fun m hm => Or.inl (And.intro (hN m hm).left x0)) hx)))
    (fun n => n.right.elim (fun N hN => And.intro
      (fun hx =>
        have x0 : Lt x zero := FiniteRatio.lt_of_le_of_lt (FiniteRatio.le_of_not_le hx)
          (FiniteRatio.inv_lt_zero_iff.mpr n.left.right)
        keeps_inv_lower h (N := N) (Or.inr (And.intro n.left.right x0))
          (fun m hm => Or.inr (And.intro (hN m hm).right x0)) hx)
      (fun hx => (FiniteRatio.lt_or_le x zero).elim
        (fun x0 => keeps_inv_upper h (N := N)
          (Or.inr (And.intro n.left.left x0))
          (fun m hm => Or.inr (And.intro (hN m hm).left x0)) hx)
        (fun x0 => Exists.intro N (fun m hm g =>
          FiniteRatio.lt_iff_not_le.mp (FiniteRatio.inv_lt_zero_iff.mpr (hN m hm).left)
            (FiniteRatio.le_trans x0 g))))))

/-- The inverse of a sequence avoids zero exactly when the sequence does. -/
theorem avoids_inv_iff {I : Nat → RatioInterval} : Iff (AvoidsZero (inv I)) (AvoidsZero I) :=
  Iff.intro (fun s k => (RatioInterval.avoids_inv_iff (I k)).mp (s k))
    (fun s k => (RatioInterval.avoids_inv_iff (I k)).mpr (s k))

/-- A sequence that avoids zero keeps its bounds exactly when its inverse does. -/
theorem keeps_inv_iff {I : Nat → RatioInterval} (s : AvoidsZero I) :
    Iff (Keeps (inv I)) (Keeps I) :=
  Iff.intro
    (fun h => keeps_congr (I := inv (inv I)) (fun k => RatioInterval.inv_inv (I k))
      (keeps_inv (avoids_inv_iff.mpr s) h))
    (keeps_inv s)

/-! ### Modulus -/

/-- A modulus of the inverse, when both endpoints have absolute value at least `δ` from index `N`
on. The endpoints may have different signs. -/
theorem modulus_inv {I : Nat → RatioInterval} {μ : FiniteRatio → Nat} (hI : Modulus μ I)
    {δ : FiniteRatio} {N : Nat} (hδ : Lt zero δ)
    (hN : ∀ k, Nat.le N k →
      And (Le δ (I k).lower.abs) (Le δ (I k).upper.abs)) :
    Modulus (fun ε => Nat.max N (μ ((δ.mul δ).mul ε))) (inv I) := fun ε hε k hk =>
  have dd : Lt zero (δ.mul δ) := FiniteRatio.mul_pos hδ hδ
  have far := hN k (Nat.le_trans (Nat.le_max_left N _) hk)
  FiniteRatio.le_of_mul_le_mul_left dd (FiniteRatio.le_trans
    (abs_width_inv_le (I := I k) hδ far.left far.right)
    (hI ((δ.mul δ).mul ε) (FiniteRatio.mul_pos dd hε) k
      (Nat.le_trans (Nat.le_max_right N _) hk)))

end Omega.RatioInterval.Sequence
