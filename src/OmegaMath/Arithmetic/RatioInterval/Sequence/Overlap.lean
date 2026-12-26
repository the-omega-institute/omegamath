/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Arithmetic.RatioInterval.Sequence.Dyadic

/-!
Omega original.

Levelwise overlap as a relation between interval sequences. It is symmetric, and reflexive exactly
on ordered sequences. It passes through a middle sequence whose widths become arbitrarily small,
and need not pass through one whose widths do not.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioInterval.Sequence

open FiniteRatio (Le Lt zero one dyadic)
open FiniteRatio (equivalent_refl lt_iff_not_le)

/-- A sequence overlaps itself exactly when its endpoints are in order. -/
theorem overlap_self_iff {I : Nat → RatioInterval} : Iff (Overlap I I) (Ordered I) :=
  Iff.intro (fun h k => (RatioInterval.overlap_self_iff (I k)).mp (h k))
    (fun h k => (RatioInterval.overlap_self_iff (I k)).mpr (h k))

/-- Overlap is symmetric. -/
theorem overlap_symm {I J : Nat → RatioInterval} (h : Overlap I J) : Overlap J I :=
  fun k => RatioInterval.overlap_symm (h k)

/-- Overlap depends only on the values of the endpoints. -/
theorem overlap_congr {I I' J J' : Nat → RatioInterval} (e : Same I I') (g : Same J J')
    (h : Overlap I J) : Overlap I' J' := fun k => RatioInterval.overlap_congr (e k) (g k) (h k)

private theorem gap_le_width {x y : FiniteRatio} {J : RatioInterval} (h : Le x J.upper)
    (g : Le J.lower y) : Le (x.sub y) J.width :=
  FiniteRatio.add_le_add h (FiniteRatio.neg_le_neg g)

/-- Let nested `I` and `K` both overlap `J`. Then at level `k` they miss each other by at most the
width of `J` at any level `m ≥ k`. -/
theorem gap_le_middle_width {I J K : Nat → RatioInterval} (hI : Nested I) (hK : Nested K)
    (h : Overlap I J) (g : Overlap J K) {k m : Nat} (l : Nat.le k m) :
    And (Le ((I k).lower.sub (K k).upper) (J m).width)
      (Le ((K k).lower.sub (I k).upper) (J m).width) :=
  And.intro
    (gap_le_width (FiniteRatio.le_trans (hI k m l).left (h m).left)
      (FiniteRatio.le_trans (g m).left (hK k m l).right))
    (gap_le_width (FiniteRatio.le_trans (hK k m l).left (g m).right)
      (FiniteRatio.le_trans (h m).right (hI k m l).right))

/-- Overlap passes through a middle sequence that has, beyond every level, an interval narrower than
any given positive ratio. Only the outer sequences have to be nested, and the conclusion holds at
every level without a shift. -/
theorem overlap_trans_of_narrow {I J K : Nat → RatioInterval} (hI : Nested I) (hK : Nested K)
    (narrow : ∀ ε, Lt zero ε → ∀ k,
      Exists (fun m => And (Nat.le k m) (Lt (J m).width ε)))
    (h : Overlap I J) (g : Overlap J K) : Overlap I K :=
  have close : ∀ {x y : FiniteRatio} (k : Nat),
      (∀ m, Nat.le k m → Le (x.sub y) (J m).width) → Le x y := fun {x y} k w =>
    (FiniteRatio.lt_or_le y x).elim
      (fun l => (narrow (x.sub y) (FiniteRatio.sub_pos_iff.mpr l) k).elim (fun m hm =>
        False.elim (lt_iff_not_le.mp hm.right (w m hm.left))))
      (fun l => l)
  fun k => And.intro (close k (fun _ l => (gap_le_middle_width hI hK h g l).left))
    (close k (fun _ l => (gap_le_middle_width hI hK h g l).right))

/-- Overlap is transitive through a middle sequence at the dyadic rate. A gap `ε > 0` between the
outer sequences at level `k` is excluded by the middle sequence at the level
`max k (d + 1)`, where `d + 1` is the denominator of `ε`. -/
theorem overlap_trans {I J K : Nat → RatioInterval} (hI : Nested I) (hJ : DyadicRate J)
    (hK : Nested K) (h : Overlap I J) (g : Overlap J K) : Overlap I K :=
  overlap_trans_of_narrow hI hK (fun ε hε k =>
    let m := Nat.max k ε.denPred.succ
    have small : Lt (dyadic m) ε :=
      FiniteRatio.lt_of_lt_of_le (lt_iff_not_le.mpr (fun l =>
        Nat.not_le_of_lt (Nat.le_max_right k ε.denPred.succ) (FiniteRatio.dyadic_le_iff.mp l)))
        (FiniteRatio.dyadic_le_of_pos hε)
    Exists.intro m (And.intro (Nat.le_max_left _ _)
      (FiniteRatio.lt_of_le_of_lt (FiniteRatio.le_trans (FiniteRatio.le_abs_self _) (hJ m))
        small))) h g

/-- Without small widths in the middle, overlap is not transitive: `[0, 0]`, `[0, 1]`, `[1, 1]` at
every level are ordered and nested, the middle one overlaps the other two, and these do not overlap
each other at any level. -/
theorem overlap_not_transitive :
    let I : Nat → RatioInterval := const zero
    let J : Nat → RatioInterval := fun _ => ⟨zero, one⟩
    let K : Nat → RatioInterval := const one
    And (And (IsDyadic I) (And (And (Ordered J) (Nested J)) (IsDyadic K)))
      (And (And (Overlap I J) (Overlap J K)) (∀ k, Not (RatioInterval.Overlap (I k) (K k)))) :=
  have u := FiniteRatio.zero_le_one
  have r := fun x : FiniteRatio => FiniteRatio.le_refl x
  And.intro
    (And.intro (isDyadic_const zero) (And.intro
      (And.intro (fun _ => u) (fun _ _ _ => And.intro (r zero) (r one))) (isDyadic_const one)))
    (And.intro (And.intro (fun _ => And.intro u (r zero)) (fun _ => And.intro u (r one)))
      (fun _ h => lt_iff_not_le.mp FiniteRatio.zero_lt_one h.right))

end Omega.RatioInterval.Sequence
