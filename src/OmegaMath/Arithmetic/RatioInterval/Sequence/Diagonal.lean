/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Arithmetic.RatioInterval.Sequence.Bisection

/-!
Omega original.

No list of interval sequences at the dyadic rate is complete: for every family `F` of sequences
there is an ordered nested sequence of width at most `2^-k` at level `k` that fails to overlap each
`F n` that is narrow at one level. The sequence starts with `[0, 1]` and passes at step `n` to the
lowest or the highest quarter, whichever stays clear of `F n`.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioInterval

open FiniteRatio (Le Lt Equivalent zero one dyadic)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans lt_iff_not_le)

/-! ### One step -/

/-- The lowest quarter of `J` when `K` starts at or above the midpoint of `J`, and the highest
quarter of `J` otherwise. -/
def quarterAway (J K : RatioInterval) : RatioInterval :=
  Int.rec (motive := fun _ => RatioInterval) (fun _ => J.lowerHalf.lowerHalf)
    (fun _ => J.upperHalf.upperHalf) (K.lower.sub J.midpoint).num

private theorem quarterAway_elim {J K : RatioInterval} (P : RatioInterval → Prop)
    (h : Le J.midpoint K.lower → P J.lowerHalf.lowerHalf)
    (g : Lt K.lower J.midpoint → P J.upperHalf.upperHalf) : P (quarterAway J K) :=
  have order := FiniteRatio.zero_le_iff_num_nonneg (x := K.lower.sub J.midpoint)
  have sub := FiniteRatio.sub_nonneg_iff (a := J.midpoint) (b := K.lower)
  Int.rec (motive := fun t => (Int.NonNeg t → Le J.midpoint K.lower) →
      (Le J.midpoint K.lower → Int.NonNeg t) →
      P (Int.rec (motive := fun _ => RatioInterval) (fun _ => J.lowerHalf.lowerHalf)
        (fun _ => J.upperHalf.upperHalf) t))
    (fun n l _ => h (l (Int.NonNeg.mk n)))
    (fun n _ r => g (lt_iff_not_le.mpr (fun l => Int.not_nonneg_negSucc n (r l))))
    (K.lower.sub J.midpoint).num (fun n => sub.mp (order.mpr n)) (fun l => order.mp (sub.mpr l))

/-- The chosen quarter has a quarter of the width. -/
theorem width_quarterAway (J K : RatioInterval) :
    Equivalent (quarterAway J K).width J.width.half.half :=
  quarterAway_elim (fun Q => Equivalent Q.width J.width.half.half)
    (fun _ => equivalent_trans (width_lowerHalf J.lowerHalf)
      (FiniteRatio.half_congr (width_lowerHalf J)))
    (fun _ => equivalent_trans (width_upperHalf J.upperHalf)
      (FiniteRatio.half_congr (width_upperHalf J)))

/-- The chosen quarter of an ordered interval is ordered and lies inside it. -/
theorem quarterAway_inside {J : RatioInterval} (o : Ordered J) (K : RatioInterval) :
    And (Ordered (quarterAway J K)) (Inside (quarterAway J K) J) :=
  have m := midpoint_between o
  have l := midpoint_between (I := J.lowerHalf) m.left
  have u := midpoint_between (I := J.upperHalf) m.right
  quarterAway_elim (fun Q => And (Ordered Q) (Inside Q J))
    (fun _ => And.intro l.left (And.intro (FiniteRatio.le_refl _)
      (FiniteRatio.le_trans l.right m.right)))
    (fun _ => And.intro u.right (And.intro (FiniteRatio.le_trans m.left u.left)
      (FiniteRatio.le_refl _)))

/-- **The step stays clear.** If `J` has positive width and `K` is at most a quarter as wide, then
the chosen quarter of `J` does not overlap `K`. The endpoints of `K` need not be in order. -/
theorem not_overlap_quarterAway {J K : RatioInterval} (pos : Lt zero J.width)
    (narrow : Le K.width J.width.half.half) : Not (Overlap (quarterAway J K) K) :=
  let q := J.width.half.half
  have hq : Lt zero q := FiniteRatio.half_pos (FiniteRatio.half_pos pos)
  quarterAway_elim (fun Q => Not (Overlap Q K))
    (fun above v =>
      -- the lowest quarter ends strictly below the midpoint
      have gap : Lt zero (J.midpoint.sub J.lowerHalf.midpoint) :=
        FiniteRatio.lt_congr (equivalent_refl zero) (equivalent_symm
          (equivalent_trans (width_upperHalf J.lowerHalf)
            (FiniteRatio.half_congr (width_lowerHalf J)))) hq
      lt_iff_not_le.mp (FiniteRatio.sub_pos_iff.mp gap) (FiniteRatio.le_trans above v.right))
    (fun below v =>
      -- the highest quarter starts a quarter of the width above the midpoint
      have gap : Equivalent (J.upperHalf.midpoint.sub J.midpoint) q :=
        equivalent_trans (width_lowerHalf J.upperHalf) (FiniteRatio.half_congr (width_upperHalf J))
      have start : Le (J.midpoint.add q) J.upperHalf.midpoint := FiniteRatio.le_congr
        (equivalent_trans (FiniteRatio.add_congr gap (equivalent_refl _))
          (rationalRingLaws.add_comm q J.midpoint)) (equivalent_refl _)
        (FiniteRatio.le_of_equivalent (FiniteRatio.sub_add_cancel J.upperHalf.midpoint J.midpoint))
      have far : Lt K.upper (J.midpoint.add q) := FiniteRatio.lt_of_le_of_lt
        (FiniteRatio.sub_le_iff_le_add.mp narrow)
        (FiniteRatio.add_lt_add_of_lt_of_le below (FiniteRatio.le_refl q))
      lt_iff_not_le.mp (FiniteRatio.lt_of_lt_of_le far start) v.left)

namespace Sequence

/-! ### The diagonal sequence -/

/-- The level `2 (n + 1)` at which the sequence `F n` is compared. -/
def clearLevel (n : Nat) : Nat := Nat.one.succ.mul n.succ

/-- The diagonal sequence of a family: it starts with `[0, 1]`, and step `n` passes to the quarter
that stays clear of `F n` at level `2 (n + 1)`. -/
def diagonal (F : Nat → Nat → RatioInterval) (k : Nat) : RatioInterval :=
  Nat.rec (motive := fun _ => RatioInterval) ⟨zero, one⟩
    (fun n J => quarterAway J (F n (clearLevel n))) k

variable (F : Nat → Nat → RatioInterval)

private theorem half_dyadic (k : Nat) : Equivalent (dyadic k).half (dyadic k.succ) :=
  FiniteRatio.dyadic_mul k Nat.one

private theorem quarter_dyadic {x : FiniteRatio} {k : Nat} (h : Equivalent x (dyadic k)) :
    Equivalent x.half.half (dyadic k.succ.succ) :=
  equivalent_trans (FiniteRatio.half_congr (equivalent_trans (FiniteRatio.half_congr h)
    (half_dyadic k))) (half_dyadic k.succ)

/-- The diagonal sequence has width exactly `4^-k` at level `k`. -/
theorem width_diagonal (k : Nat) :
    Equivalent (diagonal F k).width (dyadic (Nat.one.succ.mul k)) :=
  Nat.rec (motive := fun k => Equivalent (diagonal F k).width (dyadic (Nat.one.succ.mul k)))
    (FiniteRatio.sub_zero one)
    (fun n ih => equivalent_trans (width_quarterAway (diagonal F n) (F n (clearLevel n)))
      (quarter_dyadic ih)) k

/-- The diagonal sequence of every family is ordered, nested and at most `2^-k` wide at level
`k`. -/
theorem isDyadic_diagonal : IsDyadic (diagonal F) :=
  have o : Ordered (diagonal F) := fun k =>
    Nat.rec (motive := fun k => RatioInterval.Ordered (diagonal F k)) FiniteRatio.zero_le_one
      (fun n ih => (quarterAway_inside ih (F n (clearLevel n))).left) k
  IsDyadic.mk o
    (nested_of_step (fun n => (quarterAway_inside (o n) (F n (clearLevel n))).right))
    (fun k => FiniteRatio.le_trans (FiniteRatio.le_of_equivalent (equivalent_trans
        (FiniteRatio.abs_of_nonneg (FiniteRatio.sub_nonneg_iff.mpr (o k))) (width_diagonal F k)))
      (FiniteRatio.dyadic_le_iff.mpr (Eq.subst (motive := Nat.le k) (Nat.two_mul k).symm
        (Nat.le_add_left k k))))

variable {F}

/-- **The diagonal sequence avoids the family.** If `F n` has width at most `2^-m` at the single
level `m = 2 (n + 1)`, then the diagonal sequence does not overlap `F n` at this level. Nothing else
is assumed of the family. -/
theorem not_overlap_diagonal {n : Nat}
    (narrow : Le (F n (clearLevel n)).width.abs (dyadic (clearLevel n))) :
    Not (RatioInterval.Overlap (diagonal F (clearLevel n)) (F n (clearLevel n))) := fun v =>
  have w := width_diagonal F n
  have le : Nat.le n.succ (clearLevel n) := Eq.subst (motive := Nat.le n.succ)
    (Nat.two_mul n.succ).symm (Nat.le_add_left n.succ n.succ)
  have i := (isDyadic_diagonal F).nested n.succ (clearLevel n) le
  not_overlap_quarterAway
    (FiniteRatio.lt_congr (equivalent_refl zero) (equivalent_symm w) (FiniteRatio.dyadic_pos _))
    (FiniteRatio.le_trans (FiniteRatio.le_abs_self _) (FiniteRatio.le_congr (equivalent_refl _)
      (equivalent_symm (quarter_dyadic w)) narrow))
    (And.intro (FiniteRatio.le_trans i.left v.left) (FiniteRatio.le_trans v.right i.right))

/-- **No list of interval sequences is complete.** For every family of sequences there is an ordered
nested sequence of width at most `2^-k` at level `k` that overlaps no member of this width. -/
theorem exists_overlaps_none (F : Nat → Nat → RatioInterval) :
    Exists (fun J : Nat → RatioInterval =>
      And (IsDyadic J) (∀ n, DyadicRate (F n) → Not (Overlap J (F n)))) :=
  Exists.intro (diagonal F) (And.intro (isDyadic_diagonal F)
    (fun _ narrow v => not_overlap_diagonal (narrow _) (v _)))

end Sequence

end Omega.RatioInterval
