/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.RatioInterval.Sequence.Convergent
public import OmegaMath.Data.FiniteRatio.Monotone

/-!
Omega original.

The nearest point of a closed interval `D`, for rational numbers and for numbers given by interval
sequences. Replacing every interval of a sequence by the interval between the nearest points of its
endpoints gives a sequence inside `D` with the same rate. If all intervals of the sequence overlap
`D`, so that the number lies in `D`, the new sequence overlaps the old one.
-/

noncomputable section

@[expose] public section

namespace Omega.Integral

open FiniteRatio (Le Lt Equivalent zero)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Same Inside Ordered point)
open RatioInterval.Sequence (Convergent IsDyadic Nested const)

/-! ### The nearest point of an interval -/

/-- The point of `I` nearest to `x`. -/
def clamp (I : RatioInterval) (x : FiniteRatio) : FiniteRatio :=
  FiniteRatio.max I.lower (FiniteRatio.min x I.upper)

/-- The nearest point lies in the interval. -/
theorem clamp_inside {I : RatioInterval} (o : Ordered I) (x : FiniteRatio) :
    Inside (point (clamp I x)) I :=
  And.intro (FiniteRatio.le_max_left _ _) (FiniteRatio.max_le o (FiniteRatio.min_le_right _ _))

/-- The nearest point moves in the same direction as `x`. -/
theorem clamp_mono (I : RatioInterval) {x y : FiniteRatio} (h : Le x y) :
    Le (clamp I x) (clamp I y) :=
  FiniteRatio.max_le_max (FiniteRatio.le_refl _)
    (FiniteRatio.min_le_min h (FiniteRatio.le_refl _))

/-- The nearest point depends only on the values of the ratios. -/
theorem clamp_congr {I J : RatioInterval} (e : Same I J) {x y : FiniteRatio}
    (g : Equivalent x y) : Equivalent (clamp I x) (clamp J y) :=
  FiniteRatio.max_congr e.left (FiniteRatio.min_congr g e.right)

/-- To the left of `I` the nearest point is the lower endpoint. -/
theorem clamp_of_le {I : RatioInterval} {x : FiniteRatio} (h : Le x I.lower) :
    Equivalent (clamp I x) I.lower :=
  FiniteRatio.le_antisymm (FiniteRatio.max_le (FiniteRatio.le_refl _)
    (FiniteRatio.le_trans (FiniteRatio.min_le_left _ _) h)) (FiniteRatio.le_max_left _ _)

/-- To the right of `I` the nearest point is the upper endpoint. -/
theorem clamp_of_ge {I : RatioInterval} (o : Ordered I) {x : FiniteRatio} (h : Le I.upper x) :
    Equivalent (clamp I x) I.upper :=
  FiniteRatio.le_antisymm (clamp_inside o x).right (FiniteRatio.le_trans
    (FiniteRatio.le_min h (FiniteRatio.le_refl _)) (FiniteRatio.le_max_right _ _))

/-- A point of `I` is its own nearest point. -/
theorem clamp_of_inside {I : RatioInterval} {x : FiniteRatio} (h : Inside (point x) I) :
    Equivalent (clamp I x) x :=
  FiniteRatio.le_antisymm (FiniteRatio.max_le h.left (FiniteRatio.min_le_left _ _))
    (FiniteRatio.le_trans (FiniteRatio.le_min (FiniteRatio.le_refl _) h.right)
      (FiniteRatio.le_max_right _ _))

/-- The nearest points of two rational numbers are at most as far apart as the numbers. -/
theorem clamp_sub_le (I : RatioInterval) {x y : FiniteRatio} (h : Le x y) :
    Le ((clamp I y).sub (clamp I x)) (y.sub x) :=
  have step : Le zero (y.sub x) := FiniteRatio.sub_nonneg_iff.mpr h
  have more (t : FiniteRatio) : Le t (t.add (y.sub x)) :=
    FiniteRatio.le_congr (rationalRingLaws.add_zero t) (equivalent_refl _)
      (FiniteRatio.add_le_add_left step t)
  FiniteRatio.sub_le_iff_le_add.mpr (FiniteRatio.max_le
    (FiniteRatio.le_trans (FiniteRatio.le_max_left _ _) (more (clamp I x)))
    ((FiniteRatio.le_total x I.upper).elim
      (fun l => FiniteRatio.le_trans (FiniteRatio.min_le_left _ _) (FiniteRatio.le_trans
        (FiniteRatio.ge_of_equivalent (equivalent_trans (rationalRingLaws.add_comm _ _)
          (FiniteRatio.sub_add_cancel y x)))
        (FiniteRatio.add_le_add_right (FiniteRatio.le_trans
          (FiniteRatio.le_min (FiniteRatio.le_refl x) l) (FiniteRatio.le_max_right _ _)) _)))
      (fun l => FiniteRatio.le_trans (FiniteRatio.min_le_right _ _) (FiniteRatio.le_trans
        (FiniteRatio.le_trans (FiniteRatio.le_min l (FiniteRatio.le_refl _))
          (FiniteRatio.le_max_right _ _)) (more (clamp I x))))))

/-! ### The nearest point of a number given by intervals -/

/-- Every interval of the sequence `x` is replaced by the interval between the points of `D` nearest
to its endpoints. -/
def clamped (D : RatioInterval) (x : Nat → RatioInterval) : Nat → RatioInterval :=
  fun n => ⟨clamp D (x n).lower, clamp D (x n).upper⟩

/-- At the constant sequence `[a, a]` this is the constant sequence at the nearest point of `a`. -/
theorem clamped_const (D : RatioInterval) (a : FiniteRatio) :
    Eq (clamped D (const a)) (const (clamp D a)) := rfl

variable {D : RatioInterval}

/-- The intervals of `clamped D x` lie inside `D`. -/
theorem clamped_inside (oD : Ordered D) (x : Nat → RatioInterval) (n : Nat) :
    Inside (clamped D x n) D :=
  And.intro (clamp_inside oD _).left (clamp_inside oD _).right

/-- An ordered nested sequence with widths at most `2 ^ -k` keeps these properties. -/
theorem isDyadic_clamped {x : Nat → RatioInterval} (c : IsDyadic x) : IsDyadic (clamped D x) :=
  IsDyadic.mk (fun n => clamp_mono D (c.ordered n))
    (fun k m l => And.intro (clamp_mono D (c.nested k m l).left)
      (clamp_mono D (c.nested k m l).right))
    (fun n => FiniteRatio.le_trans (FiniteRatio.le_of_equivalent
        (RatioInterval.Sequence.abs_width_of_ordered (I := clamped D x n)
          (clamp_mono D (c.ordered n))))
      (FiniteRatio.le_trans (clamp_sub_le D (c.ordered n))
        (FiniteRatio.le_trans (FiniteRatio.le_abs_self _) (c.rate n))))

/-- Overlapping sequences stay overlapping. -/
theorem overlap_clamped {x y : Nat → RatioInterval} (h : RatioInterval.Sequence.Overlap x y) :
    RatioInterval.Sequence.Overlap (clamped D x) (clamped D y) :=
  fun n => And.intro (clamp_mono D (h n).left) (clamp_mono D (h n).right)

/-- A sequence of ordered intervals inside `D` is not changed. -/
theorem clamped_same {x : Nat → RatioInterval} (o : RatioInterval.Sequence.Ordered x)
    (h : ∀ n, Inside (x n) D) : RatioInterval.Sequence.Same (clamped D x) x :=
  fun n => And.intro
    (clamp_of_inside (And.intro (h n).left (FiniteRatio.le_trans (o n) (h n).right)))
    (clamp_of_inside (And.intro (FiniteRatio.le_trans (h n).left (o n)) (h n).right))

/-- If every interval of an ordered sequence overlaps `D`, the sequence overlaps its replacement
inside `D`. Both then give the same number, which lies in `D`. -/
theorem overlap_clamped_self {x : Nat → RatioInterval}
    (o : RatioInterval.Sequence.Ordered x) (h : ∀ n, RatioInterval.Overlap (x n) D) :
    RatioInterval.Sequence.Overlap (clamped D x) x :=
  fun n => And.intro
    (FiniteRatio.max_le (h n).right (FiniteRatio.le_trans (FiniteRatio.min_le_left _ _) (o n)))
    (FiniteRatio.le_trans (FiniteRatio.le_min (o n) (h n).left) (FiniteRatio.le_max_right _ _))

end Omega.Integral
