/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Arithmetic.RatioInterval.Hull

/-!
Omega original.

Equality, overlap and inclusion of exact-ratio intervals, and how they behave under sums and
negatives.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioInterval

open FiniteRatio (Le Lt Equivalent zero one min max abs)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)

/-! ### Relations between intervals -/

/-- Equality of intervals is reflexive. -/
theorem same_refl (I : RatioInterval) : Same I I :=
  And.intro (equivalent_refl _) (equivalent_refl _)

/-- Equality of intervals is symmetric. -/
theorem same_symm {I J : RatioInterval} (h : Same I J) : Same J I :=
  And.intro (equivalent_symm h.left) (equivalent_symm h.right)

/-- Equality of intervals is transitive. -/
theorem same_trans {I J K : RatioInterval} (h : Same I J) (g : Same J K) : Same I K :=
  And.intro (equivalent_trans h.left g.left) (equivalent_trans h.right g.right)

/-- Overlap depends only on the values of the endpoints. -/
theorem overlap_congr {I I' J J' : RatioInterval} (h : Same I I') (g : Same J J')
    (o : Overlap I J) : Overlap I' J' :=
  And.intro (FiniteRatio.le_congr h.left g.right o.left)
    (FiniteRatio.le_congr g.left h.right o.right)

/-- Being ordered depends only on the values of the endpoints. -/
theorem ordered_congr {I I' : RatioInterval} (h : Same I I') (o : Ordered I) : Ordered I' :=
  FiniteRatio.le_congr h.left h.right o

/-- Every interval lies inside itself. -/
theorem inside_refl (I : RatioInterval) : Inside I I :=
  And.intro (FiniteRatio.le_refl _) (FiniteRatio.le_refl _)

/-- Inclusion of intervals is transitive. -/
theorem inside_trans {I J K : RatioInterval} (h : Inside I J) (g : Inside J K) : Inside I K :=
  And.intro (FiniteRatio.le_trans g.left h.left) (FiniteRatio.le_trans h.right g.right)

/-- Inclusion depends only on the values of the endpoints. -/
theorem inside_congr {I I' J J' : RatioInterval} (h : Same I I') (g : Same J J')
    (i : Inside I J) : Inside I' J' :=
  And.intro (FiniteRatio.le_congr g.left h.left i.left)
    (FiniteRatio.le_congr h.right g.right i.right)

/-- Two intervals that lie inside each other are equal. -/
theorem same_of_inside {I J : RatioInterval} (h : Inside I J) (g : Inside J I) : Same I J :=
  And.intro (FiniteRatio.le_antisymm g.left h.left) (FiniteRatio.le_antisymm h.right g.right)

/-- Overlap is symmetric. -/
theorem overlap_symm {I J : RatioInterval} (h : Overlap I J) : Overlap J I :=
  And.intro h.right h.left

/-- An interval overlaps itself exactly when its endpoints are in order. -/
theorem overlap_self_iff (I : RatioInterval) : Iff (Overlap I I) (Ordered I) :=
  Iff.intro (fun h => h.left) (fun h => And.intro h h)

/-! ### Sums and negatives -/

/-- Two reflected intervals overlap exactly when the intervals overlap. -/
theorem overlap_neg_iff {I J : RatioInterval} : Iff (Overlap (neg I) (neg J)) (Overlap I J) :=
  Iff.intro
    (fun h => And.intro (FiniteRatio.le_of_neg_le_neg h.right)
      (FiniteRatio.le_of_neg_le_neg h.left))
    (fun h => And.intro (FiniteRatio.neg_le_neg h.right) (FiniteRatio.neg_le_neg h.left))

/-- Sums of overlapping intervals overlap. -/
theorem overlap_add {I I' J J' : RatioInterval} (h : Overlap I I') (g : Overlap J J') :
    Overlap (add I J) (add I' J') :=
  And.intro (FiniteRatio.add_le_add h.left g.left) (FiniteRatio.add_le_add h.right g.right)

/-- Addition of intervals is commutative. -/
theorem add_comm (I J : RatioInterval) : Same (add I J) (add J I) :=
  And.intro (rationalRingLaws.add_comm _ _) (rationalRingLaws.add_comm _ _)

/-- Addition of intervals is associative. -/
theorem add_assoc (I J K : RatioInterval) : Same (add (add I J) K) (add I (add J K)) :=
  And.intro (rationalRingLaws.add_assoc _ _ _) (rationalRingLaws.add_assoc _ _ _)

/-- Adding the interval `[0, 0]` changes nothing. -/
theorem zero_add (I : RatioInterval) : Same (add (point zero) I) I :=
  And.intro (rationalRingLaws.zero_add _) (rationalRingLaws.zero_add _)

/-- Reflecting an interval twice gives it back. -/
theorem neg_neg (I : RatioInterval) : Same (neg (neg I)) I :=
  And.intro (FiniteRatio.neg_neg _) (FiniteRatio.neg_neg _)

/-- The sum of an interval and its negative overlaps `[0, 0]` exactly when the endpoints are in
order. -/
theorem overlap_add_neg_iff (I : RatioInterval) :
    Iff (Overlap (add I (neg I)) (point zero)) (Ordered I) :=
  Iff.intro (fun h => FiniteRatio.sub_nonneg_iff.mp h.right)
    (fun h => And.intro
      (FiniteRatio.sub_le_iff_le_add.mpr (FiniteRatio.le_congr (equivalent_refl _)
        (equivalent_symm (rationalRingLaws.add_zero I.upper)) h))
      (FiniteRatio.sub_nonneg_iff.mpr h))

/-- A reflected interval is ordered exactly when the interval is ordered. -/
theorem ordered_neg_iff (I : RatioInterval) : Iff (Ordered (neg I)) (Ordered I) :=
  Iff.intro FiniteRatio.le_of_neg_le_neg FiniteRatio.neg_le_neg

/-- The sum of two ordered intervals is ordered. -/
theorem ordered_add {I J : RatioInterval} (h : Ordered I) (g : Ordered J) : Ordered (add I J) :=
  FiniteRatio.add_le_add h g

/-- Reflection preserves and reflects inclusion. -/
theorem inside_neg_iff {I J : RatioInterval} : Iff (Inside (neg I) (neg J)) (Inside I J) :=
  Iff.intro
    (fun h => And.intro (FiniteRatio.le_of_neg_le_neg h.right)
      (FiniteRatio.le_of_neg_le_neg h.left))
    (fun h => And.intro (FiniteRatio.neg_le_neg h.right) (FiniteRatio.neg_le_neg h.left))

/-- Addition preserves inclusion. -/
theorem inside_add {I I' J J' : RatioInterval} (h : Inside I I') (g : Inside J J') :
    Inside (add I J) (add I' J') :=
  And.intro (FiniteRatio.add_le_add h.left g.left) (FiniteRatio.add_le_add h.right g.right)

/-- The value of a sum depends only on the values of the two intervals. -/
theorem add_congr {I I' J J' : RatioInterval} (h : Same I I') (g : Same J J') :
    Same (add I J) (add I' J') :=
  And.intro (FiniteRatio.add_congr h.left g.left) (FiniteRatio.add_congr h.right g.right)

/-- The value of the reflected interval depends only on the value of the interval. -/
theorem neg_congr {I I' : RatioInterval} (h : Same I I') : Same (neg I) (neg I') :=
  And.intro (FiniteRatio.neg_congr h.right) (FiniteRatio.neg_congr h.left)

/-! ### Widths -/

/-- The width of a sum is the sum of the widths. -/
theorem width_add (I J : RatioInterval) :
    Equivalent (width (add I J)) ((width I).add (width J)) :=
  let R := rationalRingLaws
  R.trans (R.add_congr (R.refl (I.upper.add J.upper)) (R.neg_add I.lower J.lower))
    (R.add_add_add_comm I.upper J.upper I.lower.neg J.lower.neg)

/-- Reflection preserves the width. -/
theorem width_neg (I : RatioInterval) : Equivalent (width (neg I)) (width I) :=
  let R := rationalRingLaws
  R.trans (R.add_congr (R.refl I.lower.neg) (R.neg_neg I.upper)) (R.add_comm I.lower.neg I.upper)

/-- The absolute width of a sum is at most the sum of the absolute widths. -/
theorem abs_width_add_le (I J : RatioInterval) :
    Le (width (add I J)).abs ((width I).abs.add (width J).abs) :=
  FiniteRatio.le_congr (equivalent_symm (FiniteRatio.abs_congr (width_add I J)))
    (equivalent_refl _) (FiniteRatio.abs_add_le (width I) (width J))

end Omega.RatioInterval
