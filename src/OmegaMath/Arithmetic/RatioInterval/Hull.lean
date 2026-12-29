/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Arithmetic.RatioInterval.Basic

/-!
Omega original.

Points of an interval of exact ratios, and the common point of two overlapping intervals.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioInterval

open FiniteRatio (Le Lt Equivalent zero one min max abs)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)

/-- A point lies in an interval exactly when it lies between the endpoints in one order or the
other. -/
theorem mem_iff {x : FiniteRatio} {I : RatioInterval} :
    Iff (Mem x I)
      (Or (And (Le I.lower x) (Le x I.upper)) (And (Le I.upper x) (Le x I.lower))) :=
  Iff.intro
    (fun h => (FiniteRatio.le_total I.lower I.upper).elim
      (fun g => Or.inl (And.intro
        (FiniteRatio.le_trans (FiniteRatio.le_min (FiniteRatio.le_refl _) g) h.left)
        (FiniteRatio.le_trans h.right (FiniteRatio.max_le g (FiniteRatio.le_refl _)))))
      (fun g => Or.inr (And.intro
        (FiniteRatio.le_trans (FiniteRatio.le_min g (FiniteRatio.le_refl _)) h.left)
        (FiniteRatio.le_trans h.right (FiniteRatio.max_le (FiniteRatio.le_refl _) g)))))
    (fun h => h.elim
      (fun g => And.intro (FiniteRatio.le_trans (FiniteRatio.min_le_left _ _) g.left)
        (FiniteRatio.le_trans g.right (FiniteRatio.le_max_right _ _)))
      (fun g => And.intro (FiniteRatio.le_trans (FiniteRatio.min_le_right _ _) g.left)
        (FiniteRatio.le_trans g.right (FiniteRatio.le_max_left _ _))))

/-- A point lies in an ordered interval exactly when it is at least the lower endpoint and at
most the upper endpoint. -/
theorem mem_iff_of_ordered {x : FiniteRatio} {I : RatioInterval} (h : Ordered I) :
    Iff (Mem x I) (And (Le I.lower x) (Le x I.upper)) :=
  Iff.intro
    (fun m => (mem_iff.mp m).elim (fun g => g)
      (fun g => And.intro (FiniteRatio.le_trans h g.left) (FiniteRatio.le_trans g.right h)))
    (fun g => mem_iff.mpr (Or.inl g))

/-- The lower endpoint is a point of the interval. -/
theorem mem_lower (I : RatioInterval) : Mem I.lower I :=
  And.intro (FiniteRatio.min_le_left _ _) (FiniteRatio.le_max_left _ _)

/-- The upper endpoint is a point of the interval. -/
theorem mem_upper (I : RatioInterval) : Mem I.upper I :=
  And.intro (FiniteRatio.min_le_right _ _) (FiniteRatio.le_max_right _ _)

/-- Membership depends only on the value of the ratio. -/
theorem mem_congr {x y : FiniteRatio} {I : RatioInterval} (e : Equivalent x y) (h : Mem x I) :
    Mem y I :=
  And.intro (FiniteRatio.le_congr (equivalent_refl _) e h.left)
    (FiniteRatio.le_congr e (equivalent_refl _) h.right)

/-- The interval `[c, c]` contains exactly the ratios equal to `c`. -/
theorem mem_point_iff {x c : FiniteRatio} : Iff (Mem x (point c)) (Equivalent x c) :=
  Iff.intro
    (fun h => (mem_iff.mp h).elim (fun g => FiniteRatio.le_antisymm g.right g.left)
      (fun g => FiniteRatio.le_antisymm g.right g.left))
    (fun e => mem_congr (equivalent_symm e) (mem_lower (point c)))

/-- The negative of a point lies in the reflected interval exactly when the point lies in the
interval. -/
theorem mem_neg_iff {x : FiniteRatio} {I : RatioInterval} : Iff (Mem x.neg (neg I)) (Mem x I) :=
  Iff.intro
    (fun h => mem_iff.mpr ((mem_iff.mp h).elim
      (fun g => Or.inl (And.intro (FiniteRatio.le_of_neg_le_neg g.right)
        (FiniteRatio.le_of_neg_le_neg g.left)))
      (fun g => Or.inr (And.intro (FiniteRatio.le_of_neg_le_neg g.right)
        (FiniteRatio.le_of_neg_le_neg g.left)))))
    (fun h => mem_iff.mpr ((mem_iff.mp h).elim
      (fun g => Or.inl (And.intro (FiniteRatio.neg_le_neg g.right)
        (FiniteRatio.neg_le_neg g.left)))
      (fun g => Or.inr (And.intro (FiniteRatio.neg_le_neg g.right)
        (FiniteRatio.neg_le_neg g.left)))))

/-- The negative of a point of the reflected interval lies in the interval. -/
theorem mem_of_neg {x : FiniteRatio} {I : RatioInterval} (h : Mem x (neg I)) : Mem x.neg I :=
  mem_neg_iff.mp (mem_congr (equivalent_symm (FiniteRatio.neg_neg x)) h)

/-- Intervals with equal endpoints have the same points. -/
theorem mem_of_same {x : FiniteRatio} {I J : RatioInterval} (h : Same I J) (m : Mem x I) :
    Mem x J :=
  And.intro
    (FiniteRatio.le_congr (FiniteRatio.min_congr h.left h.right) (equivalent_refl x) m.left)
    (FiniteRatio.le_congr (equivalent_refl x) (FiniteRatio.max_congr h.left h.right) m.right)

/-- Every point of an ordered interval lies in each interval that contains its endpoints in
order. -/
theorem mem_of_inside {x : FiniteRatio} {I J : RatioInterval} (o : Ordered I) (h : Inside I J)
    (m : Mem x I) : Mem x J :=
  have g := (mem_iff_of_ordered o).mp m
  mem_iff.mpr (Or.inl (And.intro (FiniteRatio.le_trans h.left g.left)
    (FiniteRatio.le_trans g.right h.right)))

/-- Two overlapping intervals have a common point. -/
theorem common_point {I J : RatioInterval} (h : Overlap I J) :
    Exists (fun x => And (Mem x I) (Mem x J)) :=
  (FiniteRatio.le_total I.lower I.upper).elim
    (fun hI => (FiniteRatio.le_total J.lower J.upper).elim
      (fun hJ => Exists.intro (FiniteRatio.max I.lower J.lower) (And.intro
        (mem_iff.mpr (Or.inl (And.intro (FiniteRatio.le_max_left _ _)
          (FiniteRatio.max_le hI h.right))))
        (mem_iff.mpr (Or.inl (And.intro (FiniteRatio.le_max_right _ _)
          (FiniteRatio.max_le h.left hJ))))))
      (fun hJ => Exists.intro J.lower (And.intro
        (mem_iff.mpr (Or.inl (And.intro (FiniteRatio.le_trans h.left hJ) h.right)))
        (mem_lower J))))
    (fun hI => Exists.intro I.lower (And.intro (mem_lower I)
      (mem_iff.mpr (Or.inl (And.intro (FiniteRatio.le_trans h.right hI) h.left)))))

end Omega.RatioInterval
