/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Arithmetic.RatioInterval.Sum

/-!
Omega original.

Points of intervals of exact ratios: points of a sum, of a single-point interval, and between two
given points.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioInterval

open FiniteRatio (Le equivalent_refl)

/-- The sum of two points lies in the sum of two ordered intervals that contain them. -/
theorem mem_add_of_ordered {I J : RatioInterval} {x y : FiniteRatio} (oI : Ordered I)
    (oJ : Ordered J) (hx : Mem x I) (hy : Mem y J) : Mem (x.add y) (I.add J) :=
  have p := (mem_iff_of_ordered oI).mp hx
  have q := (mem_iff_of_ordered oJ).mp hy
  (mem_iff_of_ordered (ordered_add oI oJ)).mpr
    (And.intro (FiniteRatio.add_le_add p.left q.left) (FiniteRatio.add_le_add p.right q.right))

/-- The interval `[c, c]` is ordered. -/
theorem ordered_point (c : FiniteRatio) : Ordered (point c) := FiniteRatio.le_refl c

/-- The interval `[c, c]` contains `c`. -/
theorem mem_point (c : FiniteRatio) : Mem c (point c) :=
  mem_point_iff.mpr (equivalent_refl c)

/-- Points between two members of an interval are members. -/
theorem mem_of_between {I : RatioInterval} {a b y : FiniteRatio} (ha : Mem a I) (hb : Mem b I)
    (hy : Mem y ⟨a, b⟩) : Mem y I :=
  And.intro (FiniteRatio.le_trans (FiniteRatio.le_min ha.left hb.left) hy.left)
    (FiniteRatio.le_trans hy.right (FiniteRatio.max_le ha.right hb.right))

end Omega.RatioInterval
