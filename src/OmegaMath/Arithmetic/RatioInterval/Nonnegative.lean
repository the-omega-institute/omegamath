/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Arithmetic.RatioInterval.Sum
public import OmegaMath.Arithmetic.RatioInterval.Corner

/-!
Omega original.

Products of intervals of nonnegative exact ratios.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioInterval

open FiniteRatio (Le zero)

/-- The product of two ordered intervals with nonnegative lower endpoints runs from the product of
the lower endpoints to the product of the upper ones. -/
theorem mul_same_of_nonneg {I J : RatioInterval} (hI : Le zero I.lower) (hJ : Le zero J.lower)
    (oI : Ordered I) (oJ : Ordered J) :
    Same (mul I J) ⟨I.lower.mul J.lower, I.upper.mul J.upper⟩ :=
  have uI : Le zero I.upper := FiniteRatio.le_trans hI oI
  have uJ : Le zero J.upper := FiniteRatio.le_trans hJ oJ
  have lu := FiniteRatio.mul_le_mul_of_nonneg_left hI oJ
  have ul := FiniteRatio.mul_le_mul_of_nonneg_right hJ oI
  have ul' := FiniteRatio.mul_le_mul_of_nonneg_left uI oJ
  have lu' := FiniteRatio.mul_le_mul_of_nonneg_right uJ oI
  And.intro
    (FiniteRatio.le_antisymm (mul_lower_le_corners I J).left.left
      (mul_lower_elim (I := I) (J := J) (Le (I.lower.mul J.lower)) (FiniteRatio.le_refl _) lu ul
        (FiniteRatio.le_trans lu lu')))
    (FiniteRatio.le_antisymm
      (mul_upper_elim (I := I) (J := J) (fun x => Le x (I.upper.mul J.upper))
        (FiniteRatio.le_trans lu lu') lu' ul' (FiniteRatio.le_refl _))
      (corners_le_mul_upper I J).right.right)

end Omega.RatioInterval
