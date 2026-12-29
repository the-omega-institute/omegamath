/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Arithmetic.RatioInterval.Hull

/-!
Omega original.

The endpoints of a product of intervals are endpoint products, and every product of points
of the two intervals lies between them. The product interval is ordered, and it is the smallest
interval that contains these products.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioInterval

open FiniteRatio (Le Lt Equivalent zero one min max abs)

/-- A property of all four endpoint products holds for the lower endpoint of the product. -/
theorem mul_lower_elim {I J : RatioInterval} (P : FiniteRatio → Prop)
    (ll : P (I.lower.mul J.lower)) (lu : P (I.lower.mul J.upper))
    (ul : P (I.upper.mul J.lower)) (uu : P (I.upper.mul J.upper)) : P (mul I J).lower :=
  FiniteRatio.min_elim P (FiniteRatio.min_elim P ll lu) (FiniteRatio.min_elim P ul uu)

/-- A property of all four endpoint products holds for the upper endpoint of the product. -/
theorem mul_upper_elim {I J : RatioInterval} (P : FiniteRatio → Prop)
    (ll : P (I.lower.mul J.lower)) (lu : P (I.lower.mul J.upper))
    (ul : P (I.upper.mul J.lower)) (uu : P (I.upper.mul J.upper)) : P (mul I J).upper :=
  FiniteRatio.max_elim P (FiniteRatio.max_elim P ll lu) (FiniteRatio.max_elim P ul uu)

/-- The lower endpoint of a product is one of the four endpoint products. -/
theorem mul_lower_corner (I J : RatioInterval) :
    Or (Or (Eq (mul I J).lower (I.lower.mul J.lower)) (Eq (mul I J).lower (I.lower.mul J.upper)))
      (Or (Eq (mul I J).lower (I.upper.mul J.lower)) (Eq (mul I J).lower (I.upper.mul J.upper))) :=
  mul_lower_elim (I := I) (J := J)
    (fun q => Or (Or (Eq q (I.lower.mul J.lower)) (Eq q (I.lower.mul J.upper)))
      (Or (Eq q (I.upper.mul J.lower)) (Eq q (I.upper.mul J.upper))))
    (Or.inl (Or.inl rfl)) (Or.inl (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))

/-- The upper endpoint of a product is one of the four endpoint products. -/
theorem mul_upper_corner (I J : RatioInterval) :
    Or (Or (Eq (mul I J).upper (I.lower.mul J.lower)) (Eq (mul I J).upper (I.lower.mul J.upper)))
      (Or (Eq (mul I J).upper (I.upper.mul J.lower)) (Eq (mul I J).upper (I.upper.mul J.upper))) :=
  mul_upper_elim (I := I) (J := J)
    (fun q => Or (Or (Eq q (I.lower.mul J.lower)) (Eq q (I.lower.mul J.upper)))
      (Or (Eq q (I.upper.mul J.lower)) (Eq q (I.upper.mul J.upper))))
    (Or.inl (Or.inl rfl)) (Or.inl (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))

/-- The lower endpoint of a product is at most each of the four endpoint products. -/
theorem mul_lower_le_corners (I J : RatioInterval) :
    And (And (Le (mul I J).lower (I.lower.mul J.lower)) (Le (mul I J).lower (I.lower.mul J.upper)))
      (And (Le (mul I J).lower (I.upper.mul J.lower))
        (Le (mul I J).lower (I.upper.mul J.upper))) :=
  have left := FiniteRatio.min_le_left
    (FiniteRatio.min (I.lower.mul J.lower) (I.lower.mul J.upper))
    (FiniteRatio.min (I.upper.mul J.lower) (I.upper.mul J.upper))
  have right := FiniteRatio.min_le_right
    (FiniteRatio.min (I.lower.mul J.lower) (I.lower.mul J.upper))
    (FiniteRatio.min (I.upper.mul J.lower) (I.upper.mul J.upper))
  And.intro
    (And.intro (FiniteRatio.le_trans left (FiniteRatio.min_le_left _ _))
      (FiniteRatio.le_trans left (FiniteRatio.min_le_right _ _)))
    (And.intro (FiniteRatio.le_trans right (FiniteRatio.min_le_left _ _))
      (FiniteRatio.le_trans right (FiniteRatio.min_le_right _ _)))

/-- Each of the four endpoint products is at most the upper endpoint of the product. -/
theorem corners_le_mul_upper (I J : RatioInterval) :
    And (And (Le (I.lower.mul J.lower) (mul I J).upper) (Le (I.lower.mul J.upper) (mul I J).upper))
      (And (Le (I.upper.mul J.lower) (mul I J).upper)
        (Le (I.upper.mul J.upper) (mul I J).upper)) :=
  have left := FiniteRatio.le_max_left
    (FiniteRatio.max (I.lower.mul J.lower) (I.lower.mul J.upper))
    (FiniteRatio.max (I.upper.mul J.lower) (I.upper.mul J.upper))
  have right := FiniteRatio.le_max_right
    (FiniteRatio.max (I.lower.mul J.lower) (I.lower.mul J.upper))
    (FiniteRatio.max (I.upper.mul J.lower) (I.upper.mul J.upper))
  And.intro
    (And.intro (FiniteRatio.le_trans (FiniteRatio.le_max_left _ _) left)
      (FiniteRatio.le_trans (FiniteRatio.le_max_right _ _) left))
    (And.intro (FiniteRatio.le_trans (FiniteRatio.le_max_left _ _) right)
      (FiniteRatio.le_trans (FiniteRatio.le_max_right _ _) right))

private theorem le_mul_left {J : RatioInterval} {x y t : FiniteRatio} (hy : Mem y J)
    (hl : Le t (x.mul J.lower)) (hu : Le t (x.mul J.upper)) : Le t (x.mul y) :=
  Or.elim (FiniteRatio.le_total zero x)
    (fun s => Or.elim (mem_iff.mp hy)
      (fun g => FiniteRatio.le_trans hl (FiniteRatio.mul_le_mul_of_nonneg_left s g.left))
      (fun g => FiniteRatio.le_trans hu (FiniteRatio.mul_le_mul_of_nonneg_left s g.left)))
    (fun s => Or.elim (mem_iff.mp hy)
      (fun g => FiniteRatio.le_trans hu (FiniteRatio.mul_le_mul_of_nonpos_left s g.right))
      (fun g => FiniteRatio.le_trans hl (FiniteRatio.mul_le_mul_of_nonpos_left s g.right)))

private theorem mul_left_le {J : RatioInterval} {x y t : FiniteRatio} (hy : Mem y J)
    (hl : Le (x.mul J.lower) t) (hu : Le (x.mul J.upper) t) : Le (x.mul y) t :=
  Or.elim (FiniteRatio.le_total zero x)
    (fun s => Or.elim (mem_iff.mp hy)
      (fun g => FiniteRatio.le_trans (FiniteRatio.mul_le_mul_of_nonneg_left s g.right) hu)
      (fun g => FiniteRatio.le_trans (FiniteRatio.mul_le_mul_of_nonneg_left s g.right) hl))
    (fun s => Or.elim (mem_iff.mp hy)
      (fun g => FiniteRatio.le_trans (FiniteRatio.mul_le_mul_of_nonpos_left s g.left) hl)
      (fun g => FiniteRatio.le_trans (FiniteRatio.mul_le_mul_of_nonpos_left s g.left) hu))

private theorem le_mul_right {J : RatioInterval} {x y t : FiniteRatio} (hy : Mem y J)
    (hl : Le t (J.lower.mul x)) (hu : Le t (J.upper.mul x)) : Le t (y.mul x) :=
  Or.elim (FiniteRatio.le_total zero x)
    (fun s => Or.elim (mem_iff.mp hy)
      (fun g => FiniteRatio.le_trans hl (FiniteRatio.mul_le_mul_of_nonneg_right s g.left))
      (fun g => FiniteRatio.le_trans hu (FiniteRatio.mul_le_mul_of_nonneg_right s g.left)))
    (fun s => Or.elim (mem_iff.mp hy)
      (fun g => FiniteRatio.le_trans hu (FiniteRatio.mul_le_mul_of_nonpos_right s g.right))
      (fun g => FiniteRatio.le_trans hl (FiniteRatio.mul_le_mul_of_nonpos_right s g.right)))

private theorem mul_right_le {J : RatioInterval} {x y t : FiniteRatio} (hy : Mem y J)
    (hl : Le (J.lower.mul x) t) (hu : Le (J.upper.mul x) t) : Le (y.mul x) t :=
  Or.elim (FiniteRatio.le_total zero x)
    (fun s => Or.elim (mem_iff.mp hy)
      (fun g => FiniteRatio.le_trans (FiniteRatio.mul_le_mul_of_nonneg_right s g.right) hu)
      (fun g => FiniteRatio.le_trans (FiniteRatio.mul_le_mul_of_nonneg_right s g.right) hl))
    (fun s => Or.elim (mem_iff.mp hy)
      (fun g => FiniteRatio.le_trans (FiniteRatio.mul_le_mul_of_nonpos_right s g.left) hl)
      (fun g => FiniteRatio.le_trans (FiniteRatio.mul_le_mul_of_nonpos_right s g.left) hu))

/-- A product of points of two intervals lies between the endpoints of the product interval. -/
theorem mul_between {I J : RatioInterval} {x y : FiniteRatio} (hx : Mem x I) (hy : Mem y J) :
    And (Le (mul I J).lower (x.mul y)) (Le (x.mul y) (mul I J).upper) :=
  have low := mul_lower_le_corners I J
  have high := corners_le_mul_upper I J
  And.intro
    (le_mul_left hy (le_mul_right hx low.left.left low.right.left)
      (le_mul_right hx low.left.right low.right.right))
    (mul_left_le hy (mul_right_le hx high.left.left high.right.left)
      (mul_right_le hx high.left.right high.right.right))

/-- A product of points of two intervals is a point of the product interval. -/
theorem mem_mul {I J : RatioInterval} {x y : FiniteRatio} (hx : Mem x I) (hy : Mem y J) :
    Mem (x.mul y) (mul I J) :=
  mem_iff.mpr (Or.inl (mul_between hx hy))

/-- A lower bound of all products of points is a lower bound of the product interval. -/
theorem le_mul_lower {I J : RatioInterval} {t : FiniteRatio}
    (h : ∀ x y, Mem x I → Mem y J → Le t (x.mul y)) : Le t (mul I J).lower :=
  mul_lower_elim (I := I) (J := J) (Le t)
    (h _ _ (mem_lower I) (mem_lower J)) (h _ _ (mem_lower I) (mem_upper J))
    (h _ _ (mem_upper I) (mem_lower J)) (h _ _ (mem_upper I) (mem_upper J))

/-- An upper bound of all products of points is an upper bound of the product interval. -/
theorem mul_upper_le {I J : RatioInterval} {t : FiniteRatio}
    (h : ∀ x y, Mem x I → Mem y J → Le (x.mul y) t) : Le (mul I J).upper t :=
  mul_upper_elim (I := I) (J := J) (fun q => Le q t)
    (h _ _ (mem_lower I) (mem_lower J)) (h _ _ (mem_lower I) (mem_upper J))
    (h _ _ (mem_upper I) (mem_lower J)) (h _ _ (mem_upper I) (mem_upper J))

/-- A product has its endpoints in order, whatever its factors are. -/
theorem ordered_mul (I J : RatioInterval) : Ordered (mul I J) :=
  have h := mul_between (mem_lower I) (mem_lower J)
  FiniteRatio.le_trans h.left h.right

end Omega.RatioInterval
