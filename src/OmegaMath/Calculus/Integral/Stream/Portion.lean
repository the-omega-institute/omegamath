/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Integral.Mesh
public import OmegaMath.Calculus.Integral.Stream.Clamp

/-!
Omega original.

The length of the part of an interval that lies to the left of a point `x`. It grows with `x`, is
additive when the interval is cut, and changes only if the interval meets the range in which `x`
moves. These portions are the weights with which the pieces of a fixed mesh enter the integral up to
`x`. Multiplication by an interval of nonnegative numbers is distributive, so the sums with such
weights refine like ordinary interval sums.
-/

noncomputable section

@[expose] public section

namespace Omega.Integral

open FiniteRatio (Le Lt Equivalent zero)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Mem Same Inside Ordered point inside_trans inside_refl)

/-! ### Portions -/

/-- The length of the part of `I` to the left of `x`. It is zero if `x` is to the left of `I`, and
the whole width if `x` is to the right of `I`. -/
def portion (I : RatioInterval) (x : FiniteRatio) : FiniteRatio := (clamp I x).sub I.lower

/-- A portion is nonnegative. -/
theorem portion_nonneg (I : RatioInterval) (x : FiniteRatio) : Le zero (portion I x) :=
  FiniteRatio.sub_nonneg_iff.mpr (FiniteRatio.le_max_left _ _)

/-- A portion is at most the width. -/
theorem portion_le_width {I : RatioInterval} (o : Ordered I) (x : FiniteRatio) :
    Le (portion I x) I.width :=
  FiniteRatio.add_le_add_right (clamp_inside o x).right I.lower.neg

/-- Portions grow with the point. -/
theorem portion_mono (I : RatioInterval) {x y : FiniteRatio} (h : Le x y) :
    Le (portion I x) (portion I y) :=
  FiniteRatio.add_le_add_right (clamp_mono I h) I.lower.neg

/-- Portions depend only on the values of the ratios. -/
theorem portion_congr {I J : RatioInterval} (e : Same I J) {x y : FiniteRatio}
    (g : Equivalent x y) : Equivalent (portion I x) (portion J y) :=
  rationalRingLaws.sub_congr (clamp_congr e g) e.left

/-- No part of `I` lies to the left of a point that is itself to the left of `I`. -/
theorem portion_of_le {I : RatioInterval} {x : FiniteRatio} (h : Le x I.lower) :
    Equivalent (portion I x) zero :=
  equivalent_trans (FiniteRatio.add_congr (clamp_of_le h) (equivalent_refl _))
    (FiniteRatio.sub_self _)

/-- The whole of `I` lies to the left of a point to the right of `I`. -/
theorem portion_of_ge {I : RatioInterval} (o : Ordered I) {x : FiniteRatio} (h : Le I.upper x) :
    Equivalent (portion I x) I.width :=
  FiniteRatio.add_congr (clamp_of_ge o h) (equivalent_refl _)

/-- The portion of `I` at one of its points `x` is the distance of `x` from the lower endpoint. -/
theorem portion_of_inside {I : RatioInterval} {x : FiniteRatio} (h : Inside (point x) I) :
    Equivalent (portion I x) (x.sub I.lower) :=
  FiniteRatio.add_congr (clamp_of_inside h) (equivalent_refl _)

/-- Portions are additive when the interval is cut at a point `m`. -/
theorem portion_add {c m d : FiniteRatio} (h : Le c m) (g : Le m d) (x : FiniteRatio) :
    Equivalent (portion ⟨c, d⟩ x) ((portion ⟨c, m⟩ x).add (portion ⟨m, d⟩ x)) :=
  (FiniteRatio.le_total x m).elim
    (fun l =>
      have first : Equivalent (FiniteRatio.min x d) (FiniteRatio.min x m) :=
        equivalent_trans (FiniteRatio.min_of_le (FiniteRatio.le_trans l g))
          (equivalent_symm (FiniteRatio.min_of_le l))
      equivalent_trans (FiniteRatio.add_congr
          (FiniteRatio.max_congr (equivalent_refl c) first) (equivalent_refl _))
        (equivalent_symm (equivalent_trans (FiniteRatio.add_congr (equivalent_refl _)
          (portion_of_le (I := ⟨m, d⟩) l)) (rationalRingLaws.add_zero _))))
    (fun l =>
      let t := FiniteRatio.min x d
      have beyond : Le m t := FiniteRatio.le_min l g
      have left : Equivalent (clamp ⟨c, d⟩ x) (clamp ⟨m, d⟩ x) :=
        equivalent_trans (FiniteRatio.max_of_le (FiniteRatio.le_trans h beyond))
          (equivalent_symm (FiniteRatio.max_of_le beyond))
      equivalent_symm (equivalent_trans
        (FiniteRatio.add_congr (portion_of_ge (I := ⟨c, m⟩) h l) (equivalent_refl _))
        (equivalent_trans (rationalRingLaws.add_comm _ _)
          (equivalent_trans (FiniteRatio.sub_add_sub_cancel (clamp ⟨m, d⟩ x) m c)
            (FiniteRatio.add_congr (equivalent_symm left) (equivalent_refl _))))))

/-- For `x ≤ y` the portions of `I` at `x` and `y` are equal, or `I` and `[x, y]` have a common
point. -/
theorem portion_eq_or_meets {I : RatioInterval} (o : Ordered I) {x y : FiniteRatio} (h : Le x y) :
    Or (Equivalent (portion I x) (portion I y))
      (Exists (fun p => And (Inside (point p) I) (Inside (point p) ⟨x, y⟩))) :=
  (FiniteRatio.le_total y I.lower).elim
    (fun l => Or.inl (equivalent_trans (portion_of_le (FiniteRatio.le_trans h l))
      (equivalent_symm (portion_of_le l))))
    (fun l => (FiniteRatio.le_total I.upper x).elim
      (fun g => Or.inl (equivalent_trans (portion_of_ge o g)
        (equivalent_symm (portion_of_ge o (FiniteRatio.le_trans g h)))))
      (fun g => Or.inr (Exists.intro (clamp I y) (And.intro (clamp_inside o y)
        (And.intro (FiniteRatio.le_trans (FiniteRatio.le_min h g) (FiniteRatio.le_max_right _ _))
          (FiniteRatio.max_le l (FiniteRatio.min_le_left _ _)))))))

/-- The interval of the portions of `I` at the points of `J`. -/
def share (I J : RatioInterval) : RatioInterval := ⟨portion I J.lower, portion I J.upper⟩

/-- The portions at the points of an ordered interval form an ordered interval. -/
theorem ordered_share (I : RatioInterval) {J : RatioInterval} (o : Ordered J) :
    Ordered (share I J) := portion_mono I o

/-- Smaller intervals of points give smaller intervals of portions. -/
theorem share_inside (I : RatioInterval) {J K : RatioInterval} (h : Inside J K) :
    Inside (share I J) (share I K) :=
  And.intro (portion_mono I h.left) (portion_mono I h.right)

/-- The portions of an ordered interval `I` have magnitude at most the width of `I`. -/
theorem magnitude_share_le {I : RatioInterval} (o : Ordered I) (J : RatioInterval) :
    Le (share I J).magnitude I.width :=
  have part (x : FiniteRatio) : Le (portion I x).abs I.width :=
    FiniteRatio.le_trans (FiniteRatio.le_of_equivalent
      (FiniteRatio.abs_of_nonneg (portion_nonneg I x))) (portion_le_width o x)
  FiniteRatio.max_le (part J.lower) (part J.upper)

/-! ### Products with intervals of nonnegative numbers -/

/-- For an interval `P` of nonnegative numbers the lower endpoint of `P J` is the product of the
lower endpoint of `J` with the lower endpoint of `P`, if the former is nonnegative, and with the
upper endpoint of `P` otherwise. -/
private theorem lower_le_mul {P J : RatioInterval} (hP : Le zero P.lower) (oP : Ordered P)
    (oJ : Ordered J) :
    And (Le zero J.lower → Le (P.lower.mul J.lower) (P.mul J).lower)
      (Le J.lower zero → Le (P.upper.mul J.lower) (P.mul J).lower) :=
  And.intro
    (fun h => RatioInterval.le_mul_lower (fun _ _ hp hj =>
      have p := (RatioInterval.mem_iff_of_ordered oP).mp hp
      have j := (RatioInterval.mem_iff_of_ordered oJ).mp hj
      FiniteRatio.mul_le_mul p.left j.left h (FiniteRatio.le_trans hP p.left)))
    (fun h => RatioInterval.le_mul_lower (fun _ _ hp hj =>
      have p := (RatioInterval.mem_iff_of_ordered oP).mp hp
      have j := (RatioInterval.mem_iff_of_ordered oJ).mp hj
      FiniteRatio.le_trans (FiniteRatio.mul_le_mul_of_nonpos_right h p.right)
        (FiniteRatio.mul_le_mul_of_nonneg_left (FiniteRatio.le_trans hP p.left) j.left)))

private theorem mul_le_upper {P J : RatioInterval} (hP : Le zero P.lower) (oP : Ordered P)
    (oJ : Ordered J) :
    And (Le zero J.upper → Le (P.mul J).upper (P.upper.mul J.upper))
      (Le J.upper zero → Le (P.mul J).upper (P.lower.mul J.upper)) :=
  And.intro
    (fun h => RatioInterval.mul_upper_le (fun _ _ hp hj =>
      have p := (RatioInterval.mem_iff_of_ordered oP).mp hp
      have j := (RatioInterval.mem_iff_of_ordered oJ).mp hj
      FiniteRatio.le_trans
        (FiniteRatio.mul_le_mul_of_nonneg_left (FiniteRatio.le_trans hP p.left) j.right)
        (FiniteRatio.mul_le_mul_of_nonneg_right h p.right)))
    (fun h => RatioInterval.mul_upper_le (fun _ _ hp hj =>
      have p := (RatioInterval.mem_iff_of_ordered oP).mp hp
      have j := (RatioInterval.mem_iff_of_ordered oJ).mp hj
      FiniteRatio.le_trans
        (FiniteRatio.mul_le_mul_of_nonneg_left (FiniteRatio.le_trans hP p.left) j.right)
        (FiniteRatio.mul_le_mul_of_nonpos_right h p.left)))

/-- Multiplication distributes over the sum of two intervals of nonnegative numbers. -/
theorem add_mul_of_nonneg {P Q J : RatioInterval} (hP : Le zero P.lower) (oP : Ordered P)
    (hQ : Le zero Q.lower) (oQ : Ordered Q) (oJ : Ordered J) :
    Same ((P.add Q).mul J) ((P.mul J).add (Q.mul J)) :=
  have corners := RatioInterval.mul_lower_le_corners (P.add Q) J
  have tops := RatioInterval.corners_le_mul_upper (P.add Q) J
  have split (p q j : FiniteRatio) : Equivalent ((p.add q).mul j) ((p.mul j).add (q.mul j)) :=
    rationalRingLaws.add_mul p q j
  RatioInterval.same_of_inside
    (RatioInterval.inside_congr (RatioInterval.mul_comm J (P.add Q))
      (RatioInterval.add_congr (RatioInterval.mul_comm J P) (RatioInterval.mul_comm J Q))
      (RatioInterval.mul_add_inside J P Q))
    (And.intro
      ((FiniteRatio.le_total zero J.lower).elim
        (fun h => FiniteRatio.le_trans corners.left.left (FiniteRatio.le_trans
          (FiniteRatio.le_of_equivalent (split _ _ _)) (FiniteRatio.add_le_add
            ((lower_le_mul hP oP oJ).left h) ((lower_le_mul hQ oQ oJ).left h))))
        (fun h => FiniteRatio.le_trans corners.right.left (FiniteRatio.le_trans
          (FiniteRatio.le_of_equivalent (split _ _ _)) (FiniteRatio.add_le_add
            ((lower_le_mul hP oP oJ).right h) ((lower_le_mul hQ oQ oJ).right h)))))
      ((FiniteRatio.le_total zero J.upper).elim
        (fun h => FiniteRatio.le_trans (FiniteRatio.add_le_add
            ((mul_le_upper hP oP oJ).left h) ((mul_le_upper hQ oQ oJ).left h))
          (FiniteRatio.le_trans (FiniteRatio.ge_of_equivalent (split _ _ _)) tops.right.right))
        (fun h => FiniteRatio.le_trans (FiniteRatio.add_le_add
            ((mul_le_upper hP oP oJ).right h) ((mul_le_upper hQ oQ oJ).right h))
          (FiniteRatio.le_trans (FiniteRatio.ge_of_equivalent (split _ _ _)) tops.left.right))))

end Omega.Integral
