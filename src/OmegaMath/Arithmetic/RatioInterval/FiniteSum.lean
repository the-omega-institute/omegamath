/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.BigOperators.Range
public import OmegaMath.Arithmetic.RatioInterval.Product
public import OmegaMath.Arithmetic.RatioInterval.Width

/-!
Omega original.

Finite sums of rational intervals, and multiples of an interval by a rational number. Sums respect
equality, inclusion and overlap term by term, contain the sums of points of the terms, and have
the sum of the widths as their width.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioInterval

open FiniteRatio (Le Lt Equivalent zero one)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)

/-- Inclusion is reflexive. -/
theorem inside_refl (I : RatioInterval) : Inside I I :=
  And.intro (FiniteRatio.le_refl _) (FiniteRatio.le_refl _)

/-- Inclusion is transitive. -/
theorem inside_trans {I J K : RatioInterval} (h : Inside I J) (g : Inside J K) : Inside I K :=
  And.intro (FiniteRatio.le_trans g.left h.left) (FiniteRatio.le_trans h.right g.right)

/-- Equal intervals lie inside each other. -/
theorem inside_of_same {I J : RatioInterval} (h : Same I J) : Inside I J :=
  And.intro (FiniteRatio.ge_of_equivalent h.left) (FiniteRatio.le_of_equivalent h.right)

/-- The sum of the intervals `f i` over `i < n`, endpoint by endpoint. The empty sum is `[0, 0]`. -/
def sum (f : Nat → RatioInterval) (n : Nat) : RatioInterval := sumRange (point zero) add f n

/-- A relation between intervals that holds for `[0, 0]` and passes to sums of two intervals holds
between two finite sums as soon as it holds between their terms. -/
theorem sum_rel (r : RatioInterval → RatioInterval → Prop) (base : r (point zero) (point zero))
    (step : ∀ I I' J J', r I I' → r J J' → r (I.add J) (I'.add J')) {f g : Nat → RatioInterval}
    (n : Nat) (h : ∀ i, Nat.lt i n → r (f i) (g i)) : r (sum f n) (sum g n) :=
  Nat.rec (motive := fun n => (∀ i, Nat.lt i n → r (f i) (g i)) → r (sum f n) (sum g n))
    (fun _ => base)
    (fun n ih h => step _ _ _ _ (ih (fun i l => h i (Nat.le_succ_of_le l)))
      (h n (Nat.lt_succ_self n))) n h

/-- A property of intervals that holds for `[0, 0]` and passes to sums of two intervals holds for a
finite sum as soon as it holds for its terms. -/
theorem sum_ind (P : RatioInterval → Prop) (base : P (point zero))
    (step : ∀ I J, P I → P J → P (I.add J)) {f : Nat → RatioInterval} (n : Nat)
    (h : ∀ i, Nat.lt i n → P (f i)) : P (sum f n) :=
  sum_rel (fun I _ => P I) base (fun I _ J _ => step I J) (g := f) n h

/-- Sums of equal terms are equal. -/
theorem sum_congr {f g : Nat → RatioInterval} (n : Nat)
    (h : ∀ i, Nat.lt i n → Same (f i) (g i)) : Same (sum f n) (sum g n) :=
  sum_rel Same (same_refl _) (fun _ _ _ _ => add_congr) n h

/-- A sum lies inside another one if its terms lie inside the terms of the other. -/
theorem sum_inside {f g : Nat → RatioInterval} (n : Nat)
    (h : ∀ i, Nat.lt i n → Inside (f i) (g i)) : Inside (sum f n) (sum g n) :=
  sum_rel Inside (inside_refl _) (fun _ _ _ _ => inside_add) n h

/-- A sum of ordered intervals is ordered. -/
theorem ordered_sum {f : Nat → RatioInterval} (n : Nat) (h : ∀ i, Nat.lt i n → Ordered (f i)) :
    Ordered (sum f n) :=
  sum_ind Ordered (FiniteRatio.le_refl zero) (fun _ _ => ordered_add) n h

/-- The sum of the term-by-term sums is the sum of the two sums. -/
theorem sum_add (f g : Nat → RatioInterval) (n : Nat) :
    Same (sum (fun i => (f i).add (g i)) n) ((sum f n).add (sum g n)) :=
  Nat.rec (motive := fun n => Same (sum (fun i => (f i).add (g i)) n) ((sum f n).add (sum g n)))
    (same_symm (zero_add (point zero)))
    (fun _ ih => same_trans (add_congr ih (same_refl _))
      (And.intro (rationalRingLaws.add_add_add_comm _ _ _ _)
        (rationalRingLaws.add_add_add_comm _ _ _ _))) n

/-- A sum over `m + n` indices is the sum over the first `m` plus the sum over the next `n`. -/
theorem sum_append (f : Nat → RatioInterval) (m n : Nat) :
    Same (sum f (m.add n)) ((sum f m).add (sum (fun i => f (m.add i)) n)) :=
  Nat.rec (motive := fun n =>
      Same (sum f (m.add n)) ((sum f m).add (sum (fun i => f (m.add i)) n)))
    (same_symm (same_trans (add_comm _ _) (zero_add _)))
    (fun _ ih => same_trans (add_congr ih (same_refl _)) (add_assoc _ _ _)) n

/-- The width of a sum is the sum of the widths. -/
theorem width_sum (f : Nat → RatioInterval) (n : Nat) :
    Equivalent (width (sum f n)) (sumRange zero FiniteRatio.add (fun i => width (f i)) n) :=
  Nat.rec (motive := fun n =>
      Equivalent (width (sum f n)) (sumRange zero FiniteRatio.add (fun i => width (f i)) n))
    (FiniteRatio.sub_self zero)
    (fun _ ih => equivalent_trans (width_add _ _)
      (FiniteRatio.add_congr ih (equivalent_refl _))) n

/-- Two intervals that both contain the same ordered interval overlap. -/
theorem overlap_of_inside {I J K : RatioInterval} (o : Ordered K) (h : Inside K I)
    (g : Inside K J) : Overlap I J :=
  And.intro (FiniteRatio.le_trans h.left (FiniteRatio.le_trans o g.right))
    (FiniteRatio.le_trans g.left (FiniteRatio.le_trans o h.right))

/-! ### Multiples by a number -/

/-- For `c ≥ 0` and an ordered interval the product with `[c, c]` multiplies both endpoints
by `c`. -/
theorem point_mul_of_nonneg {c : FiniteRatio} (hc : Le zero c) {J : RatioInterval}
    (o : Ordered J) : Same ((point c).mul J) ⟨c.mul J.lower, c.mul J.upper⟩ :=
  have low := (mul_lower_le_corners (point c) J).left.left
  have high := (corners_le_mul_upper (point c) J).left.right
  have mid := FiniteRatio.mul_le_mul_of_nonneg_left hc o
  And.intro
    (FiniteRatio.le_antisymm low (mul_lower_elim (fun t => Le (c.mul J.lower) t)
      (FiniteRatio.le_refl _) mid (FiniteRatio.le_refl _) mid))
    (FiniteRatio.le_antisymm (mul_upper_elim (fun t => Le t (c.mul J.upper))
      mid (FiniteRatio.le_refl _) mid (FiniteRatio.le_refl _)) high)

/-- For `c ≥ 0` the width of `c J` is `c` times the width of the ordered interval `J`. -/
theorem width_point_mul {c : FiniteRatio} (hc : Le zero c) {J : RatioInterval} (o : Ordered J) :
    Equivalent (width ((point c).mul J)) (c.mul (width J)) :=
  have e := point_mul_of_nonneg hc o
  equivalent_trans (FiniteRatio.add_congr e.right (FiniteRatio.neg_congr e.left))
    (equivalent_symm (FiniteRatio.mul_sub c J.upper J.lower))

/-- For `c, d ≥ 0` and an ordered interval, `(c + d) J` is `c J + d J`. -/
theorem add_point_mul {c d : FiniteRatio} (hc : Le zero c) (hd : Le zero d) {J : RatioInterval}
    (o : Ordered J) :
    Same ((point (c.add d)).mul J) (((point c).mul J).add ((point d).mul J)) :=
  have hs : Le zero (c.add d) := FiniteRatio.le_congr (rationalRingLaws.add_zero zero)
    (equivalent_refl _) (FiniteRatio.add_le_add hc hd)
  same_trans (point_mul_of_nonneg hs o)
    (same_trans (J := ⟨(c.mul J.lower).add (d.mul J.lower), (c.mul J.upper).add (d.mul J.upper)⟩)
      (And.intro (rationalRingLaws.add_mul c d J.lower) (rationalRingLaws.add_mul c d J.upper))
      (same_symm (add_congr (point_mul_of_nonneg hc o) (point_mul_of_nonneg hd o))))

/-- Multiplication by a number of either sign distributes over a sum of ordered intervals. -/
theorem point_mul_add (c : FiniteRatio) {J K : RatioInterval} (hJ : Ordered J) (hK : Ordered K) :
    Same ((point c).mul (J.add K)) (((point c).mul J).add ((point c).mul K)) :=
  (mul_add_same_iff (point c)).mpr (equivalent_refl c) J K hJ hK

/-- Multiplication by a number of either sign distributes over a finite sum of ordered
intervals. -/
theorem point_mul_sum (c : FiniteRatio) {f : Nat → RatioInterval} (n : Nat)
    (h : ∀ i, Nat.lt i n → Ordered (f i)) :
    Same ((point c).mul (sum f n)) (sum (fun i => (point c).mul (f i)) n) :=
  Nat.rec (motive := fun n => (∀ i, Nat.lt i n → Ordered (f i)) →
      Same ((point c).mul (sum f n)) (sum (fun i => (point c).mul (f i)) n))
    (fun _ => same_trans (mul_comm (point c) (point zero)) (zero_mul (point c)))
    (fun n ih h =>
      have before := fun i l => h i (Nat.le_succ_of_le l)
      same_trans (point_mul_add c (ordered_sum n before) (h n (Nat.lt_succ_self n)))
        (add_congr (ih before) (same_refl _))) n h

end Omega.RatioInterval
