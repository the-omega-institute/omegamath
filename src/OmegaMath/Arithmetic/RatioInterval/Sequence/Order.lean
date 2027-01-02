/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.QuadraticExt.Polynomial.Combination
public import OmegaMath.Arithmetic.RatioInterval.Sequence.Convergent
public import OmegaMath.Arithmetic.RatioInterval.Sequence.Precedes

/-!
Omega original.

The order of convergent sequences of intervals. `AtMost x y` says that at every level the lower
endpoint of `x` is at most the upper endpoint of `y`: the real number given by `x` is at most the
one given by `y`. It is the negation of `Precedes y x`, and two sequences overlap exactly when each
is at most the other. Both orders are compatible with sums and with products of positive numbers.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioInterval.Sequence

open Omega.Polynomial (Variables prove e0 e1 e2 e3)
open FiniteRatio (Le Lt Equivalent zero one equivalent_refl equivalent_symm equivalent_trans)

variable {x y z u v : Nat → RatioInterval}

/-- The number given by `x` is at most the number given by `y`: at every level the lower endpoint of
`x` is at most the upper endpoint of `y`. -/
def AtMost (x y : Nat → RatioInterval) : Prop := ∀ n, Le (x n).lower (y n).upper

/-- One sequence is at most another exactly when the other one does not precede it. -/
theorem atMost_iff_not_precedes : Iff (AtMost x y) (Not (Precedes y x)) :=
  Iff.intro
    (fun h p => p.elim (fun n l => FiniteRatio.lt_iff_not_le.mp l (h n)))
    (fun h n => (FiniteRatio.lt_or_le (y n).upper (x n).lower).elim
      (fun l => False.elim (h (Exists.intro n l))) (fun l => l))

/-- Two sequences overlap exactly when each is at most the other. -/
theorem overlap_iff_atMost : Iff (Overlap x y) (And (AtMost x y) (AtMost y x)) :=
  Iff.intro (fun h => And.intro (fun n => (h n).left) (fun n => (h n).right))
    (fun h n => And.intro (h.left n) (h.right n))

/-- Two sequences overlap exactly when neither precedes the other. -/
theorem overlap_iff_not_precedes :
    Iff (Overlap x y) (And (Not (Precedes x y)) (Not (Precedes y x))) :=
  Iff.intro
    (fun h => And.intro (atMost_iff_not_precedes.mp (overlap_iff_atMost.mp h).right)
      (atMost_iff_not_precedes.mp (overlap_iff_atMost.mp h).left))
    (fun h => overlap_iff_atMost.mpr (And.intro (atMost_iff_not_precedes.mpr h.right)
      (atMost_iff_not_precedes.mpr h.left)))

/-- Overlapping sequences are at most each other. -/
theorem AtMost.of_overlap (h : Overlap x y) : AtMost x y := (overlap_iff_atMost.mp h).left

/-- A sequence of ordered intervals is at most itself. -/
theorem AtMost.refl (o : Ordered x) : AtMost x x := o

/-- The order is transitive through a convergent middle sequence. -/
theorem AtMost.trans (hx : Nested x) (hy : Convergent y) (hz : Nested z) (h : AtMost x y)
    (g : AtMost y z) : AtMost x z := order_trans_of_convergent hx hy hz h g

/-- If one sequence is at most another, the inequality holds between any two levels. -/
theorem AtMost.levels (hx : Nested x) (hy : Nested y) (h : AtMost x y) (n m : Nat) :
    Le (x n).lower (y m).upper :=
  let k := Nat.max n m
  FiniteRatio.le_trans (hx n k (Nat.le_max_left n m)).left
    (FiniteRatio.le_trans (h k) (hy m k (Nat.le_max_right n m)).right)

/-- Sums keep the order. -/
theorem AtMost.add (h : AtMost x y) (g : AtMost u v) : AtMost (add x u) (add y v) := fun n =>
  FiniteRatio.add_le_add (h n) (g n)

/-- Negation reverses the order. -/
theorem AtMost.neg (h : AtMost x y) : AtMost (neg y) (neg x) := fun n =>
  FiniteRatio.neg_le_neg (h n)

/-- A rational number is at most a second one exactly when the constant sequences are so
ordered. -/
theorem atMost_const_iff {a b : FiniteRatio} : Iff (AtMost (const a) (const b)) (Le a b) :=
  Iff.intro (fun h => h Nat.zero) (fun h _ => h)

/-- A rational number precedes a second one exactly when it is smaller. -/
theorem precedes_const_iff {a b : FiniteRatio} : Iff (Precedes (const a) (const b)) (Lt a b) :=
  Iff.intro (fun h => h.elim (fun _ l => l)) (fun h => Exists.intro Nat.zero h)

/-- A sequence that precedes another is at most that other one. -/
theorem Precedes.atMost (ox : Ordered x) (hx : Nested x) (oy : Ordered y) (hy : Nested y)
    (h : Precedes x y) : AtMost x y :=
  atMost_iff_not_precedes.mpr (h.asymm ox hx oy hy)

private theorem sum_of_widths (a b c d : FiniteRatio) :
    Equivalent ((b.sub a).add (d.sub c)) ((d.sub a).add (b.sub c)) :=
  prove rationalRing rationalRingLaws
    (.cons a (.cons b (.cons c (.cons d (Variables.nil rationalRing)))))
    (.add (.sub e1 e0) (.sub e3 e2)) (.add (.sub e3 e0) (.sub e1 e2)) rfl

/-- If at all levels the upper endpoint of `y` is above the lower endpoint of `x` by at least some
fixed positive number, then `x` precedes `y`. The two sequences are convergent at any rate. -/
theorem precedes_of_gap_of_convergent (hx : Convergent x) (hy : Convergent y) {g : FiniteRatio}
    (hg : Lt zero g) (h : ∀ k, Le ((x k).lower.add g) (y k).upper) : Precedes x y :=
  have hh := FiniteRatio.half_pos hg
  (hx.beyond hh Nat.zero).elim fun k hk => (hy.beyond hh k).elim fun m hm =>
    have small : Lt ((x m).width.add (y m).width) g :=
      FiniteRatio.lt_congr (equivalent_refl _) (FiniteRatio.half_add_half g)
        (FiniteRatio.add_lt_add_of_lt_of_le
          (FiniteRatio.lt_of_le_of_lt (width_le_of_inside (hx.nested k m hm.left)) hk.right)
          (FiniteRatio.le_of_lt hm.right))
    Exists.intro m (FiniteRatio.lt_iff_not_le.mpr (fun l =>
      FiniteRatio.lt_iff_not_le.mp small
        (FiniteRatio.le_congr (rationalRingLaws.add_zero g)
          (equivalent_symm (sum_of_widths (x m).lower (x m).upper (y m).lower (y m).upper))
          (FiniteRatio.add_le_add (FiniteRatio.le_sub_iff_add_le.mpr (h m))
            (FiniteRatio.sub_nonneg_iff.mpr l)))))

/-- The strict order passes to overlapping convergent sequences. -/
theorem Precedes.congr_of_convergent (hx : Nested x) (hy : Nested y) (hu : Convergent u)
    (hv : Convergent v) (e : Overlap x u) (f : Overlap y v) (h : Precedes x y) : Precedes u v :=
  (h.later hx hy).elim fun k hk =>
    have gap : Lt zero ((y k).lower.sub (x k).upper) :=
      FiniteRatio.sub_pos_iff.mpr (hk k (Nat.le_refl k))
    precedes_of_gap_of_convergent hu hv gap (fun m =>
      have i := overlap_levels hx hu.nested e k m
      have j := overlap_levels hy hv.nested f k m
      FiniteRatio.le_trans (FiniteRatio.add_le_add_right i.right _)
        (FiniteRatio.le_trans (FiniteRatio.le_sub_iff_add_le.mp (FiniteRatio.le_refl _)) j.left))

/-! ### Sums, products and comparison -/

/-- The square of a sequence is nonnegative. -/
theorem square_nonneg (x : Nat → RatioInterval) : AtMost (const zero) (mul x x) := fun _ =>
  FiniteRatio.le_trans (FiniteRatio.zero_le_iff_num_nonneg.mpr (Int.square_nonneg _))
    (RatioInterval.corners_le_mul_upper _ _).left.left

/-- If the square is at most one, then so is the number. -/
theorem le_one_of_square (ox : Ordered x) (h : AtMost (mul x x) (const one)) :
    AtMost x (const one) := fun n =>
  (FiniteRatio.lt_or_le one (x n).lower).elim
    (fun l =>
      have low {p : FiniteRatio} (hp : Mem p (x n)) : Le (x n).lower p :=
        ((mem_iff_of_ordered (ox n)).mp hp).left
      FiniteRatio.le_trans (le_mul_lower (fun p _ hp hq =>
        have p1 := low hp
        have p0 : Le zero p := FiniteRatio.le_trans (FiniteRatio.le_trans
          FiniteRatio.zero_le_one (FiniteRatio.le_of_lt l)) p1
        FiniteRatio.le_trans p1 (FiniteRatio.le_congr (rationalRingLaws.mul_one p)
          (equivalent_refl _) (FiniteRatio.mul_le_mul_of_nonneg_left p0
            (FiniteRatio.le_trans (FiniteRatio.le_of_lt l) (low hq)))))) (h n))
    (fun l => l)

/-- A product of two positive numbers is positive. -/
theorem Precedes.mul_pos (hx : Nested x) (ox : Ordered x) (hy : Nested y) (oy : Ordered y)
    (h : Precedes (const zero) x) (g : Precedes (const zero) y) :
    Precedes (const zero) (mul x y) :=
  h.elim fun n hn => g.elim fun m hm =>
    let k := Nat.max n m
    have a : Lt zero (x k).lower :=
      FiniteRatio.lt_of_lt_of_le hn (hx n k (Nat.le_max_left n m)).left
    have b : Lt zero (y k).lower :=
      FiniteRatio.lt_of_lt_of_le hm (hy m k (Nat.le_max_right n m)).left
    ⟨k, FiniteRatio.lt_of_lt_of_le (FiniteRatio.mul_pos a b) (le_mul_lower (fun _ _ hp hq =>
      have hp' := ((mem_iff_of_ordered (ox k)).mp hp).left
      have hq' := ((mem_iff_of_ordered (oy k)).mp hq).left
      FiniteRatio.mul_le_mul hp' hq' (FiniteRatio.le_of_lt b)
        (FiniteRatio.le_trans (FiniteRatio.le_of_lt a) hp')))⟩

/-- Multiplication by a nonnegative rational number keeps the order. -/
theorem AtMost.scale {c : FiniteRatio} (hc : Le zero c) (h : AtMost x y) :
    AtMost (mul (const c) x) (mul (const c) y) := fun n =>
  have pick (I : RatioInterval) {p : FiniteRatio} (hp : Mem p I) :
      Mem (c.mul p) ((point c).mul I) :=
    mem_mul (mem_point_iff.mpr (equivalent_refl c)) hp
  have left := ((mem_iff_of_ordered (ordered_mul (point c) (x n))).mp
    (pick (x n) (And.intro (FiniteRatio.min_le_left _ _) (FiniteRatio.le_max_left _ _)))).left
  have right := ((mem_iff_of_ordered (ordered_mul (point c) (y n))).mp
    (pick (y n) (And.intro (FiniteRatio.min_le_right _ _) (FiniteRatio.le_max_right _ _)))).right
  FiniteRatio.le_trans left (FiniteRatio.le_trans (FiniteRatio.mul_le_mul_of_nonneg_left hc (h n))
    right)

/-- If `x < y`, then `y - x` is positive. -/
theorem Precedes.sub_pos (h : Precedes x y) : Precedes (const zero) (add y (neg x)) :=
  h.elim fun k hk => ⟨k, FiniteRatio.sub_pos_iff.mpr hk⟩

/-- If `0 < y - x`, then `x < y`. -/
theorem Precedes.of_sub_pos (h : Precedes (const zero) (add y (neg x))) : Precedes x y :=
  h.elim fun k hk => ⟨k, FiniteRatio.sub_pos_iff.mp hk⟩

/-- Adding the same number on the left keeps the strict order. -/
theorem Precedes.add_left (cu : Convergent u) (cx : Convergent x) (cy : Convergent y)
    (h : Precedes x y) : Precedes (add u x) (add u y) :=
  h.elim fun j hj =>
    precedes_of_gap_of_convergent (cu.add cx) (cu.add cy) (FiniteRatio.sub_pos_iff.mpr hj) fun k =>
      FiniteRatio.le_trans (FiniteRatio.le_of_equivalent (rationalRingLaws.add_assoc _ _ _))
        (FiniteRatio.add_le_add (cu.ordered k) (FiniteRatio.le_trans (FiniteRatio.add_le_add_right
          ((AtMost.refl cx.ordered).levels cx.nested cx.nested k j) _)
          (FiniteRatio.le_trans (FiniteRatio.le_of_equivalent
            (equivalent_trans (rationalRingLaws.add_comm _ _) (FiniteRatio.sub_add_cancel _ _)))
            ((AtMost.refl cy.ordered).levels cy.nested cy.nested j k))))

/-- Negation reverses the strict order. -/
theorem Precedes.neg (h : Precedes x y) : Precedes (neg y) (neg x) :=
  h.elim fun k hk => ⟨k, FiniteRatio.neg_lt_neg hk⟩

/-- If `x < y`, then every number `v` satisfies `x < v` or `v < y`. The choice is made by comparing
two rational endpoints. -/
theorem Precedes.compare (hx : Nested x) (hy : Nested y) (cv : Convergent v) (h : Precedes x y) :
    Or (Precedes x v) (Precedes v y) :=
  h.elim fun k hk =>
    let a := (x k).upper
    let b := (y k).lower
    have gap : Lt zero (b.sub a) := FiniteRatio.sub_pos_iff.mpr hk
    (cv.shrinks (b.sub a).half (FiniteRatio.half_pos gap)).elim fun m hm =>
      (FiniteRatio.lt_or_le a (v m).lower).elim
        (fun l => Or.inl (precedes_of_levels hx cv.nested l))
        (fun l => Or.inr (precedes_of_levels cv.nested hy
          (FiniteRatio.lt_of_le_of_lt
            (FiniteRatio.le_trans (FiniteRatio.sub_le_iff_le_add.mp hm)
              (FiniteRatio.add_le_add_right l _))
            (FiniteRatio.lt_of_lt_of_le (FiniteRatio.lt_add_of_pos (FiniteRatio.half_pos gap) _)
              (FiniteRatio.le_of_equivalent (equivalent_trans
                (rationalRingLaws.add_assoc a (b.sub a).half (b.sub a).half)
                (equivalent_trans (FiniteRatio.add_congr (equivalent_refl a)
                  (FiniteRatio.half_add_half _)) (equivalent_trans (rationalRingLaws.add_comm _ _)
                    (FiniteRatio.sub_add_cancel b a)))))))))

/-- From `u < x` and `x ≤ y` follows `u < y`. -/
theorem Precedes.trans_atMost (cu : Convergent u) (hx : Nested x) (cy : Convergent y)
    (h : Precedes u x) (g : AtMost x y) : Precedes u y :=
  h.elim fun j hj =>
    precedes_of_gap_of_convergent cu cy (FiniteRatio.sub_pos_iff.mpr hj) fun k =>
      FiniteRatio.le_trans (FiniteRatio.add_le_add_right
        ((AtMost.refl cu.ordered).levels cu.nested cu.nested k j) _)
        (FiniteRatio.le_trans (FiniteRatio.le_of_equivalent
          (equivalent_trans (rationalRingLaws.add_comm _ _) (FiniteRatio.sub_add_cancel _ _)))
          (g.levels hx cy.nested j k))

/-- From `x ≤ y` and `y < v` follows `x < v`. -/
theorem AtMost.trans_precedes (cx : Convergent x) (hy : Nested y) (cv : Convergent v)
    (h : AtMost x y) (g : Precedes y v) : Precedes x v :=
  g.elim fun j hj =>
    precedes_of_gap_of_convergent cx cv (FiniteRatio.sub_pos_iff.mpr hj) fun k =>
      FiniteRatio.le_trans (FiniteRatio.add_le_add_right (h.levels cx.nested hy k j) _)
        (FiniteRatio.le_trans (FiniteRatio.le_of_equivalent
          (equivalent_trans (rationalRingLaws.add_comm _ _) (FiniteRatio.sub_add_cancel _ _)))
          ((AtMost.refl cv.ordered).levels cv.nested cv.nested j k))

end Omega.RatioInterval.Sequence
