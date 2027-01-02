/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Ring.Comaximal
public import OmegaMath.Arithmetic.RatioInterval.Sequence.Order
public import OmegaMath.Arithmetic.RatioInterval.Sequence.Ring
import OmegaInit.Data.Nat.Basic

/-!
Omega original.

The order of the real numbers that are given by nested intervals. `AtMost x y` is the order of the
two sequences of intervals. It respects sums and products with numbers that are at least zero. Every
square is at least zero, and only zero has the square zero. If a sum of numbers that are at least
zero is zero, then every term is zero. The strict order `Precedes` is transitive with `AtMost`, and
the difference of two numbers in strict order is invertible.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioInterval.Sequence.RealNumber

open FiniteRatio (Le Lt zero)
open Polynomial (prove e0 e1 e2)

/-! ### The weak order -/

/-- The real number `x` is at most `y`: at every level the lower endpoint of `x` is at most the
upper endpoint of `y`. -/
def AtMost (x y : RealNumber) : Prop := Sequence.AtMost x.val y.val

/-- Two real numbers are equal if and only if each one is at most the other. -/
theorem equal_iff_atMost {x y : RealNumber} : Iff (Equal x y) (And (AtMost x y) (AtMost y x)) :=
  overlap_iff_atMost

/-- Equal real numbers are at most each other. -/
theorem atMost_of_equal {x y : RealNumber} (h : Equal x y) : AtMost x y :=
  Sequence.AtMost.of_overlap h

/-- A number is at most itself. -/
theorem atMost_refl (x : RealNumber) : AtMost x x := x.property.ordered

/-- The weak order is transitive. -/
theorem atMost_trans {x y z : RealNumber} (h : AtMost x y) (g : AtMost y z) : AtMost x z :=
  Sequence.AtMost.trans x.property.nested y.property.convergent z.property.nested h g

/-- The weak order respects equality. -/
theorem atMost_congr {x x' y y' : RealNumber} (ex : Equal x x') (ey : Equal y y')
    (h : AtMost x y) : AtMost x' y' :=
  atMost_trans (atMost_of_equal (ringLaws.symm ex)) (atMost_trans h (atMost_of_equal ey))

/-- Inequalities can be added. -/
theorem atMost_add {x y u v : RealNumber} (h : AtMost x y) (g : AtMost u v) :
    AtMost (ring.add x u) (ring.add y v) := fun k => FiniteRatio.add_le_add (h k.succ) (g k.succ)

/-- A number is at most another one if and only if the difference is at least zero. -/
theorem atMost_iff_sub {x y : RealNumber} : Iff (AtMost x y) (AtMost ring.zero (ring.sub y x)) :=
  Iff.intro
    (fun h => atMost_congr (ringLaws.add_neg x) (ringLaws.refl _)
      (atMost_add h (atMost_refl (ring.neg x))))
    (fun h => atMost_congr (ringLaws.zero_add x)
      (prove ring ringLaws (.cons x (.cons y (.nil ring))) ((e1.sub e0).add e0) e1 rfl)
      (atMost_add h (atMost_refl x)))

/-- For ratios the weak order is the order of ratios. -/
theorem atMost_ofRatio_iff {a b : FiniteRatio} : Iff (AtMost (ofRatio a) (ofRatio b)) (Le a b) :=
  atMost_const_iff

/-- An inequality compares the intervals of any two levels. -/
theorem AtMost.levels {x y : RealNumber} (h : AtMost x y) (j k : Nat) :
    Le (x.val j).lower (y.val k).upper :=
  Sequence.AtMost.levels x.property.nested y.property.nested h j k

/-- A number is at most the upper endpoint of each of its intervals. -/
theorem atMost_upper (x : RealNumber) (k : Nat) : AtMost x (ofRatio (x.val k).upper) :=
  fun j => (atMost_refl x).levels j k

/-- A number is at least the lower endpoint of each of its intervals. -/
theorem lower_atMost (x : RealNumber) (k : Nat) : AtMost (ofRatio (x.val k).lower) x :=
  fun j => (atMost_refl x).levels k j

/-- A number that is approximated by ratios that are at least zero is at least zero. -/
theorem atMost_zero_of_approximates {x : RealNumber} {s : Nat → FiniteRatio}
    (h : Approximates s x.val) (nn : ∀ n, Le zero (s n)) : AtMost ring.zero x := fun k =>
  (h k).elim (fun N hN => FiniteRatio.le_trans (nn N) (hN N (Nat.le_refl N)).right)

/-! ### Products and squares -/

/-- The product of two numbers that are at least zero is at least zero. -/
theorem atMost_zero_mul {x y : RealNumber} (hx : AtMost ring.zero x) (hy : AtMost ring.zero y) :
    AtMost ring.zero (ring.mul x y) := fun _ =>
  FiniteRatio.le_trans (FiniteRatio.mul_nonneg (hx _) (hy _))
    (RatioInterval.corners_le_mul_upper _ _).right.right

/-- A square is at least zero. -/
theorem atMost_zero_square (x : RealNumber) : AtMost ring.zero (ring.mul x x) :=
  fun _ => square_nonneg x.val _

/-- An inequality can be multiplied by a number that is at least zero. -/
theorem atMost_mul_left {a x y : RealNumber} (ha : AtMost ring.zero a) (h : AtMost x y) :
    AtMost (ring.mul a x) (ring.mul a y) :=
  atMost_iff_sub.mpr (atMost_congr (ringLaws.refl _)
    (prove ring ringLaws (.cons a (.cons x (.cons y (.nil ring)))) (e0.mul (e2.sub e1))
      ((e0.mul e2).sub (e0.mul e1)) rfl) (atMost_zero_mul ha (atMost_iff_sub.mp h)))

/-- An inequality can be multiplied by a number that is at least zero. -/
theorem atMost_mul_right {a x y : RealNumber} (ha : AtMost ring.zero a) (h : AtMost x y) :
    AtMost (ring.mul x a) (ring.mul y a) :=
  atMost_congr (ringLaws.mul_comm a x) (ringLaws.mul_comm a y) (atMost_mul_left ha h)

/-! ### The strict order -/

/-- The strict order implies the weak order. -/
theorem atMost_of_precedes {x y : RealNumber} (h : Precedes x.val y.val) : AtMost x y :=
  h.atMost x.property.ordered x.property.nested y.property.ordered y.property.nested

/-- A strict inequality followed by a weak one is strict. -/
theorem precedes_of_precedes_of_atMost {x y z : RealNumber} (h : Precedes x.val y.val)
    (g : AtMost y z) : Precedes x.val z.val :=
  h.trans_atMost x.property.convergent y.property.nested z.property.convergent g

/-- A weak inequality followed by a strict one is strict. -/
theorem precedes_of_atMost_of_precedes {x y z : RealNumber} (h : AtMost x y)
    (g : Precedes y.val z.val) : Precedes x.val z.val :=
  Sequence.AtMost.trans_precedes x.property.convergent y.property.nested z.property.convergent h g

/-- If `x` precedes `y`, then `y - x` is positive. -/
theorem precedes_zero_sub {x y : RealNumber} (h : Precedes x.val y.val) :
    Precedes ring.zero.val (ring.sub y x).val :=
  (h.later x.property.nested y.property.nested).elim (fun k hk =>
    ⟨k, FiniteRatio.sub_pos_iff.mpr (hk k.succ (Nat.le_succ k))⟩)

/-- If one real number precedes another one, then the difference is a unit. -/
theorem unit_of_precedes {x y : RealNumber} (h : Precedes x.val y.val) :
    ring.Divides (ring.sub x y) ring.one :=
  CommRingOps.Divides.sub_comm ringLaws ((precedes_zero_sub h).elim (fun k hk =>
    have away : RatioInterval.AvoidsZero ((ring.sub y x).val k) :=
      Or.inl ⟨hk, FiniteRatio.lt_of_lt_of_le hk ((ring.sub y x).property.ordered k)⟩
    ⟨(ring.sub y x).inv k away, ringLaws.symm (mul_inv (ring.sub y x) k away)⟩))

/-- The real numbers one and zero are different. -/
theorem one_ne_zero : Not (Equal ring.one ring.zero) := fun h =>
  have l : Precedes ring.zero.val ring.one.val := ⟨Nat.zero, FiniteRatio.zero_lt_one⟩
  l.not_overlap (ringLaws.symm h)

/-- The product of two positive numbers is positive. -/
theorem precedes_zero_mul {x y : RealNumber} (hx : Precedes ring.zero.val x.val)
    (hy : Precedes ring.zero.val y.val) : Precedes ring.zero.val (ring.mul x y).val :=
  hx.elim (fun j hj => hy.elim (fun k hk =>
    have pos : Lt zero ((x.val j).lower.mul (y.val k).lower) := FiniteRatio.mul_pos hj hk
    precedes_of_gap ring.zero.property (ring.mul x y).property pos
      (fun _ => FiniteRatio.le_trans (FiniteRatio.le_of_equivalent (rationalRingLaws.zero_add _))
        (FiniteRatio.le_trans (FiniteRatio.mul_le_mul ((atMost_refl x).levels j _)
            ((atMost_refl y).levels k _) (FiniteRatio.le_of_lt hk)
            (FiniteRatio.le_trans (FiniteRatio.le_of_lt hj) ((atMost_refl x).levels j _)))
          (RatioInterval.corners_le_mul_upper _ _).right.right))))

/-- If a product is positive, then the second factor is smaller or greater than zero. -/
theorem nonzero_of_precedes_zero_mul {x y : RealNumber}
    (h : Precedes ring.zero.val (ring.mul x y).val) :
    Or (Precedes y.val ring.zero.val) (Precedes ring.zero.val y.val) :=
  h.elim (fun k hk =>
    let I := x.val ((shift (magnitudeLevel y.val).succ) k)
    let t := (shift (magnitudeLevel x.val).succ) k
    let J := y.val t
    have corner := (RatioInterval.mul_lower_le_corners I J).left
    have low : Lt zero (I.lower.mul J.lower) := FiniteRatio.lt_of_lt_of_le hk corner.left
    have high : Lt zero (I.lower.mul J.upper) := FiniteRatio.lt_of_lt_of_le hk corner.right
    have clash : ∀ {a b : FiniteRatio}, Le a zero → Le zero b → Lt zero (a.mul b) → False :=
      fun ha hb l => FiniteRatio.lt_iff_not_le.mp l (FiniteRatio.le_trans
        (FiniteRatio.mul_le_mul_of_nonneg_right hb ha)
        (FiniteRatio.le_of_equivalent (FiniteRatio.zero_mul _)))
    (FiniteRatio.lt_or_le zero J.lower).elim (fun l => Or.inr ⟨t, l⟩) (fun jl =>
      (FiniteRatio.lt_or_le J.upper zero).elim (fun l => Or.inl ⟨t, l⟩) (fun ju =>
        (FiniteRatio.le_total zero I.lower).elim
          (fun il => False.elim (clash jl il (FiniteRatio.lt_congr (FiniteRatio.equivalent_refl _)
            (FiniteRatio.mul_comm _ _) low)))
          (fun il => False.elim (clash il ju high)))))

/-- The square of a number that is smaller or greater than zero is positive. -/
theorem precedes_zero_square {x : RealNumber}
    (h : Or (Precedes x.val ring.zero.val) (Precedes ring.zero.val x.val)) :
    Precedes ring.zero.val (ring.mul x x).val :=
  h.elim
    (fun p => have q := precedes_zero_sub p
      precedes_of_precedes_of_atMost (precedes_zero_mul q q) (atMost_of_equal (prove ring ringLaws
        (.cons x (.nil ring)) ((Polynomial.Expr.zero.sub e0).mul (Polynomial.Expr.zero.sub e0))
        (e0.mul e0) rfl)))
    (fun p => precedes_zero_mul p p)

/-- Only zero has the square zero. -/
theorem equal_zero_of_square {x : RealNumber} (h : Equal (ring.mul x x) ring.zero) :
    Equal x ring.zero :=
  have no := fun p => (precedes_zero_square (x := x) p).not_overlap (ringLaws.symm h)
  equal_iff_atMost.mpr ⟨atMost_iff_not_precedes.mpr (fun p => no (Or.inr p)),
    atMost_iff_not_precedes.mpr (fun p => no (Or.inl p))⟩

/-- If `x y = 1` and `x` is at least zero, then `y` is at least zero. -/
theorem atMost_zero_of_mul_eq_one {x y : RealNumber} (e : Equal (ring.mul x y) ring.one)
    (hx : AtMost ring.zero x) : AtMost ring.zero y :=
  atMost_congr (ringLaws.refl _) (ringLaws.trans
      (prove ring ringLaws (.cons x (.cons y (.nil ring))) (e0.mul (e1.mul e1))
        ((e0.mul e1).mul e1) rfl)
      (ringLaws.trans (ringLaws.mul_congr e (ringLaws.refl y)) (ringLaws.one_mul y)))
    (atMost_zero_mul hx (atMost_zero_square y))

/-- If `x y = 1` and `x` is at least zero, then `x` and `y` are positive. -/
theorem precedes_zero_of_mul_eq_one {x y : RealNumber} (e : Equal (ring.mul x y) ring.one)
    (hx : AtMost ring.zero x) :
    And (Precedes ring.zero.val x.val) (Precedes ring.zero.val y.val) :=
  have half {x y : RealNumber} (e : Equal (ring.mul x y) ring.one) (hy : AtMost ring.zero y) :
      Precedes ring.zero.val y.val :=
    have l : Precedes ring.zero.val ring.one.val := ⟨Nat.zero, FiniteRatio.zero_lt_one⟩
    (nonzero_of_precedes_zero_mul (precedes_of_precedes_of_atMost l
      (atMost_of_equal (ringLaws.symm e)))).elim
        (fun p => False.elim (atMost_iff_not_precedes.mp hy p)) (fun p => p)
  ⟨half (ringLaws.trans (ringLaws.mul_comm y x) e) hx, half e (atMost_zero_of_mul_eq_one e hx)⟩

/-! ### Sums -/

/-- A sum of numbers that are at least zero is at least zero. -/
theorem atMost_zero_sum {f : Nat → RealNumber} (n : Nat)
    (h : ∀ i, Nat.lt i n → AtMost ring.zero (f i)) :
    AtMost ring.zero (ring.toCommSemiringOps.sum f n) :=
  Nat.rec (motive := fun n => (∀ i, Nat.lt i n → AtMost ring.zero (f i)) →
      AtMost ring.zero (ring.toCommSemiringOps.sum f n)) (fun _ => atMost_refl _)
    (fun n ih h => atMost_congr (ringLaws.add_zero ring.zero) (ringLaws.refl _)
      (atMost_add (ih (fun i hi => h i (Nat.le.step hi))) (h n (Nat.lt_succ_self n)))) n h

/-- A term of a sum of numbers that are at least zero is at most the sum. -/
theorem atMost_sum {f : Nat → RealNumber} (n : Nat)
    (h : ∀ i, Nat.lt i n → AtMost ring.zero (f i)) {j : Nat} (hj : Nat.lt j n) :
    AtMost (f j) (ring.toCommSemiringOps.sum f n) :=
  Nat.rec (motive := fun n => (∀ i, Nat.lt i n → AtMost ring.zero (f i)) → Nat.lt j n →
      AtMost (f j) (ring.toCommSemiringOps.sum f n))
    (fun _ hj => False.elim (Nat.not_lt_zero j hj))
    (fun n ih h hj => (Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj)).elim
      (fun e => Eq.subst (motive := fun j => AtMost (f j) (ring.toCommSemiringOps.sum f n.succ))
        e.symm (atMost_congr (ringLaws.zero_add _) (ringLaws.refl _)
          (atMost_add (atMost_zero_sum n (fun i hi => h i (Nat.le.step hi))) (atMost_refl (f n)))))
      (fun l => atMost_congr (ringLaws.add_zero _) (ringLaws.refl _)
        (atMost_add (ih (fun i hi => h i (Nat.le.step hi)) l) (h n (Nat.lt_succ_self n))))) n h hj

/-- If a sum of numbers that are at least zero is zero, then every term is zero. -/
theorem equal_zero_of_sum {f : Nat → RealNumber} (n : Nat)
    (h : ∀ i, Nat.lt i n → AtMost ring.zero (f i))
    (e : Equal (ring.toCommSemiringOps.sum f n) ring.zero) {j : Nat} (hj : Nat.lt j n) :
    Equal (f j) ring.zero :=
  equal_iff_atMost.mpr ⟨atMost_congr (ringLaws.refl _) e (atMost_sum n h hj), h j hj⟩

/-- If a sum is positive, then one of its terms is positive. -/
theorem exists_precedes_of_sum {f : Nat → RealNumber} (n : Nat)
    (h : Precedes ring.zero.val (ring.toCommSemiringOps.sum f n).val) :
    Exists fun i => And (Nat.lt i n) (Precedes ring.zero.val (f i).val) :=
  Nat.rec (motive := fun n => Precedes ring.zero.val (ring.toCommSemiringOps.sum f n).val →
      Exists fun i => And (Nat.lt i n) (Precedes ring.zero.val (f i).val))
    (fun h => False.elim (not_precedes_self ring.zero.property.ordered h))
    (fun n ih h => h.elim (fun k hk =>
      let S := ring.toCommSemiringOps.sum f n
      (FiniteRatio.lt_or_le zero (S.val k.succ).lower).elim
        (fun l => (ih ⟨k.succ, l⟩).elim (fun i hi => ⟨i, Nat.le.step hi.left, hi.right⟩))
        (fun l => ⟨n, Nat.lt_succ_self n, k.succ, FiniteRatio.lt_of_lt_of_le hk
          (FiniteRatio.le_trans (FiniteRatio.add_le_add_right l _)
            (FiniteRatio.le_of_equivalent (rationalRingLaws.zero_add _)))⟩))) n h

end Omega.RatioInterval.Sequence.RealNumber
