/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.BigOperators.RangeBilinear
public import OmegaMath.Algebra.QuadraticExt.Polynomial

/-!
Omega original.

Cyclic finite matrix traces and the exact remainder in the first variation of
the trace of a cube. Matrix entries are read only in the leading square of side
`n`, including the empty square. The coefficient ring may carry a congruence.
-/

noncomputable section
@[expose] public section

namespace Omega.Matrix.CubicTrace

variable {A : Type} {rel : A → A → Prop} (r : CommRingOps A rel) (law : r.Laws)
include law

/-- Sum of the first `n` ring elements of a sequence. -/
abbrev rangeSum (f : Nat → A) (n : Nat) := sumRange r.zero r.add f n

/-- Interchange the two finite sums over a rectangle. -/
theorem sum_swap (f : Nat → Nat → A) (n m : Nat) :
    r.eqv (rangeSum r (fun i => rangeSum r (f i) m) n)
      (rangeSum r (fun j => rangeSum r (fun i => f i j) n) m) :=
  Nat.rec (motive := fun n =>
    r.eqv (rangeSum r (fun i => rangeSum r (f i) m) n)
      (rangeSum r (fun j => rangeSum r (fun i => f i j) n) m))
    (law.symm (RangeBilinear.sum_zero r law m))
    (fun i ih => law.trans (law.add_congr ih (law.refl (rangeSum r (f i) m)))
      (law.symm (RangeRing.sum_add r law (fun j => rangeSum r (fun k => f k j) i) (f i) m))) n

/-- Sum of a scalar function over the cube of side `n`. -/
abbrev fold3 (n : Nat) (f : Nat → Nat → Nat → A) :=
  rangeSum r (fun i => rangeSum r (fun j => rangeSum r (f i j) n) n) n

private theorem fold3_congr (n : Nat) (f g : Nat → Nat → Nat → A)
    (h : ∀ i j k, r.eqv (f i j k) (g i j k)) : r.eqv (fold3 r n f) (fold3 r n g) :=
  RangeRing.sum_congr r law _ _ (fun i =>
    RangeRing.sum_congr r law _ _ (fun j => RangeRing.sum_congr r law _ _ (h i j) n) n) n

/-- Coordinate formula for the trace of the ordered product of three matrices. -/
def trace3 (n : Nat) (x y z : Nat → Nat → A) : A :=
  fold3 r n (fun i j k => r.mul (r.mul (x i j) (y j k)) (z k i))

/-- Rotating a matrix word by one factor preserves its trace. -/
theorem cyclic (n : Nat) (x y z : Nat → Nat → A) :
    r.eqv (trace3 r n x y z) (trace3 r n y z x) :=
  let f := fun i j k => r.mul (r.mul (y j k) (z k i)) (x i j)
  law.trans (fold3_congr r law n _ f (fun i j k =>
    law.trans (law.mul_assoc (x i j) (y j k) (z k i))
      (law.mul_comm (x i j) (r.mul (y j k) (z k i)))))
    (law.trans (sum_swap r law (fun i j => rangeSum r (f i j) n) n n)
      (RangeRing.sum_congr r law _ _ (fun j => sum_swap r law (fun i k => f i j k) n n) n))

/-- Entrywise matrix addition. -/
abbrev plus (x y : Nat → Nat → A) := fun i j => r.add (x i j) (y i j)
/-- Entrywise matrix subtraction. -/
abbrev minus (x y : Nat → Nat → A) := fun i j => r.sub (x i j) (y i j)

/-- Additivity in the first factor. Rotating gives the other two factors. -/
theorem add_first (n : Nat) (a b y z : Nat → Nat → A) :
    r.eqv (trace3 r n (plus r a b) y z) (r.add (trace3 r n a y z) (trace3 r n b y z)) :=
  let f := fun i j k => r.mul (r.mul (a i j) (y j k)) (z k i)
  let g := fun i j k => r.mul (r.mul (b i j) (y j k)) (z k i)
  law.trans (fold3_congr r law n _ (fun i j k => r.add (f i j k) (g i j k)) (fun i j k =>
    law.trans (law.mul_congr (law.add_mul (a i j) (b i j) (y j k)) (law.refl (z k i)))
      (law.add_mul (r.mul (a i j) (y j k)) (r.mul (b i j) (y j k)) (z k i))))
    (law.trans (RangeRing.sum_congr r law _ _ (fun i =>
      RangeBilinear.sum_sum_add r law (f i) (g i) n n) n)
      (RangeRing.sum_add r law _ _ n))

/-- Scaling the first matrix scales the trace. Together with additivity and
cyclic invariance this gives linearity in each matrix. -/
theorem scale_first (n : Nat) (s : A) (x y z : Nat → Nat → A) :
    r.eqv (trace3 r n (fun i j => r.mul s (x i j)) y z) (r.mul s (trace3 r n x y z)) :=
  let f := fun i j k => r.mul (r.mul (x i j) (y j k)) (z k i)
  law.trans (fold3_congr r law n _ (fun i j k => r.mul s (f i j k)) (fun i j k =>
    law.trans (law.mul_congr (law.mul_assoc s (x i j) (y j k)) (law.refl (z k i)))
      (law.mul_assoc s (r.mul (x i j) (y j k)) (z k i))))
    (law.trans (RangeRing.sum_congr r law _ _ (fun i =>
      RangeBilinear.sum_sum_scale r law s (f i) n n) n)
      (RangeBilinear.sum_mul_left r law s _ n))

private theorem mul_sub_right (s a b : A) :
    r.eqv (r.mul s (r.sub a b)) (r.sub (r.mul s a) (r.mul s b)) :=
  law.trans (law.mul_add s a (r.neg b)) (law.add_congr (law.refl (r.mul s a)) (law.mul_neg s b))

/-- Subtracting two matrices in the last factor subtracts their traces. -/
theorem sub_last (n : Nat) (x y a b : Nat → Nat → A) :
    r.eqv (trace3 r n x y (minus r a b)) (r.sub (trace3 r n x y a) (trace3 r n x y b)) :=
  let f := fun i j k => r.mul (r.mul (x i j) (y j k)) (a k i)
  let g := fun i j k => r.mul (r.mul (x i j) (y j k)) (b k i)
  law.trans (fold3_congr r law n _ (fun i j k => r.sub (f i j k) (g i j k)) (fun i j k =>
    mul_sub_right r law (r.mul (x i j) (y j k)) (a k i) (b k i)))
    (law.trans (RangeRing.sum_congr r law _ _ (fun i =>
      RangeBilinear.sum_sum_sub r law (f i) (g i) n n) n)
      (RangeRing.sum_sub r law _ _ n))

private theorem sub_middle (n : Nat) (x a b z : Nat → Nat → A) :
    r.eqv (trace3 r n x (minus r a b) z) (r.sub (trace3 r n x a z) (trace3 r n x b z)) :=
  law.trans (law.symm (cyclic r law n z x (minus r a b)))
    (law.trans (sub_last r law n z x a b)
      (law.sub_congr (cyclic r law n z x a) (cyclic r law n z x b)))

private theorem two_differences (n : Nat) (w x y : Nat → Nat → A) :
    r.eqv (trace3 r n w (minus r y x) (minus r y x))
      (r.sub (r.sub (trace3 r n w y y) (trace3 r n w y x))
        (r.sub (trace3 r n w x y) (trace3 r n w x x))) :=
  law.trans (sub_middle r law n w y x (minus r y x))
    (law.sub_congr (sub_last r law n w y y x) (sub_last r law n w x y x))

/-- Three additive copies, over a ring of any characteristic. -/
abbrev triple (a : A) := r.add a (r.add a a)

/-- The exact cubic trace remainder
`tr(Y³) − tr(X³) − 3 tr(X² D) = tr(D (Y + 2X) D)`, where `D = Y − X`.
No division, order or matrix commutativity is required. -/
theorem remainder (n : Nat) (x y : Nat → Nat → A) :
    r.eqv (r.sub (r.sub (trace3 r n y y y) (trace3 r n x x x))
      (triple r (trace3 r n x x (minus r y x))))
      (trace3 r n (minus r y x) (plus r y (plus r x x)) (minus r y x)) :=
  let t := trace3 r n
  let d := minus r y x
  let u := t x x x
  let v := t x x y
  let w := t y y x
  let z := t y y y
  have hv₁ := cyclic r law n y x x
  have hv₂ := law.symm (cyclic r law n x x y)
  have hw₁ := cyclic r law n x y y
  have hw₂ := law.symm (cyclic r law n y y x)
  have hx : r.eqv (t x d d) (r.sub (r.sub w v) (r.sub v u)) :=
    law.trans (two_differences r law n x x y)
      (law.sub_congr (law.sub_congr hw₁ hv₂) (law.refl (r.sub v u)))
  have hy : r.eqv (t y d d) (r.sub (r.sub z w) (r.sub w v)) :=
    law.trans (two_differences r law n y x y)
      (law.sub_congr (law.refl (r.sub z w)) (law.sub_congr hw₂ hv₁))
  have hlin := sub_last r law n x x y x
  have hleft := law.sub_congr (law.refl (r.sub z u)) (law.add_congr hlin (law.add_congr hlin hlin))
  have hright := law.trans (cyclic r law n d (plus r y (plus r x x)) d)
    (law.trans (add_first r law n y (plus r x x) d d)
      (law.add_congr hy (law.trans (add_first r law n x x d d) (law.add_congr hx hx))))
  let vars := Polynomial.Variables.cons u (.cons v (.cons w (.cons z (Polynomial.Variables.nil r))))
  let p := Polynomial.e0
  let q := Polynomial.e1
  let s := Polynomial.e2
  let h := Polynomial.e3
  let first := q.sub p
  let mixedX := (s.sub q).sub (q.sub p)
  let mixedY := (h.sub s).sub (s.sub q)
  law.trans hleft (law.trans (Polynomial.prove r law vars
    ((h.sub p).sub (first.add (first.add first)))
    (mixedY.add (mixedX.add mixedX)) Omega.rfl) (law.symm hright))

end Omega.Matrix.CubicTrace
