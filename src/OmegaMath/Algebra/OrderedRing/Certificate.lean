/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.OrderedRing.Instances
public import OmegaMath.Algebra.OrderedRing.IntCast
public import OmegaMath.Algebra.QuadraticExt.Polynomial

/-!
Omega original.

Signs of polynomial expressions in an ordered commutative ring. A sign known for sums and products
of given expressions passes to every expression with the same expanded polynomial.
-/

noncomputable section

@[expose] public section

namespace Omega.Polynomial

/-- Polynomial expressions with their formal operations. A formula written for any commutative ring
becomes an expression here, and its value unfolds to the formula in the ring. -/
def exprRing : CommRingOps Expr Eq where
  constant := fun k => Bool.rec (motive := fun _ => Expr) Expr.zero Expr.one k
  add := Expr.add
  mul := Expr.mul
  neg := Expr.neg

/-- The expression four. -/
def Expr.four : Expr := Expr.two.add Expr.two

end Omega.Polynomial

namespace Omega.OrderedRingOps

open Omega.Polynomial (Expr Variables balance e0 e1)

variable {A : Type} {relation : A → A → Prop} (o : OrderedRingOps A relation) (vars : Variables A)

/-- The value of a polynomial expression is nonnegative. -/
def NonnegAt (e : Expr) : Prop := o.le o.ring.zero (Polynomial.eval o.ring vars e)

/-- The value of a polynomial expression is positive. -/
def PosAt (e : Expr) : Prop := o.lt o.ring.zero (Polynomial.eval o.ring vars e)

/-- The value of a polynomial expression is zero. -/
def ZeroAt (e : Expr) : Prop := o.ring.eqv (Polynomial.eval o.ring vars e) o.ring.zero

namespace Laws

variable {o} {vars} (law : o.Laws)
include law

/-- Expressions with the same expanded polynomial have related values. -/
theorem eval_eqv (a b : Expr) (h : Eq (balance a b) (balance b a)) :
    o.ring.eqv (Polynomial.eval o.ring vars a) (Polynomial.eval o.ring vars b) :=
  Polynomial.prove o.ring law.ring vars a b h

/-- Nonnegativity passes to expressions with the same expanded polynomial. -/
theorem nonnegAt_of {a b : Expr} (p : o.NonnegAt vars a)
    (h : Eq (balance a b) (balance b a)) : o.NonnegAt vars b :=
  law.le_congr (law.ring.refl _) (law.eval_eqv a b h) p

/-- Positivity passes to expressions with the same expanded polynomial. -/
theorem posAt_of {a b : Expr} (p : o.PosAt vars a)
    (h : Eq (balance a b) (balance b a)) : o.PosAt vars b :=
  law.lt_congr (law.ring.refl _) (law.eval_eqv a b h) p

/-- Vanishing passes to expressions with the same expanded polynomial. -/
theorem zeroAt_of {a b : Expr} (p : o.ZeroAt vars a)
    (h : Eq (balance a b) (balance b a)) : o.ZeroAt vars b :=
  law.ring.trans (law.ring.symm (law.eval_eqv a b h)) p

/-- The sum of nonnegative values is nonnegative. -/
theorem nonnegAt_add {a b : Expr} (p : o.NonnegAt vars a) (q : o.NonnegAt vars b) :
    o.NonnegAt vars (a.add b) := law.add_nonneg p q

/-- The product of nonnegative values is nonnegative. -/
theorem nonnegAt_mul {a b : Expr} (p : o.NonnegAt vars a) (q : o.NonnegAt vars b) :
    o.NonnegAt vars (a.mul b) := law.mul_nonneg p q

/-- Squares are nonnegative. -/
theorem nonnegAt_square (a : Expr) : o.NonnegAt vars a.square := law.square_nonneg _

/-- One is positive. -/
theorem posAt_one : o.PosAt vars Expr.one := law.zero_lt_one

/-- Positive values are nonnegative. -/
theorem nonnegAt_of_pos {a : Expr} (p : o.PosAt vars a) : o.NonnegAt vars a := law.le_of_lt p

/-- The product of positive values is positive. -/
theorem posAt_mul {a b : Expr} (p : o.PosAt vars a) (q : o.PosAt vars b) :
    o.PosAt vars (a.mul b) := law.mul_pos p q

/-- The sum of a positive and a nonnegative value is positive. -/
theorem posAt_add {a b : Expr} (p : o.PosAt vars a) (q : o.NonnegAt vars b) :
    o.PosAt vars (a.add b) :=
  law.lt_of_lt_of_le p (law.le_congr (law.ring.add_zero _) (law.ring.refl _)
    (law.add_le_add_left q _))

/-- Two is positive. -/
theorem posAt_two : o.PosAt vars Expr.two :=
  law.posAt_add law.posAt_one (law.nonnegAt_of_pos law.posAt_one)

/-- Four is positive. -/
theorem posAt_four : o.PosAt vars Expr.four :=
  law.posAt_add law.posAt_two (law.nonnegAt_of_pos law.posAt_two)

/-- A positive factor may be cancelled from a nonnegative product. -/
theorem nonnegAt_cancel {a b : Expr} (p : o.PosAt vars a) (q : o.NonnegAt vars (a.mul b)) :
    o.NonnegAt vars b := law.nonneg_of_mul_nonneg p q

/-- A vanishing value is nonnegative. -/
theorem nonnegAt_of_zero {a : Expr} (p : o.ZeroAt vars a) : o.NonnegAt vars a :=
  law.le_of_eqv (law.ring.symm p)

/-- A multiple of a vanishing value vanishes. -/
theorem zeroAt_mul {a : Expr} (p : o.ZeroAt vars a) (b : Expr) : o.ZeroAt vars (a.mul b) :=
  law.ring.trans (law.ring.mul_congr p (law.ring.refl _)) (law.ring.zero_mul _)

/-- The sum of vanishing values vanishes. -/
theorem zeroAt_add {a b : Expr} (p : o.ZeroAt vars a) (q : o.ZeroAt vars b) :
    o.ZeroAt vars (a.add b) := law.ring.trans (law.ring.add_congr p q) (law.ring.add_zero _)

/-- A value and its negative that are both nonnegative vanish. -/
theorem zeroAt_of_nonneg {a : Expr} (p : o.NonnegAt vars a) (q : o.NonnegAt vars a.neg) :
    o.ZeroAt vars a :=
  law.le_antisymm (law.le_congr (law.ring.neg_neg _) law.ring.neg_zero (law.neg_le_neg q)) p

/-- A positive factor may be cancelled from a vanishing product. -/
theorem zeroAt_cancel {a b : Expr} (p : o.PosAt vars a) (q : o.ZeroAt vars (a.mul b)) :
    o.ZeroAt vars b :=
  let R := law.ring
  law.zeroAt_of_nonneg (law.nonnegAt_cancel p (law.nonnegAt_of_zero q))
    (law.nonnegAt_cancel (a := a) (b := b.neg) p (law.nonnegAt_of_zero
      (R.trans (R.mul_neg _ _) (R.trans (R.neg_congr q) R.neg_zero))))

/-- A value that is not positive has a nonnegative negative. -/
theorem posAt_or_nonnegAt_neg (a : Expr) : Or (o.PosAt vars a) (o.NonnegAt vars a.neg) :=
  (law.lt_or_le _ _).elim Or.inl (fun h => Or.inr (law.neg_nonneg h))

/-- Of a value and its negative, one is nonnegative. -/
theorem nonnegAt_or_neg (a : Expr) : Or (o.NonnegAt vars a) (o.NonnegAt vars a.neg) :=
  (law.le_total _ _).elim Or.inl (fun h => Or.inr (law.neg_nonneg h))

/-- A value cannot be positive while its negative is nonnegative. -/
theorem posAt_absurd {a : Expr} (p : o.PosAt vars a) (q : o.NonnegAt vars a.neg) : False :=
  p (law.le_congr (law.ring.neg_neg _) law.ring.neg_zero (law.neg_le_neg q))

/-- A bound gives a nonnegative difference. -/
theorem nonnegAt_sub {a b : Expr}
    (h : o.le (Polynomial.eval o.ring vars a) (Polynomial.eval o.ring vars b)) :
    o.NonnegAt vars (b.sub a) := law.sub_nonneg_iff.mpr h

/-- A nonnegative difference gives a bound. -/
theorem le_of_nonnegAt {a b : Expr} (h : o.NonnegAt vars (b.sub a)) :
    o.le (Polynomial.eval o.ring vars a) (Polynomial.eval o.ring vars b) :=
  law.sub_nonneg_iff.mp h

/-- Related values have a vanishing difference. -/
theorem zeroAt_sub {a b : Expr}
    (h : o.ring.eqv (Polynomial.eval o.ring vars a) (Polynomial.eval o.ring vars b)) :
    o.ZeroAt vars (a.sub b) :=
  law.ring.trans (law.ring.add_congr h (law.ring.refl _)) (law.ring.add_neg _)

/-- A vanishing difference relates the two values. -/
theorem eqv_of_zeroAt {a b : Expr} (h : o.ZeroAt vars (a.sub b)) :
    o.ring.eqv (Polynomial.eval o.ring vars a) (Polynomial.eval o.ring vars b) :=
  let R := law.ring
  R.trans (R.symm (R.neg_neg _)) (R.trans
    (R.neg_congr (R.symm (R.eq_neg_of_add_eq_zero h))) (R.neg_neg _))

/-- The image of the value of an integer polynomial expression is the value at the images. -/
theorem eval_intCast (ints : Variables Int) (e : Expr) :
    o.ring.eqv (o.ring.intCast (Polynomial.eval intRing ints e))
      (Polynomial.eval o.ring (fun i => o.ring.intCast (ints i)) e) :=
  let R := law.ring
  Expr.rec (motive := fun e => o.ring.eqv (o.ring.intCast (Polynomial.eval intRing ints e))
      (Polynomial.eval o.ring (fun i => o.ring.intCast (ints i)) e))
    (R.refl o.ring.zero) R.intCast_one (fun i => R.refl (o.ring.intCast (ints i)))
    (fun _ _ ha hb => R.trans (R.intCast_add _ _) (R.add_congr ha hb))
    (fun _ ha => R.trans (R.intCast_neg _) (R.neg_congr ha))
    (fun _ _ ha hb => R.trans (R.intCast_mul _ _) (R.mul_congr ha hb)) e

/-- A nonnegative integer value of a polynomial expression stays nonnegative at the images. -/
theorem nonnegAt_intCast {ints : Variables Int} {e : Expr}
    (h : intOrdered.NonnegAt ints e) : o.NonnegAt (fun i => o.ring.intCast (ints i)) e :=
  law.le_congr (law.ring.refl _) (law.eval_intCast ints e) (law.intCast_nonneg_iff.mpr h)

/-- A nonnegative factor may be cancelled from a positive product. -/
theorem posAt_cancel {a b : Expr} (p : o.NonnegAt vars a) (q : o.PosAt vars (a.mul b)) :
    o.PosAt vars b :=
  (law.posAt_or_nonnegAt_neg b).elim (fun h => h) (fun h => False.elim (law.posAt_absurd q
    (law.le_congr (law.ring.refl _) (law.ring.mul_neg _ _) (law.mul_nonneg p h))))

/-- A strict bound gives a positive difference. -/
theorem posAt_sub {a b : Expr}
    (h : o.lt (Polynomial.eval o.ring vars a) (Polynomial.eval o.ring vars b)) :
    o.PosAt vars (b.sub a) :=
  let R := law.ring
  fun k => h (law.sub_nonneg_iff.mp (law.le_congr (R.refl _)
    (R.trans (R.neg_add _ _) (R.trans (R.add_congr (R.refl _) (R.neg_neg _)) (R.add_comm _ _)))
    (law.neg_nonneg k)))

/-- Squaring preserves bounds between nonnegative elements. -/
theorem square_le_square {a b : A} (ha : o.le o.ring.zero a) (h : o.le a b) :
    o.le (o.ring.square a) (o.ring.square b) :=
  let pair := Variables.cons a (.cons b (.nil o.ring))
  have low : o.NonnegAt pair e0 := ha
  have gap : o.NonnegAt pair (e1.sub e0) := law.sub_nonneg_iff.mpr h
  law.le_of_nonnegAt (vars := pair) (a := e0.square) (b := e1.square)
    (law.nonnegAt_of (law.nonnegAt_mul gap (law.nonnegAt_add gap (law.nonnegAt_add low low)))
      Omega.rfl)

/-- A bound between squares gives the bound between the elements when the larger one is
nonnegative. -/
theorem le_of_square_le_square {a b : A} (hb : o.le o.ring.zero b)
    (h : o.le (o.ring.square a) (o.ring.square b)) : o.le a b :=
  let pair := Variables.cons a (.cons b (.nil o.ring))
  have low : o.NonnegAt pair e1 := hb
  (law.lt_or_le b a).elim
    (fun g =>
      have gap : o.PosAt pair (e0.sub e1) := law.posAt_sub (vars := pair) (a := e1) (b := e0) g
      have strict : o.PosAt pair (e0.square.sub e1.square) := law.posAt_of
        (law.posAt_mul gap (law.posAt_add gap (law.nonnegAt_add low low))) Omega.rfl
      have other : o.NonnegAt pair (e1.square.sub e0.square) := law.sub_nonneg_iff.mpr h
      False.elim (law.posAt_absurd strict (law.nonnegAt_of other Omega.rfl)))
    (fun g => g)

end Laws

end Omega.OrderedRingOps
