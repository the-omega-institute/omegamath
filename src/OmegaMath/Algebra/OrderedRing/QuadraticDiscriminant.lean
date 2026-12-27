/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.OrderedRing.Certificate

/-!
Omega original.

Nonnegative binary quadratic forms and their discriminants.
-/

noncomputable section

@[expose] public section

namespace Omega.OrderedRingOps

open Omega.Polynomial

variable {A : Type} {relation : A → A → Prop} {o : OrderedRingOps A relation}

/-- The value `a x² + b x y + c y²` of a binary quadratic form. -/
def binaryForm (r : CommRingOps A relation) (a b c x y : A) : A :=
  r.add (r.add (r.mul a (r.square x)) (r.mul (r.mul b x) y)) (r.mul c (r.square y))

/-- The discriminant `b² - 4 a c` of a binary quadratic form. -/
def discriminant (r : CommRingOps A relation) (a b c : A) : A :=
  r.sub (r.square b) (r.mul (r.mul (r.add r.two r.two) a) c)

/-- In a linearly ordered commutative ring, a binary quadratic form with a positive leading
coefficient and a nonpositive discriminant is nonnegative everywhere.
The carrier `A` lies in `Type`, not in an arbitrary universe. -/
theorem nonneg_of_discrim_le_zero (law : o.Laws) {a b c : A} (ha : o.lt o.ring.zero a)
    (hd : o.le (discriminant o.ring a b c) o.ring.zero) (x y : A) :
    o.le o.ring.zero (binaryForm o.ring a b c x y) :=
  let vars := Variables.cons a (.cons b (.cons c (.cons x (.cons y (.nil o.ring)))))
  have pos : o.PosAt vars (Expr.four.mul e0) :=
    law.posAt_mul law.posAt_four ha
  have disc : o.NonnegAt vars (e1.square.sub ((Expr.four.mul e0).mul e2)).neg := law.neg_nonneg hd
  law.nonnegAt_cancel (vars := vars) pos
    (b := ((e0.mul e3.square).add ((e1.mul e3).mul e4)).add (e2.mul e4.square))
    (law.nonnegAt_of (law.nonnegAt_add
      (law.nonnegAt_square (((Expr.two.mul e0).mul e3).add (e1.mul e4)))
      (law.nonnegAt_mul disc (law.nonnegAt_square e4))) Omega.rfl)

/-- In a linearly ordered commutative ring, a binary quadratic form that is nonnegative everywhere
has a nonpositive discriminant. The carrier `A` lies in `Type`, not in an arbitrary universe. -/
theorem discrim_le_zero_of_nonneg (law : o.Laws) {a b c : A}
    (h : ∀ x y, o.le o.ring.zero (binaryForm o.ring a b c x y)) :
    o.le (discriminant o.ring a b c) o.ring.zero :=
  let vars := Variables.cons a (.cons b (.cons c (.nil o.ring)))
  let disc := e1.square.sub ((Expr.four.mul e0).mul e2)
  have test : ∀ x y : Expr, o.NonnegAt vars
      (((e0.mul x.square).add ((e1.mul x).mul y)).add (e2.mul y.square)) := fun x y =>
    h (Polynomial.eval o.ring vars x) (Polynomial.eval o.ring vars y)
  have lead : o.NonnegAt vars e0 := law.nonnegAt_of (test .one .zero) Omega.rfl
  have bound : o.NonnegAt vars disc.neg := (law.posAt_or_nonnegAt_neg e0).elim
    (fun p => law.nonnegAt_cancel p
      (law.nonnegAt_of (test e1.neg (Expr.two.mul e0)) Omega.rfl))
    (fun n =>
      have zero : o.ZeroAt vars e0 := law.zeroAt_of_nonneg lead n
      law.nonnegAt_of (law.nonnegAt_add (test (e2.add .one).neg e1) (law.nonnegAt_of_zero
        (law.zeroAt_mul zero ((Expr.four.mul e2).sub (e2.add .one).square)))) Omega.rfl)
  law.le_of_nonnegAt (vars := vars) (a := disc) (b := .zero) (law.nonnegAt_of bound Omega.rfl)

/-- In a linearly ordered commutative ring, the binary quadratic form `a x² + b x y + c y²` is
nonnegative for all `x` and `y` exactly when `0 ≤ a`, `0 ≤ c` and `b² ≤ 4 a c`. The carrier `A` lies
in `Type`, not in an arbitrary universe. -/
theorem binaryForm_nonneg_iff (law : o.Laws) (a b c : A) :
    Iff (∀ x y, o.le o.ring.zero (binaryForm o.ring a b c x y))
      (And (o.le o.ring.zero a) (And (o.le o.ring.zero c)
        (o.le (o.ring.square b)
          (o.ring.mul (o.ring.mul (o.ring.add o.ring.two o.ring.two) a) c)))) :=
  let vars := Variables.cons a (.cons b (.cons c (.nil o.ring)))
  let product := (Expr.four.mul e0).mul e2
  Iff.intro
    (fun h =>
      have test : ∀ x y : Expr, o.NonnegAt vars
          (((e0.mul x.square).add ((e1.mul x).mul y)).add (e2.mul y.square)) := fun x y =>
        h (Polynomial.eval o.ring vars x) (Polynomial.eval o.ring vars y)
      have disc : o.NonnegAt vars (e1.square.sub product).neg :=
        law.neg_nonneg (discrim_le_zero_of_nonneg law h)
      And.intro (show o.NonnegAt vars e0 from law.nonnegAt_of (test .one .zero) Omega.rfl)
        (And.intro (show o.NonnegAt vars e2 from law.nonnegAt_of (test .zero .one) Omega.rfl)
          (law.le_of_nonnegAt (vars := vars) (a := e1.square) (b := product)
            (law.nonnegAt_of disc Omega.rfl))))
    (fun h x y =>
      have room : o.NonnegAt vars (product.sub e1.square) := law.sub_nonneg_iff.mpr h.right.right
      (law.posAt_or_nonnegAt_neg (vars := vars) e0).elim
        (fun p => nonneg_of_discrim_le_zero law p
          (law.le_of_nonnegAt (vars := vars) (a := e1.square.sub product) (b := .zero)
            (law.nonnegAt_of room Omega.rfl)) x y)
        (fun n =>
          have lead : o.ZeroAt vars e0 := law.zeroAt_of_nonneg h.left n
          have square : o.NonnegAt vars e1.square.neg := law.nonnegAt_of (law.nonnegAt_add room
            (law.nonnegAt_of_zero (law.zeroAt_mul lead (Expr.four.mul e2).neg))) Omega.rfl
          have low : o.NonnegAt vars e1.neg := (law.posAt_or_nonnegAt_neg e1).elim
            (fun p => False.elim (law.posAt_absurd (law.posAt_mul p p) square)) (fun k => k)
          have high : o.NonnegAt vars e1 := (law.posAt_or_nonnegAt_neg e1.neg).elim
            (fun p => False.elim (law.posAt_absurd (law.posAt_mul p p)
              (law.nonnegAt_of square Omega.rfl)))
            (fun k => law.nonnegAt_of k Omega.rfl)
          let all := Variables.cons a (.cons b (.cons c (.cons x (.cons y (.nil o.ring)))))
          have first : o.ZeroAt all e0 := lead
          have middle : o.ZeroAt all e1 := law.zeroAt_of_nonneg (vars := vars) high low
          have last : o.NonnegAt all e2 := h.right.left
          show o.NonnegAt all
              (((e0.mul e3.square).add ((e1.mul e3).mul e4)).add (e2.mul e4.square)) from
            law.nonnegAt_of (law.nonnegAt_add (law.nonnegAt_mul last (law.nonnegAt_square e4))
              (law.nonnegAt_of_zero (law.zeroAt_add (law.zeroAt_mul first e3.square)
                (law.zeroAt_mul middle (e3.mul e4))))) Omega.rfl))

end Omega.OrderedRingOps
