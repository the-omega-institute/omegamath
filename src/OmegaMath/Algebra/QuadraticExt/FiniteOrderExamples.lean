/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.QuadraticExt.FiniteOrder

/-!
Omega original.

The elements of finite order in the Gaussian and the Eisenstein numbers over a field in which the
integers are integrally closed, in particular over the rational numbers.
-/

noncomputable section

@[expose] public section

namespace Omega.QuadPoly

open Polynomial

variable {A : Type} {rel : A → A → Prop} {f : FieldOps A rel}

private theorem two_ne (law : f.Laws) (closed : f.ring.IntegersClosed) :
    Not (f.ring.eqv f.ring.two f.ring.zero) := fun h =>
  Int.ofNat_succ_ne_zero Nat.one (closed.eq_zero
    (law.ring.trans (law.ring.add_congr law.ring.intCast_one (law.ring.refl f.ring.one)) h))

private theorem three_ne (law : f.Laws) (closed : f.ring.IntegersClosed) :
    Not (f.ring.eqv (f.ring.add f.ring.two f.ring.one) f.ring.zero) := fun h =>
  let R := law.ring
  Int.ofNat_succ_ne_zero Nat.one.succ (closed.eq_zero (R.trans (R.add_congr
    (R.add_congr R.intCast_one (R.refl f.ring.one)) (R.refl f.ring.one)) h))

/-- In the algebra with `i² = -1` the elements of finite order are `1`, `-1`, `i` and `-i`. -/
theorem gaussian_isOfFinOrder_iff (law : f.Laws) (closed : f.ring.IntegersClosed)
    (dec : f.ring.DecidableZero) (z : QuadPoly A f.ring.zero (f.ring.neg f.ring.one)) :
    Iff ((ring f.ring).IsOfFinOrder z)
      (Or (Equivalent f.ring z (one f.ring)) (Or (Equivalent f.ring z (neg f.ring (one f.ring)))
        (Or (Equivalent f.ring z (alpha f.ring))
          (Equivalent f.ring z (neg f.ring (alpha f.ring)))))) :=
  let R := law.ring
  let i := f.inv f.ring.two
  have h2 := two_ne law closed
  let j : QuadPoly A f.ring.zero (f.ring.neg f.ring.one) :=
    pair (f.ring.mul (f.ring.neg f.ring.zero) i) (f.ring.mul f.ring.two i)
  have hj : Equivalent f.ring j (alpha f.ring) :=
    And.intro (prove f.ring R (.cons i (.nil f.ring)) (Expr.zero.neg.mul e0) .zero rfl)
      (law.mul_inv h2)
  have main := isOfFinOrder_iff_of_sq_eq_neg_discr law closed dec h2
    (prove f.ring R (.nil f.ring) Expr.two.square
      (Expr.zero.square.add (Expr.two.square.mul (Expr.neg .one))).neg rfl) z
  let change {w w' : QuadPoly A f.ring.zero (f.ring.neg f.ring.one)}
      (h : Equivalent f.ring w w') : Iff (Equivalent f.ring z w) (Equivalent f.ring z w') :=
    Iff.intro (fun e => trans R e h) (fun e => trans R e (symm R h))
  main.trans (or_congr Iff.rfl (or_congr Iff.rfl
    (or_congr (change hj) (change (neg_congr R hj)))))

/-- In the algebra with `t² = t - 1` the elements of finite order are the six powers of `t`,
namely `1`, `-1`, `t`, `-t`, `t - 1` and `1 - t`. -/
theorem eisenstein_isOfFinOrder_iff (law : f.Laws) (closed : f.ring.IntegersClosed)
    (dec : f.ring.DecidableZero) (z : QuadPoly A f.ring.one (f.ring.neg f.ring.one)) :
    Iff ((ring f.ring).IsOfFinOrder z)
      (Or (Equivalent f.ring z (one f.ring)) (Or (Equivalent f.ring z (neg f.ring (one f.ring)))
        (Or (Equivalent f.ring z (alpha f.ring))
          (Or (Equivalent f.ring z (neg f.ring (alpha f.ring)))
            (Or (Equivalent f.ring z (sub f.ring (alpha f.ring) (one f.ring)))
              (Equivalent f.ring z (sub f.ring (one f.ring) (alpha f.ring)))))))) :=
  let R := law.ring
  let three := f.ring.add f.ring.two f.ring.one
  have h3 := three_ne law closed
  have unit : f.ring.eqv (f.ring.mul three (f.inv three)) f.ring.one := law.mul_inv h3
  let D := (Expr.one.square.add (Expr.two.square.mul (Expr.neg .one)))
  have main := isOfFinOrder_iff_of_sq_eq_neg_three_mul_discr law closed dec h3
    (prove f.ring R (.nil f.ring) (Expr.two.add .one).square
      ((Expr.two.add .one).mul D).neg rfl) z
  let vars : Variables A := .cons z.scalar (.cons z.linear (.nil f.ring))
  let T := (e0.add e0).add (Expr.one.mul e1)
  let same (y : A) (u : A) (h : f.ring.eqv u y) :
      Iff (f.ring.eqv z.linear u) (f.ring.eqv z.linear y) :=
    Iff.intro (fun e => R.trans e h) (fun e => R.trans e (R.symm h))
  let solve (t y x : Expr)
      (cert : ∀ (_ : f.ring.eqv (eval f.ring vars T) (eval f.ring vars t))
        (_ : f.ring.eqv z.linear (eval f.ring vars y)),
        f.ring.eqv (f.ring.mul f.ring.two z.scalar) (f.ring.mul f.ring.two (eval f.ring vars x)))
      (ht : f.ring.eqv (trace f.ring z) (eval f.ring vars t))
      (hy : f.ring.eqv z.linear (eval f.ring vars y)) :
      f.ring.eqv z.scalar (eval f.ring vars x) :=
    law.mul_left_cancel (two_ne law closed) (cert ht hy)
  let e₁ := Expr.neg Expr.one
  have signs : Iff
      (And (Or (f.ring.eqv (trace f.ring z) f.ring.one)
          (f.ring.eqv (trace f.ring z) (f.ring.neg f.ring.one)))
        (Or (f.ring.eqv z.linear (f.ring.mul three (f.inv three)))
          (f.ring.eqv z.linear (f.ring.neg (f.ring.mul three (f.inv three))))))
      (Or (Equivalent f.ring z (alpha f.ring))
        (Or (Equivalent f.ring z (neg f.ring (alpha f.ring)))
          (Or (Equivalent f.ring z (sub f.ring (alpha f.ring) (one f.ring)))
            (Equivalent f.ring z (sub f.ring (one f.ring) (alpha f.ring)))))) :=
    (and_congr Iff.rfl (or_congr (same _ _ unit) (same _ _ (R.neg_congr unit)))).trans
      (Iff.intro
        (fun h => h.left.elim
          (fun t => h.right.elim
            (fun y => Or.inl (And.intro (solve .one .one .zero
              (fun t y => proveOf₂ R vars (Expr.two.mul e0) (Expr.two.mul .zero) .one T .one
                e₁ e1 .one t y rfl) t y) y))
            (fun y => Or.inr (Or.inr (Or.inr (And.intro (solve .one e₁ (Expr.one.sub .zero)
              (fun t y => proveOf₂ R vars (Expr.two.mul e0) (Expr.two.mul (Expr.one.sub .zero))
                .one T .one e₁ e1 e₁ t y rfl) t y)
              (R.trans y (prove f.ring R vars e₁ (Expr.zero.sub .one) rfl)))))))
          (fun t => h.right.elim
            (fun y => Or.inr (Or.inr (Or.inl (And.intro (solve e₁ .one (Expr.zero.sub .one)
              (fun t y => proveOf₂ R vars (Expr.two.mul e0) (Expr.two.mul (Expr.zero.sub .one))
                .one T e₁ e₁ e1 .one t y rfl) t y)
              (R.trans y (prove f.ring R vars .one (Expr.one.sub .zero) rfl))))))
            (fun y => Or.inr (Or.inl (And.intro (solve e₁ e₁ (Expr.neg .zero)
              (fun t y => proveOf₂ R vars (Expr.two.mul e0) (Expr.two.mul (Expr.neg .zero))
                .one T e₁ e₁ e1 e₁ t y rfl) t y) y)))))
        (Or.rec
          (fun h => And.intro (Or.inl (proveOf₂ R vars T .one .two e0 .zero .one e1 .one
            h.left h.right rfl)) (Or.inl h.right))
          (Or.rec
            (fun h => And.intro (Or.inr (proveOf₂ R vars T e₁ .two e0 (Expr.neg .zero) .one e1 e₁
              h.left h.right rfl)) (Or.inr h.right))
            (Or.rec
              (fun h => And.intro (Or.inr (proveOf₂ R vars T e₁ .two e0 (Expr.zero.sub .one) .one
                  e1 (Expr.one.sub .zero) h.left h.right rfl))
                (Or.inl (R.trans h.right (prove f.ring R vars (Expr.one.sub .zero) .one rfl))))
              (fun h => And.intro (Or.inl (proveOf₂ R vars T .one .two e0 (Expr.one.sub .zero)
                  .one e1 (Expr.zero.sub .one) h.left h.right rfl))
                (Or.inr (R.trans h.right
                  (prove f.ring R vars (Expr.zero.sub .one) e₁ rfl))))))))
  main.trans (or_congr Iff.rfl (or_congr Iff.rfl signs))

/-- The Gaussian numbers `x + yi` with rational `x` and `y` that have finite order are `1`, `-1`,
`i` and `-i`. -/
theorem rational_gaussian_isOfFinOrder_iff
    (z : QuadPoly FiniteRatio rationalRing.zero (rationalRing.neg rationalRing.one)) :
    Iff ((ring rationalRing).IsOfFinOrder z)
      (Or (Equivalent rationalRing z (one rationalRing))
        (Or (Equivalent rationalRing z (neg rationalRing (one rationalRing)))
          (Or (Equivalent rationalRing z (alpha rationalRing))
            (Equivalent rationalRing z (neg rationalRing (alpha rationalRing)))))) :=
  gaussian_isOfFinOrder_iff rationalFieldLaws FiniteRatio.integersClosed
    rationalRing_decidableZero z

/-- The numbers `x + yt` with `t² = t - 1` and rational `x` and `y` that have finite order are
`1`, `-1`, `t`, `-t`, `t - 1` and `1 - t`. -/
theorem rational_eisenstein_isOfFinOrder_iff
    (z : QuadPoly FiniteRatio rationalRing.one (rationalRing.neg rationalRing.one)) :
    Iff ((ring rationalRing).IsOfFinOrder z)
      (Or (Equivalent rationalRing z (one rationalRing))
        (Or (Equivalent rationalRing z (neg rationalRing (one rationalRing)))
          (Or (Equivalent rationalRing z (alpha rationalRing))
            (Or (Equivalent rationalRing z (neg rationalRing (alpha rationalRing)))
              (Or (Equivalent rationalRing z
                  (sub rationalRing (alpha rationalRing) (one rationalRing)))
                (Equivalent rationalRing z
                  (sub rationalRing (one rationalRing) (alpha rationalRing)))))))) :=
  eisenstein_isOfFinOrder_iff rationalFieldLaws FiniteRatio.integersClosed
    rationalRing_decidableZero z

end Omega.QuadPoly
