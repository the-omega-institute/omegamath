/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Algebra.QuadraticExt.Polynomial

/-!
Omega original.

The three by three determinant over a commutative ring and its value on a symmetric matrix.
-/

noncomputable section

@[expose] public section

namespace Omega.GramDeterminant

open Omega.Polynomial

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)

/-- The determinant of the matrix with rows `(a, b, c)`, `(d, e, f)`, `(g, h, i)`, expanded along
the first row. -/
def det3 (a b c d e f g h i : A) : A :=
  r.add (r.sub (r.mul a (r.sub (r.mul e i) (r.mul f h)))
    (r.mul b (r.sub (r.mul d i) (r.mul f g)))) (r.mul c (r.sub (r.mul d h) (r.mul e g)))

/-- Three diagonal and three off-diagonal entries combined as in the rule of Sarrus. -/
def symmetricValue (x y z p q s : A) : A :=
  r.sub (r.add (r.mul (r.mul x y) z) (r.mul r.two (r.mul (r.mul p q) s)))
    (r.add (r.add (r.mul (r.square p) z) (r.mul (r.square q) x)) (r.mul (r.square s) y))

/-- A symmetric three by three determinant is `xyz + 2pqs - p²z - q²x - s²y`, over every
commutative ring. -/
theorem det3_symmetric (law : r.Laws) (x y z p q s : A) :
    r.eqv (det3 r x p s p y q s q z) (symmetricValue r x y z p q s) :=
  prove r law (.cons x (.cons y (.cons z (.cons p (.cons q (.cons s (Variables.nil r)))))))
    (((e0.mul ((e1.mul e2).sub (e4.mul e4))).sub (e3.mul ((e3.mul e2).sub (e4.mul e5)))).add
      (e5.mul ((e3.mul e4).sub (e1.mul e5))))
    ((((e0.mul e1).mul e2).add (Expr.two.mul ((e3.mul e4).mul e5))).sub
      (((e3.square.mul e2).add (e4.square.mul e0)).add (e5.square.mul e1))) rfl

end Omega.GramDeterminant
