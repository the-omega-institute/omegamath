/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.OrderedRing.Certificate

/-!
Omega original.

Binary quadratic forms with a positive leading coefficient and a nonpositive discriminant.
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
coefficient and a nonpositive discriminant is nonnegative everywhere. -/
theorem nonneg_of_discrim_le_zero (law : o.Laws) {a b c : A} (ha : o.lt o.ring.zero a)
    (hd : o.le (discriminant o.ring a b c) o.ring.zero) (x y : A) :
    o.le o.ring.zero (binaryForm o.ring a b c x y) :=
  let vars := Variables.cons a (.cons b (.cons c (.cons x (.cons y (.nil o.ring)))))
  let four := Expr.two.add Expr.two
  have pos : o.PosAt vars (four.mul e0) :=
    law.posAt_mul (law.posAt_add law.posAt_two (law.nonnegAt_of_pos law.posAt_two)) ha
  have disc : o.NonnegAt vars (e1.square.sub ((four.mul e0).mul e2)).neg := law.neg_nonneg hd
  law.nonnegAt_cancel (vars := vars) pos
    (b := ((e0.mul e3.square).add ((e1.mul e3).mul e4)).add (e2.mul e4.square))
    (law.nonnegAt_of (law.nonnegAt_add
      (law.nonnegAt_square (((Expr.two.mul e0).mul e3).add (e1.mul e4)))
      (law.nonnegAt_mul disc (law.nonnegAt_square e4))) Omega.rfl)

end Omega.OrderedRingOps
