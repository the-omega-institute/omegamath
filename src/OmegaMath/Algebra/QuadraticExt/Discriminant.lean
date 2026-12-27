/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.QuadraticExt.Operations

/-!
Omega original.

The discriminant of a quadratic algebra and its relation to the norm and the trace.
-/

noncomputable section

@[expose] public section

namespace Omega.QuadPoly

open Polynomial

variable {A : Type} {rel : A → A → Prop} {b c : A} (r : CommRingOps A rel)

/-- The discriminant `b² + 4c` of the relation `t² = bt + c`. -/
def discriminant (b c : A) : A := r.add (r.square b) (r.mul (r.square r.two) c)

/-- Four times the norm of `p + qt` is `(2p + bq)² - (b² + 4c)q²`, where `2p + bq` is the trace,
over every commutative ring. -/
theorem four_mul_norm (law : r.Laws) (z : QuadPoly A b c) :
    r.eqv (r.mul (r.square r.two) (norm r z))
      (r.sub (r.square (trace r z)) (r.mul (discriminant r b c) (r.square z.linear))) :=
  prove r law (.cons b (.cons c (.cons z.scalar (.cons z.linear (Variables.nil r)))))
    (Expr.two.square.mul ((e2.square.add (e0.mul (e2.mul e3))).sub (e1.mul e3.square)))
    (((e2.add e2).add (e0.mul e3)).square.sub
      ((e0.square.add (Expr.two.square.mul e1)).mul e3.square)) rfl

/-- The discriminant times `q²` is the square of the trace of `p + qt` minus four times its norm. -/
theorem discriminant_mul_linear_square (law : r.Laws) (z : QuadPoly A b c) :
    r.eqv (r.mul (discriminant r b c) (r.square z.linear))
      (r.sub (r.square (trace r z)) (r.mul (r.square r.two) (norm r z))) :=
  let t := r.square (trace r z)
  let d := r.mul (discriminant r b c) (r.square z.linear)
  law.trans (prove r law (.cons t (.cons d (Variables.nil r))) e1 (e0.sub (e0.sub e1)) rfl)
    (law.sub_congr (law.refl t) (law.symm (four_mul_norm r law z)))

end Omega.QuadPoly
