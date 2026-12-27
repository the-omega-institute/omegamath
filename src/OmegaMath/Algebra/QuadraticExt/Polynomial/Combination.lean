/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.QuadraticExt.Polynomial

/-!
Omega original.

Polynomial identities that hold modulo given relations. A relation `p = q` is used with a
polynomial coefficient `k`, and the certificate checks the remaining unconditional identity.
-/

noncomputable section

@[expose] public section

namespace Omega.Polynomial

variable {A : Type} {rel : A → A → Prop} {r : CommRingOps A rel}

/-- The claim `a = b` follows from the relation `p = q` when `a + kq = b + kp` as polynomials. -/
theorem proveOf (law : r.Laws) (vars : Variables A) (a b k p q : Expr)
    (h : r.eqv (eval r vars p) (eval r vars q))
    (cert : Eq (balance (a.add (k.mul q)) (b.add (k.mul p)))
      (balance (b.add (k.mul p)) (a.add (k.mul q)))) :
    r.eqv (eval r vars a) (eval r vars b) :=
  let kq := r.mul (eval r vars k) (eval r vars q)
  have identity := prove r law vars (a.add (k.mul q)) (b.add (k.mul p)) cert
  have replaced := law.trans identity
    (law.add_congr (law.refl (eval r vars b)) (law.mul_congr (law.refl (eval r vars k)) h))
  law.add_left_cancel (law.trans (law.add_comm kq (eval r vars a))
    (law.trans replaced (law.add_comm (eval r vars b) kq)))

/-- The claim `a = b` follows from two relations when the certificate holds modulo both. -/
theorem proveOf₂ (law : r.Laws) (vars : Variables A) (a b k p q l s t : Expr)
    (h : r.eqv (eval r vars p) (eval r vars q)) (g : r.eqv (eval r vars s) (eval r vars t))
    (cert : Eq (balance (a.add ((k.mul q).add (l.mul t))) (b.add ((k.mul p).add (l.mul s))))
      (balance (b.add ((k.mul p).add (l.mul s))) (a.add ((k.mul q).add (l.mul t))))) :
    r.eqv (eval r vars a) (eval r vars b) :=
  have joint : r.eqv (eval r vars ((k.mul p).add (l.mul s)))
      (eval r vars ((k.mul q).add (l.mul t))) :=
    law.add_congr (law.mul_congr (law.refl (eval r vars k)) h)
      (law.mul_congr (law.refl (eval r vars l)) g)
  let rest := eval r vars ((k.mul q).add (l.mul t))
  have identity := prove r law vars _ _ cert
  have replaced := law.trans identity (law.add_congr (law.refl (eval r vars b)) joint)
  law.add_left_cancel (law.trans (law.add_comm rest (eval r vars a))
    (law.trans replaced (law.add_comm (eval r vars b) rest)))

end Omega.Polynomial
