/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Data.FiniteRatio.Order
public import OmegaMath.Algebra.QuadraticExt.Polynomial
public import OmegaMath.Arithmetic.NonnegativityCertificate

/-!
Omega original.

A polynomial with two simple roots and one with a double root whose values differ by an arbitrarily
small constant and whose difference quotients agree.
-/

noncomputable section

@[expose] public section

namespace Omega.DoubleRootBudget

open Polynomial (Expr Variables)

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)

/-- The polynomial `z^2 - e^2`. -/
def split (e z : A) : A := r.sub (r.square z) (r.square e)

/-- The polynomials `z^2` and `z^2 - e^2` differ by the constant `e^2`, their increments are equal,
and the second one factors as `(z-e)(z+e)`. -/
theorem comparison (law : r.Laws) (e z t : A) :
    And (r.eqv (r.sub (r.square z) (split r e z)) (r.square e))
      (And (r.eqv (r.sub (split r e (r.add z t)) (split r e z))
          (r.sub (r.square (r.add z t)) (r.square z)))
        (r.eqv (split r e z) (r.mul (r.sub z e) (r.add z e)))) :=
  let e' : Expr := .var 0
  let z' : Expr := .var 1
  let t' : Expr := .var 2
  let vars : Variables A := .cons e (.cons z (.cons t (.nil r)))
  let split := fun x : Expr => x.square.sub e'.square
  ⟨Polynomial.prove r law vars (z'.square.sub (split z')) e'.square rfl,
    Polynomial.prove r law vars ((split (z'.add t')).sub (split z'))
      ((z'.add t').square.sub z'.square) rfl,
    Polynomial.prove r law vars (split z') ((z'.sub e').mul (z'.add e')) rfl⟩

/-- For every positive rational error budget there is a positive rational `e` with `e^2` within the
budget. So the report `z^2` is within the budget of both `z^2`, which has a double root, and
`z^2 - e^2`, which has the two different roots `e` and `-e`. -/
theorem budget_does_not_separate (b : FiniteRatio) (positive : FiniteRatio.Lt .zero b) :
    Exists (fun e : FiniteRatio => And (FiniteRatio.Lt .zero e)
      (And (FiniteRatio.Le (e.mul e) b) (Not (FiniteRatio.Equivalent e e.neg)))) :=
  match b, positive with
  | ⟨.ofNat 0, _⟩, h => False.elim (h.right ((Int.zero_mul _).trans (Int.zero_mul _).symm))
  | ⟨.negSucc n, d⟩, h =>
    have below : (Int.zero.mul (IntRatio.denominator d)).le (.negSucc n) :=
      Eq.subst (motive := (Int.zero.mul (IntRatio.denominator d)).le) (Int.mul_one _) h.left
    False.elim (Int.not_nonneg_negSucc _ ((NonnegativityCertificate.zero_le_iff _).mp
      (Eq.subst (motive := fun t : Int => t.le (.negSucc n)) (Int.zero_mul _) below)))
  | ⟨.ofNat (.succ n), d⟩, _ =>
    have small : Nat.le ((Nat.mul 1 1).mul d.succ)
        (n.succ.mul (IntRatio.mulDenPred d d).succ) :=
      Eq.subst (motive := fun t => Nat.le t (n.succ.mul (IntRatio.mulDenPred d d).succ))
        (Nat.one_mul d.succ).symm
        (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_left d (d.succ.mul d)))
          (Nat.le_mul_of_pos_left _ (Nat.succ_le_succ (Nat.zero_le n))))
    ⟨⟨Int.one, d⟩, ⟨Int.ofNat_le.mpr (Eq.subst (motive := fun t => Nat.le t (Nat.mul 1 1))
        (Nat.zero_mul d.succ).symm (Nat.zero_le _)),
      fun h => Nat.succ_ne_zero 0
        (Int.ofNat_inj.mp ((Int.zero_mul (IntRatio.denominator d)).symm.trans h)).symm⟩,
      Int.ofNat_le.mpr small, fun h => Int.noConfusion h⟩

end Omega.DoubleRootBudget
