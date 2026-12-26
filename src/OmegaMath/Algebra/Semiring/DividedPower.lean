/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Semiring.Polynomial

/-!
Omega original.

Substituting the increment `η` into a polynomial, in the jets of any order over a commutative
semiring, reads off the coefficients of the polynomial.
-/

noncomputable section

@[expose] public section

namespace Omega.SemiringJet

variable {A : Type u} {relation : A → A → Prop} {R : CommSemiringOps A relation}

/-- Substituting the increment into a polynomial whose coefficients are mapped by a homomorphism
`f` gives, in the jets of order `n`, the sequence of the images of its coefficients. -/
theorem aeval_increment_hom {B : Type v} {relation' : B → B → Prop}
    {S : CommSemiringOps B relation'} (law : S.Laws) {f : A → B} (hf : R.IsHom S f) (n : Nat)
    (p : List A) :
    (jets S n).eqv (CoeffList.aeval (jets S n) (fun a => const S (f a)) p (eta S))
      (fun k => f (CoeffList.coeff R p k)) :=
  fun k _ => List.rec
    (motive := fun p => ∀ k, S.eqv
      (CoeffList.aeval (jets S n) (fun a => const S (f a)) p (eta S) k)
      (f (CoeffList.coeff R p k)))
    (fun k => law.trans (const_zero_apply law k) (law.symm hf.map_zero))
    (fun a p ih k => Nat.rec
      (motive := fun k => S.eqv
        (CoeffList.aeval (jets S n) (fun a => const S (f a)) (List.cons a p) (eta S) k)
        (f (CoeffList.coeff R (List.cons a p) k)))
      (law.add_of_right_zero (f a) (eta_mul_zero law
        (CoeffList.aeval (jets S n) (fun a => const S (f a)) p (eta S))))
      (fun k _ => law.trans (law.zero_add (mul S (eta S)
          (CoeffList.aeval (jets S n) (fun a => const S (f a)) p (eta S)) k.succ))
        (law.trans (eta_mul_succ law
          (CoeffList.aeval (jets S n) (fun a => const S (f a)) p (eta S)) k) (ih k))) k) p k

/-- Substituting the increment into a polynomial reads its coefficients of degrees at most
`n` in the jets of order `n`. -/
theorem aeval_increment (law : R.Laws) (n : Nat) (p : List A) :
    (jets R n).eqv (CoeffList.aeval (jets R n) (const R) p (eta R)) (CoeffList.coeff R p) :=
  aeval_increment_hom law (R.isHom_id law) n p

end Omega.SemiringJet
