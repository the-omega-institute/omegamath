/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Semiring.Hasse

/-!
Omega original.

Substituting a jet into a polynomial, in the jets of any order over a commutative semiring. The
increment `η` reads the coefficients, `x + η` reads every divided-power derivative at `x`, and
`r + d` with `d` free of a constant coefficient combines the derivatives at `r` with the powers
of `d`. Only additions and multiplications of coefficients are used.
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

/-- Substituting `r + d` into a polynomial whose coefficients are mapped by a homomorphism `f`,
where the jet `d` has no constant coefficient: the coefficient of degree `k` is the sum of
`p^[j](r) * (d ^ j)_k` over `j ≤ k`. -/
theorem aeval_jet_hom {B : Type v} {relation' : B → B → Prop} {S : CommSemiringOps B relation'}
    (law : R.Laws) (lawS : S.Laws) {f : A → B} (hf : R.IsHom S f) (n : Nat) (p : List A) (r : B)
    {d : Nat → B} (hd : S.eqv (d Nat.zero) S.zero) :
    (jets S n).eqv
      (CoeffList.aeval (jets S n) (fun a => const S (f a)) p ((jets S n).add (const S r) d))
      (fun k => S.sum (fun j => S.mul (CoeffList.aeval S f (CoeffList.hasse R j p) r)
        ((jets S n).pow d j k)) k.succ) :=
  fun k hk =>
    let J := jets S n
    let t := CoeffList.taylor S f r p
    let bound := k.succ.add (List.length p)
    let value := fun j => CoeffList.aeval S f (CoeffList.hasse R j p) r
    let term := fun j => S.mul (value j) (J.pow d j k)
    have vanishes (j : Nat) (hj : Nat.le bound j) : S.eqv (CoeffList.coeff S t j) S.zero :=
      lawS.trans (CoeffList.coeff_taylor law lawS hf r p j)
        (CoeffList.aeval_eq_zero lawS hf (fun i =>
          law.trans (CoeffList.coeff_hasse law j p i)
            (law.nsmul_zero (Nat.binomial (i.add j) j)
              (CoeffList.coeff_eq_zero_of_length_le law p (i.add j)
                (Nat.le_trans (Nat.le_add_left (List.length p) k.succ)
                  (Nat.le_trans hj (Nat.le_add_left j i)))))) r)
    have expanded : J.eqv
        (CoeffList.aeval J (fun a => const S (f a)) p (J.add (const S r) d))
        (J.sum (fun j => J.mul (const S (CoeffList.coeff S t j)) (J.pow d j)) bound) :=
      (jetsLaws lawS n).symm_trans
        (CoeffList.aeval_taylor (f := f) (jetsLaws lawS n) (const_isHom lawS n) r p d)
        (CoeffList.aeval_eq_sum (jetsLaws lawS n) (const_isHom lawS n) t d bound vanishes)
    lawS.trans (expanded k hk)
      (lawS.trans
        (sum_apply lawS n (fun j => J.mul (const S (CoeffList.coeff S t j)) (J.pow d j)) bound k)
        (lawS.trans
          (lawS.sum_congr (g := term) bound (fun j _ =>
            lawS.trans (const_mul_apply lawS (CoeffList.coeff S t j) (J.pow d j) k)
              (lawS.mul_right (CoeffList.coeff_taylor law lawS hf r p j) (J.pow d j k))))
          (lawS.sum_add_of_zero k.succ
            (fun j hj => lawS.mul_of_right_zero (value j) (pow_apply_eq_zero lawS n hd j hj))
            (List.length p))))

/-- Substituting `r + d` into a polynomial, where the jet `d` has no constant coefficient: in the
jets of order `n` the coefficient of degree `k` is the sum of `p^[j](r) * (d ^ j)_k` over
`j ≤ k`. -/
theorem aeval_jet (law : R.Laws) (n : Nat) (p : List A) (r : A) {d : Nat → A}
    (hd : R.eqv (d Nat.zero) R.zero) :
    (jets R n).eqv (CoeffList.aeval (jets R n) (const R) p ((jets R n).add (const R r) d))
      (fun k => R.sum (fun j => R.mul (CoeffList.eval R (CoeffList.hasse R j p) r)
        ((jets R n).pow d j k)) k.succ) :=
  aeval_jet_hom law law (R.isHom_id law) n p r hd

/-- The substitution formula holds for all polynomials and all points exactly when the inner jet
has no constant coefficient. -/
theorem aeval_jet_iff (law : R.Laws) (n : Nat) (d : Nat → A) :
    Iff (∀ (p : List A) (r : A),
        (jets R n).eqv (CoeffList.aeval (jets R n) (const R) p ((jets R n).add (const R r) d))
          (fun k => R.sum (fun j => R.mul (CoeffList.eval R (CoeffList.hasse R j p) r)
            ((jets R n).pow d j k)) k.succ))
      (R.eqv (d Nat.zero) R.zero) :=
  Iff.intro
    (fun h =>
      let x := CoeffList.X R
      let lawJ := jetsLaws law n
      let hR := R.isHom_id law
      have value := CoeffList.aeval_X lawJ (const_isHom law n) ((jets R n).add (const R R.zero) d)
        Nat.zero (Nat.zero_le n)
      have right : R.eqv (R.sum (fun j => R.mul (CoeffList.eval R (CoeffList.hasse R j x) R.zero)
          ((jets R n).pow d j Nat.zero)) Nat.zero.succ) R.zero :=
        law.add_eq_zero (law.refl R.zero) (law.mul_of_left_zero
          (law.trans (CoeffList.aeval_congr law law hR (CoeffList.hasse_zero law x)
            (law.refl R.zero)) (CoeffList.aeval_X law hR R.zero)) R.one)
      law.symm_trans (law.trans value (law.zero_add (d Nat.zero)))
        (law.trans (h x R.zero Nat.zero (Nat.zero_le n)) right))
    (fun hd p r => aeval_jet law n p r hd)

/-- Substituting `x + η` into a polynomial whose coefficients are mapped by a homomorphism `f`
reads the values at `x` of its divided-power derivatives. -/
theorem aeval_add_increment_hom {B : Type v} {relation' : B → B → Prop}
    {S : CommSemiringOps B relation'} (law : R.Laws) (lawS : S.Laws) {f : A → B}
    (hf : R.IsHom S f) (n : Nat) (p : List A) (x : B) :
    (jets S n).eqv
      (CoeffList.aeval (jets S n) (fun a => const S (f a)) p ((jets S n).add (const S x) (eta S)))
      (fun k => CoeffList.aeval S f (CoeffList.hasse R k p) x) :=
  let J := jetsLaws lawS n
  J.symm_trans (CoeffList.aeval_taylor (f := f) J (const_isHom lawS n) x p (eta S))
    (J.trans (aeval_increment lawS n (CoeffList.taylor S f x p))
      (fun k _ => CoeffList.coeff_taylor law lawS hf x p k))

/-- Substituting `x + η` into a polynomial, in the jets of order `n`, reads its value and its
divided-power derivatives of all orders at most `n` at `x`. -/
theorem aeval_add_increment (law : R.Laws) (n : Nat) (p : List A) (x : A) :
    (jets R n).eqv
      (CoeffList.aeval (jets R n) (const R) p ((jets R n).add (const R x) (eta R)))
      (fun k => CoeffList.eval R (CoeffList.hasse R k p) x) :=
  aeval_add_increment_hom law law (R.isHom_id law) n p x

end Omega.SemiringJet
