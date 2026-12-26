/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Semiring.Polynomial.Semiring
public import OmegaMath.Data.Nat.Binomial

/-!
Omega original.

Divided-power (Hasse) derivatives of a polynomial over a commutative semiring. The derivative of
order `k` has the coefficients `binomial (i + k) k * p (i + k)`, so no division by `k!` occurs.
The Taylor expansion `p(x + h) = p(x) + p^[1](x) h + p^[2](x) h² + ...` holds exactly.
-/

noncomputable section

@[expose] public section

namespace Omega.CoeffList

variable {A : Type u} {relation : A → A → Prop} (R : CommSemiringOps A relation)

/-- The coefficients from degree `k` on. -/
def drop (k : Nat) (p : List A) : List A :=
  Nat.rec (motive := fun _ => List A) p
    (fun _ q => List.rec (motive := fun _ => List A) List.nil (fun _ q _ => q) q) k

/-- The coefficient list with the entry at position `j` multiplied by
`binomial (j + i + k) k`. -/
def weigh (k : Nat) (p : List A) (i : Nat) : List A :=
  List.rec (motive := fun _ => Nat → List A) (fun _ => List.nil)
    (fun a _ rest i => List.cons (R.nsmul (Nat.binomial (i.add k) k) a) (rest i.succ)) p i

/-- The divided-power derivative of order `k`: its coefficient of degree `i` is
`binomial (i + k) k` times the coefficient of degree `i + k`. -/
def hasse (k : Nat) (p : List A) : List A := weigh R k (drop k p) Nat.zero

/-- The coefficients of `p(x + X)` in powers of `X`, with the coefficients of `p` mapped by `f`. -/
def taylor {B : Type v} {relation' : B → B → Prop} (S : CommSemiringOps B relation') (f : A → B)
    (x : B) (p : List A) : List B :=
  List.rec (motive := fun _ => List B) List.nil
    (fun a _ rest => add S (C (f a)) (add S (smul S x rest) (List.cons S.zero rest))) p

/-- Dropping the coefficients below degree `k` lowers every degree by `k`. -/
theorem coeff_drop (k : Nat) (p : List A) (i : Nat) :
    Eq (coeff R (drop k p) i) (coeff R p (i.add k)) :=
  Nat.rec (motive := fun k => ∀ i, Eq (coeff R (drop k p) i) (coeff R p (i.add k)))
    (fun _ => rfl)
    (fun k ih i =>
      have next (q : List A) : Eq (coeff R (List.rec (motive := fun _ => List A) List.nil
          (fun _ q _ => q) q) i) (coeff R q i.succ) :=
        List.rec (motive := fun q => Eq (coeff R (List.rec (motive := fun _ => List A) List.nil
          (fun _ q _ => q) q) i) (coeff R q i.succ)) rfl (fun _ _ _ => rfl) q
      (next (drop k p)).trans ((ih i.succ).trans
        (congrArg (coeff R p) (Nat.succ_add i k)))) k i

variable {R}

section Coefficients

variable (law : R.Laws)
include law

private theorem coeff_weigh (k : Nat) (p : List A) (i j : Nat) :
    R.eqv (coeff R (weigh R k p i) j)
      (R.nsmul (Nat.binomial ((j.add i).add k) k) (coeff R p j)) :=
  List.rec (motive := fun p => ∀ i j, R.eqv (coeff R (weigh R k p i) j)
      (R.nsmul (Nat.binomial ((j.add i).add k) k) (coeff R p j)))
    (fun i j => law.symm (law.nsmul_zero (Nat.binomial ((j.add i).add k) k)
      (law.refl R.zero)))
    (fun a p ih i j => Nat.rec
      (motive := fun j => R.eqv (coeff R (weigh R k (List.cons a p) i) j)
        (R.nsmul (Nat.binomial ((j.add i).add k) k) (coeff R (List.cons a p) j)))
      (law.of_eq (congrArg (fun t => R.nsmul (Nat.binomial (Nat.add t k) k) a)
        (Nat.zero_add i).symm))
      (fun j _ => law.trans (ih i.succ j) (law.of_eq (congrArg
        (fun t => R.nsmul (Nat.binomial (Nat.add t k) k) (coeff R p j))
        (Nat.succ_add j i).symm))) j) p i j

/-- The coefficient of degree `i` of the divided-power derivative of order `k` is
`binomial (i + k) k` times the coefficient of degree `i + k`. -/
theorem coeff_hasse (k : Nat) (p : List A) (i : Nat) :
    R.eqv (coeff R (hasse R k p) i)
      (R.nsmul (Nat.binomial (i.add k) k) (coeff R p (i.add k))) :=
  law.trans (coeff_weigh law k (drop k p) Nat.zero i)
    (law.of_eq (congrArg (R.nsmul (Nat.binomial (i.add k) k)) (coeff_drop R k p i)))

/-- The divided-power derivative depends only on the polynomial, not on the list chosen for
it. -/
theorem hasse_congr (k : Nat) {p q : List A} (h : Same R p q) :
    Same R (hasse R k p) (hasse R k q) :=
  fun i => law.trans (coeff_hasse law k p i)
    (law.trans_symm (law.nsmul_congr (Nat.binomial (i.add k) k) (h (i.add k)))
      (coeff_hasse law k q i))

/-- The divided-power derivative of order zero is the polynomial itself. -/
theorem hasse_zero (p : List A) : Same R (hasse R Nat.zero p) p :=
  fun i => law.trans (coeff_hasse law Nat.zero p i)
    (law.trans (law.of_eq (congrArg (fun t => R.nsmul t (coeff R p i))
      (Nat.binomial_zero_right i))) (law.zero_add (coeff R p i)))

/-- For `p = a + X q` the divided-power derivatives satisfy
`p^[k+1] = q^[k] + X q^[k+1]`. -/
theorem hasse_succ_cons (k : Nat) (a : A) (q : List A) :
    Same R (hasse R k.succ (List.cons a q))
      (add R (hasse R k q) (List.cons R.zero (hasse R k.succ q))) :=
  fun i =>
    let c := fun j => coeff R q (Nat.add j k)
    have split : R.eqv (coeff R (hasse R k.succ (List.cons a q)) i)
        (R.add (coeff R (hasse R k q) i) (R.nsmul (Nat.binomial (i.add k) k.succ) (c i))) :=
      law.trans (coeff_hasse law k.succ (List.cons a q) i)
        (law.trans (law.add_nsmul (Nat.binomial (i.add k) k) (Nat.binomial (i.add k) k.succ) (c i))
          (law.add_right (law.symm (coeff_hasse law k q i))
            (R.nsmul (Nat.binomial (i.add k) k.succ) (c i))))
    have last : R.eqv (R.nsmul (Nat.binomial (i.add k) k.succ) (c i))
        (coeff R (List.cons R.zero (hasse R k.succ q)) i) :=
      Nat.rec (motive := fun i => R.eqv (R.nsmul (Nat.binomial (i.add k) k.succ) (c i))
          (coeff R (List.cons R.zero (hasse R k.succ q)) i))
        (law.of_eq (congrArg (fun t => R.nsmul t (c Nat.zero))
          (Nat.binomial_eq_zero_of_lt (Nat.succ_le_succ
            (Eq.subst (motive := fun t => Nat.le t k) (Nat.zero_add k).symm (Nat.le_refl k))))))
        (fun j _ => law.trans
          (law.of_eq (congrArg (fun t => R.nsmul (Nat.binomial t k.succ) (coeff R q t))
            (Nat.succ_add j k)))
          (law.symm (coeff_hasse law k.succ q j))) i
    law.trans split (law.trans_symm (law.add_left (coeff R (hasse R k q) i) last)
      (coeff_add law (hasse R k q) (List.cons R.zero (hasse R k.succ q)) i))

/-- A coefficient beyond the end of the list is zero. -/
theorem coeff_eq_zero_of_length_le (p : List A) (k : Nat) (h : Nat.le (List.length p) k) :
    R.eqv (coeff R p k) R.zero :=
  List.rec (motive := fun p => ∀ k, Nat.le (List.length p) k → R.eqv (coeff R p k) R.zero)
    (fun _ _ => law.refl R.zero)
    (fun a p ih k => Nat.rec
      (motive := fun k => Nat.le (List.length p).succ k →
        R.eqv (coeff R (List.cons a p) k) R.zero)
      (fun h => False.elim (Nat.not_succ_le_zero (List.length p) h))
      (fun k _ h => ih k (Nat.le_of_succ_le_succ h)) k) p k h

end Coefficients

section Taylor

variable {B : Type v} {relation' : B → B → Prop} {S : CommSemiringOps B relation'}
variable {f : A → B} (law : R.Laws) (lawS : S.Laws) (hf : R.IsHom S f)

include law lawS hf

/-- The coefficient of degree `k` of `p(x + X)` is the divided-power derivative of order `k`
at `x`. -/
theorem coeff_taylor (x : B) (p : List A) (k : Nat) :
    S.eqv (coeff S (taylor S f x p) k) (aeval S f (hasse R k p) x) :=
  List.rec (motive := fun p => ∀ k,
      S.eqv (coeff S (taylor S f x p) k) (aeval S f (hasse R k p) x))
    (fun k => lawS.symm (aeval_eq_zero lawS hf
      (fun i => law.trans (coeff_hasse law k List.nil i)
        (law.nsmul_zero (Nat.binomial (i.add k) k) (law.refl R.zero))) x))
    (fun a p ih k =>
      let t := taylor S f x p
      let value := fun k => aeval S f (hasse R k p) x
      have whole (k : Nat) : S.eqv (coeff S (taylor S f x (List.cons a p)) k)
          (S.add (coeff S (C (f a)) k)
            (S.add (S.mul x (value k)) (coeff S (List.cons S.zero t) k))) :=
        lawS.trans (coeff_add lawS (C (f a)) (add S (smul S x t) (List.cons S.zero t)) k)
          (lawS.add_left (coeff S (C (f a)) k)
            (lawS.trans (coeff_add lawS (smul S x t) (List.cons S.zero t) k)
              (lawS.add_right (lawS.trans (coeff_smul lawS x t k) (lawS.mul_left x (ih k)))
                (coeff S (List.cons S.zero t) k))))
      have unchanged (q : List A) : S.eqv (aeval S f (hasse R Nat.zero q) x) (aeval S f q x) :=
        aeval_congr law lawS hf (hasse_zero law q) (lawS.refl x)
      Nat.rec (motive := fun k => S.eqv (coeff S (taylor S f x (List.cons a p)) k)
          (aeval S f (hasse R k (List.cons a p)) x))
        (lawS.trans (whole Nat.zero)
          (lawS.trans_symm
            (lawS.add_left (f a) (lawS.trans (lawS.add_zero (S.mul x (value Nat.zero)))
              (lawS.mul_left x (unchanged p))))
            (unchanged (List.cons a p))))
        (fun k _ => lawS.trans (whole k.succ)
          (lawS.trans (lawS.zero_add (S.add (S.mul x (value k.succ)) (coeff S t k)))
            (lawS.trans (lawS.add_comm (S.mul x (value k.succ)) (coeff S t k))
              (lawS.trans_symm
                (lawS.add_congr (ih k)
                  (lawS.symm (aeval_shift lawS hf (hasse R k.succ p) x)))
                (lawS.trans
                  (aeval_congr law lawS hf (hasse_succ_cons law k a p) (lawS.refl x))
                  (aeval_add lawS hf (hasse R k p)
                    (List.cons R.zero (hasse R k.succ p)) x)))))) k) p k

omit law lawS hf in
/-- The value at `h` of the polynomial `p(x + X)` is the value of `p` at `x + h`, along any
homomorphism `g`. -/
theorem aeval_taylor {D : Type w} {relation'' : D → D → Prop} {T : CommSemiringOps D relation''}
    (lawT : T.Laws) {g : B → D} (hg : S.IsHom T g) (x : B) (p : List A) (h : D) :
    T.eqv (aeval T g (taylor S f x p) h) (aeval T (fun a => g (f a)) p (T.add (g x) h)) :=
  List.rec (motive := fun p =>
      T.eqv (aeval T g (taylor S f x p) h) (aeval T (fun a => g (f a)) p (T.add (g x) h)))
    (lawT.refl T.zero)
    (fun a p ih =>
      let t := taylor S f x p
      let value := aeval T g t h
      lawT.trans
        (lawT.trans (aeval_add lawT hg (C (f a)) (add S (smul S x t) (List.cons S.zero t)) h)
          (lawT.add_congr (aeval_C lawT (f a) h)
            (lawT.trans (aeval_add lawT hg (smul S x t) (List.cons S.zero t) h)
              (lawT.add_congr (aeval_smul lawT hg x t h) (aeval_shift lawT hg t h)))))
        (lawT.add_left (g (f a)) (lawT.trans (lawT.symm (lawT.add_mul (g x) h value))
          (lawT.mul_left (T.add (g x) h) ih)))) p

omit law in
/-- The value of a polynomial is the sum of its coefficients times the powers of the point, taken
up to any bound from which on the coefficients are zero. -/
theorem aeval_eq_sum (p : List A) (y : B) (n : Nat)
    (h : ∀ k, Nat.le n k → R.eqv (coeff R p k) R.zero) :
    S.eqv (aeval S f p y) (S.sum (fun k => S.mul (f (coeff R p k)) (S.pow y k)) n) :=
  List.rec (motive := fun p => ∀ n, (∀ k, Nat.le n k → R.eqv (coeff R p k) R.zero) →
      S.eqv (aeval S f p y) (S.sum (fun k => S.mul (f (coeff R p k)) (S.pow y k)) n))
    (fun n _ => lawS.symm (lawS.sum_eq_zero n
      (fun k _ => lawS.mul_of_left_zero hf.map_zero (S.pow y k))))
    (fun a p ih n => Nat.rec
      (motive := fun n => (∀ k, Nat.le n k → R.eqv (coeff R (List.cons a p) k) R.zero) →
        S.eqv (aeval S f (List.cons a p) y)
          (S.sum (fun k => S.mul (f (coeff R (List.cons a p) k)) (S.pow y k)) n))
      (fun h => aeval_eq_zero lawS hf (fun k => h k (Nat.zero_le k)) y)
      (fun n _ h =>
        let term := fun k => S.mul (f (coeff R p k)) (S.pow y k)
        lawS.trans_symm
          (lawS.add_congr (lawS.symm (lawS.mul_one (f a)))
            (lawS.trans (lawS.mul_left y (ih n (fun k hk => h k.succ (Nat.succ_le_succ hk))))
              (lawS.trans (lawS.mul_sum y term n)
                (lawS.sum_congr n
                  (fun k _ => lawS.mul_left_comm y (f (coeff R p k)) (S.pow y k))))))
          (lawS.sum_succ_head
            (fun k => S.mul (f (coeff R (List.cons a p) k)) (S.pow y k)) n)) n) p n h

/-- The Taylor expansion: `p(x + h)` is the sum of `p^[k](x) * h ^ k` over `k < n`, for any bound
`n` from which on the coefficients of `p` are zero. -/
theorem aeval_add_eq_sum (p : List A) (x h : B) (n : Nat)
    (hn : ∀ k, Nat.le n k → R.eqv (coeff R p k) R.zero) :
    S.eqv (aeval S f p (S.add x h))
      (S.sum (fun k => S.mul (aeval S f (hasse R k p) x) (S.pow h k)) n) :=
  have vanishes (k : Nat) (hk : Nat.le n k) :
      S.eqv (coeff S (taylor S f x p) k) S.zero :=
    lawS.trans (coeff_taylor law lawS hf x p k)
      (aeval_eq_zero lawS hf (fun i => law.trans (coeff_hasse law k p i)
        (law.nsmul_zero (Nat.binomial (i.add k) k)
          (hn (i.add k) (Nat.le_trans hk (Nat.le_add_left k i))))) x)
  lawS.symm_trans (aeval_taylor lawS (S.isHom_id lawS) x p h)
    (lawS.trans (aeval_eq_sum lawS (S.isHom_id lawS) (taylor S f x p) h n vanishes)
      (lawS.sum_congr n (fun k _ => lawS.mul_right (coeff_taylor law lawS hf x p k)
        (S.pow h k))))

/-- The Taylor expansion with as many terms as the coefficient list of `p` has entries. -/
theorem aeval_add_eq_sum_length (p : List A) (x h : B) :
    S.eqv (aeval S f p (S.add x h))
      (S.sum (fun k => S.mul (aeval S f (hasse R k p) x) (S.pow h k)) (List.length p)) :=
  aeval_add_eq_sum law lawS hf p x h (List.length p) (coeff_eq_zero_of_length_le law p)

end Taylor

end Omega.CoeffList
