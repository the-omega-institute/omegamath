/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Semiring.Polynomial

/-!
Omega original.

The polynomials over a commutative semiring form a commutative semiring, evaluation at a point is
a homomorphism, and evaluating a composite evaluates the inner polynomial first.
-/

noncomputable section

@[expose] public section

namespace Omega.CoeffList

open SemiringJet (jets const jetsLaws mul_congr_apply)

variable {A : Type u} {relation : A → A → Prop} {R : CommSemiringOps A relation}

section Coefficients

variable (law : R.Laws)
include law

/-- The coefficients of a sum are the sums of the coefficients. -/
theorem coeff_add (p q : List A) (k : Nat) :
    R.eqv (coeff R (add R p q) k) (R.add (coeff R p k) (coeff R q k)) :=
  List.rec (motive := fun p => ∀ q k,
      R.eqv (coeff R (add R p q) k) (R.add (coeff R p k) (coeff R q k)))
    (fun q k => law.symm (law.zero_add (coeff R q k)))
    (fun a p ih q => List.rec
      (motive := fun q => ∀ k, R.eqv (coeff R (add R (List.cons a p) q) k)
        (R.add (coeff R (List.cons a p) k) (coeff R q k)))
      (fun k => law.symm (law.add_zero (coeff R (List.cons a p) k)))
      (fun b q _ k => Nat.rec
        (motive := fun k => R.eqv (coeff R (add R (List.cons a p) (List.cons b q)) k)
          (R.add (coeff R (List.cons a p) k) (coeff R (List.cons b q) k)))
        (law.refl (R.add a b)) (fun k _ => ih q k) k) q) p q k

/-- The coefficients of a multiple are the multiples of the coefficients. -/
theorem coeff_smul (c : A) (p : List A) (k : Nat) :
    R.eqv (coeff R (smul R c p) k) (R.mul c (coeff R p k)) :=
  List.rec (motive := fun p => ∀ k, R.eqv (coeff R (smul R c p) k) (R.mul c (coeff R p k)))
    (fun _ => law.symm (law.mul_zero c))
    (fun a p ih k => Nat.rec
      (motive := fun k => R.eqv (coeff R (smul R c (List.cons a p)) k)
        (R.mul c (coeff R (List.cons a p) k)))
      (law.refl (R.mul c a)) (fun k _ => ih k) k) p k

/-- The coefficients of a product of polynomials are the coefficients of the Cauchy product. -/
theorem coeff_mul (p q : List A) (k : Nat) :
    R.eqv (coeff R (mul R p q) k) (SemiringJet.mul R (coeff R p) (coeff R q) k) :=
  List.rec (motive := fun p => ∀ k,
      R.eqv (coeff R (mul R p q) k) (SemiringJet.mul R (coeff R p) (coeff R q) k))
    (fun k => law.symm (SemiringJet.mul_apply_of_left_zero law (coeff R q) k
      (fun _ _ => law.refl R.zero)))
    (fun a p ih k => law.trans
      (coeff_add law (smul R a q) (List.cons R.zero (mul R p q)) k)
      (Nat.rec (motive := fun k => R.eqv
          (R.add (coeff R (smul R a q) k) (coeff R (List.cons R.zero (mul R p q)) k))
          (SemiringJet.mul R (coeff R (List.cons a p)) (coeff R q) k))
        (law.trans (law.add_zero (coeff R (smul R a q) Nat.zero))
          (coeff_smul law a q Nat.zero))
        (fun k _ => law.add_congr (coeff_smul law a q k.succ) (ih k)) k)) p k

/-- The coefficients of a constant polynomial are those of the constant jet. -/
theorem coeff_C (c : A) (k : Nat) : R.eqv (coeff R (C c) k) (const R c k) :=
  Nat.rec (motive := fun k => R.eqv (coeff R (C c) k) (const R c k)) (law.refl c)
    (fun _ _ => law.refl R.zero) k

/-- The polynomials over a commutative semiring form a commutative semiring. -/
theorem polyLaws : (poly R).Laws :=
  have product (p q : List A) (n : Nat) :
      EqUpTo relation n (coeff R (mul R p q)) (SemiringJet.mul R (coeff R p) (coeff R q)) :=
    fun k _ => coeff_mul law p q k
  have constant (c : A) (n : Nat) : EqUpTo relation n (coeff R (C c)) (const R c) :=
    fun k _ => coeff_C law c k
  And.intro (And.intro (fun p k => law.refl (coeff R p k))
      (And.intro (fun _ _ h k => law.symm (h k)) (fun _ _ _ h g k => law.trans (h k) (g k))))
    (And.intro (And.intro
        (fun p q s t h g k => law.trans (coeff_add law p s k)
          (law.trans_symm (law.add_congr (h k) (g k)) (coeff_add law q t k)))
        (fun p q s t h g k => law.trans (coeff_mul law p s k)
          (law.trans_symm (mul_congr_apply law k (fun i _ => h i) (fun i _ => g i))
            (coeff_mul law q t k))))
      (And.intro (And.intro
          (fun p q k => law.trans (coeff_add law p q k)
            (law.trans_symm (law.add_comm (coeff R p k) (coeff R q k)) (coeff_add law q p k)))
          (And.intro
            (fun p q s k => law.trans
              (law.trans (coeff_add law (add R p q) s k)
                (law.add_right (coeff_add law p q k) (coeff R s k)))
              (law.trans_symm (law.add_assoc (coeff R p k) (coeff R q k) (coeff R s k))
                (law.trans (coeff_add law p (add R q s) k)
                  (law.add_left (coeff R p k) (coeff_add law q s k)))))
            (fun p k => law.trans (coeff_add law p (C R.zero) k)
              (law.add_of_right_zero (coeff R p k)
                (law.trans (constant R.zero k k (Nat.le_refl k))
                  (SemiringJet.const_zero_apply law k))))))
        (And.intro (And.intro
            (fun p q k => law.trans (coeff_mul law p q k)
              (law.trans_symm
                ((jetsLaws law k).mul_comm (coeff R p) (coeff R q) k (Nat.le_refl k))
                (coeff_mul law q p k)))
            (And.intro
              (fun p q s k =>
                let l := jetsLaws law k
                law.trans (coeff_mul law (mul R p q) s k)
                  (law.trans_symm
                    (l.trans (l.mul_right (product p q k) (coeff R s))
                      (l.trans_symm (l.mul_assoc (coeff R p) (coeff R q) (coeff R s))
                        (l.mul_left (coeff R p) (product q s k))) k (Nat.le_refl k))
                    (coeff_mul law p (mul R q s) k)))
              (fun p k =>
                let l := jetsLaws law k
                law.trans (coeff_mul law p (C R.one) k)
                  (l.trans (l.mul_left (coeff R p) (constant R.one k)) (l.mul_one (coeff R p))
                    k (Nat.le_refl k)))))
          (And.intro
            (fun p k =>
              let l := jetsLaws law k
              law.trans (coeff_mul law p (C R.zero) k)
                (l.trans (l.mul_left (coeff R p) (constant R.zero k))
                  (l.trans_symm (l.mul_zero (coeff R p)) (constant R.zero k)) k (Nat.le_refl k)))
            (fun p q s k =>
              let l := jetsLaws law k
              law.trans (coeff_mul law p (add R q s) k)
                (l.trans
                  (l.trans (l.mul_left (coeff R p) (fun i _ => coeff_add law q s i))
                    (l.mul_add (coeff R p) (coeff R q) (coeff R s)))
                  (l.trans_symm (l.symm (l.add_congr (product p q k) (product p s k)))
                    (fun i _ => coeff_add law (mul R p q) (mul R p s) i))
                  k (Nat.le_refl k)))))))

/-- The constant polynomials embed the coefficients into the polynomials. -/
theorem C_isHom : R.IsHom (poly R) C :=
  have above {a b : A} (h : R.eqv a b) : Same R (C a) (C b) := fun k =>
    Nat.rec (motive := fun k => R.eqv (coeff R (C a) k) (coeff R (C b) k)) h
      (fun _ _ => law.refl R.zero) k
  And.intro (fun _ _ h => above h)
    (And.intro (And.intro (above (law.refl R.zero)) (above (law.refl R.one)))
      (And.intro (fun a b => above (law.refl (R.add a b)))
        (fun a b k => Nat.rec
          (motive := fun k => R.eqv (coeff R (C (R.mul a b)) k) (coeff R (mul R (C a) (C b)) k))
          (law.symm (law.add_zero (R.mul a b)))
          (fun k _ => Nat.rec
            (motive := fun k => R.eqv (coeff R (C (R.mul a b)) k.succ)
              (coeff R (mul R (C a) (C b)) k.succ)) (law.refl R.zero)
            (fun _ _ => law.refl R.zero) k) k)))

/-- Every polynomial is its own value at `X`. -/
theorem aeval_X_left (p : List A) : Same R (aeval (poly R) C p (X R)) p :=
  have variable_eq (k : Nat) : R.eqv (coeff R (X R) k) (SemiringJet.eta R k) :=
    Nat.rec (motive := fun k => R.eqv (coeff R (X R) k) (SemiringJet.eta R k))
      (law.refl R.zero)
      (fun k _ => Nat.rec
        (motive := fun k => R.eqv (coeff R (X R) k.succ) (SemiringJet.eta R k.succ))
        (law.refl R.one) (fun _ _ => law.refl R.zero) k) k
  have shifted (q : List A) (k : Nat) : R.eqv (coeff R (mul R (X R) q) k)
      (SemiringJet.mul R (SemiringJet.eta R) (coeff R q) k) :=
    law.trans (coeff_mul law (X R) q k)
      (mul_congr_apply law k (fun i _ => variable_eq i) (fun i _ => law.refl (coeff R q i)))
  List.rec (motive := fun p => Same R (aeval (poly R) C p (X R)) p)
    (fun k => Nat.rec (motive := fun k => R.eqv (coeff R (C R.zero) k) R.zero)
      (law.refl R.zero) (fun _ _ => law.refl R.zero) k)
    (fun a p ih k => law.trans
      (coeff_add law (C a) (mul R (X R) (aeval (poly R) C p (X R))) k)
      (Nat.rec
        (motive := fun k => R.eqv (R.add (coeff R (C a) k)
          (coeff R (mul R (X R) (aeval (poly R) C p (X R))) k)) (coeff R (List.cons a p) k))
        (law.add_of_right_zero a
          (law.trans (shifted (aeval (poly R) C p (X R)) Nat.zero)
            (SemiringJet.eta_mul_zero law (coeff R (aeval (poly R) C p (X R))))))
        (fun k _ => law.trans (law.zero_add (coeff R (mul R (X R) _) k.succ))
          (law.trans (shifted (aeval (poly R) C p (X R)) k.succ)
            (law.trans (SemiringJet.eta_mul_succ law (coeff R (aeval (poly R) C p (X R))) k)
              (ih k)))) k)) p

end Coefficients

section Evaluation

variable {B : Type v} {relation' : B → B → Prop} {S : CommSemiringOps B relation'}
variable {f : A → B} (law : R.Laws) (lawS : S.Laws) (hf : R.IsHom S f)
include lawS hf

/-- The value of a sum is the sum of the values. -/
theorem aeval_add (p q : List A) (y : B) :
    S.eqv (aeval S f (add R p q) y) (S.add (aeval S f p y) (aeval S f q y)) :=
  List.rec (motive := fun p => ∀ q,
      S.eqv (aeval S f (add R p q) y) (S.add (aeval S f p y) (aeval S f q y)))
    (fun q => lawS.symm (lawS.zero_add (aeval S f q y)))
    (fun a p ih q => List.rec
      (motive := fun q => S.eqv (aeval S f (add R (List.cons a p) q) y)
        (S.add (aeval S f (List.cons a p) y) (aeval S f q y)))
      (lawS.symm (lawS.add_zero (aeval S f (List.cons a p) y)))
      (fun b q _ => lawS.trans
        (lawS.add_congr (hf.map_add a b)
          (lawS.trans (lawS.mul_left y (ih q))
            (lawS.mul_add y (aeval S f p y) (aeval S f q y))))
        (lawS.add_add_add_comm (f a) (f b) (S.mul y (aeval S f p y))
          (S.mul y (aeval S f q y)))) q) p q

/-- The value of a multiple is the multiple of the value. -/
theorem aeval_smul (c : A) (p : List A) (y : B) :
    S.eqv (aeval S f (smul R c p) y) (S.mul (f c) (aeval S f p y)) :=
  List.rec (motive := fun p =>
      S.eqv (aeval S f (smul R c p) y) (S.mul (f c) (aeval S f p y)))
    (lawS.symm (lawS.mul_zero (f c)))
    (fun a p ih => lawS.trans
      (lawS.add_congr (hf.map_mul c a)
        (lawS.trans (lawS.mul_left y ih) (lawS.mul_left_comm y (f c) (aeval S f p y))))
      (lawS.symm (lawS.mul_add (f c) (f a) (S.mul y (aeval S f p y))))) p

/-- Putting a zero before the coefficients multiplies the value by the point. -/
theorem aeval_shift (p : List A) (y : B) :
    S.eqv (aeval S f (List.cons R.zero p) y) (S.mul y (aeval S f p y)) :=
  lawS.add_of_left_zero hf.map_zero (S.mul y (aeval S f p y))

/-- The value of a product is the product of the values. -/
theorem aeval_mul (p q : List A) (y : B) :
    S.eqv (aeval S f (mul R p q) y) (S.mul (aeval S f p y) (aeval S f q y)) :=
  List.rec (motive := fun p =>
      S.eqv (aeval S f (mul R p q) y) (S.mul (aeval S f p y) (aeval S f q y)))
    (lawS.symm (lawS.zero_mul (aeval S f q y)))
    (fun a p ih => lawS.trans
      (aeval_add lawS hf (smul R a q) (List.cons R.zero (mul R p q)) y)
      (lawS.trans
        (lawS.add_congr (aeval_smul lawS hf a q y)
          (lawS.trans (aeval_shift lawS hf (mul R p q) y)
            (lawS.trans_symm (lawS.mul_left y ih)
              (lawS.mul_assoc y (aeval S f p y) (aeval S f q y)))))
        (lawS.symm (lawS.add_mul (f a) (S.mul y (aeval S f p y)) (aeval S f q y))))) p

omit hf in
/-- The value of a constant polynomial is the constant. -/
theorem aeval_C (c : A) (y : B) : S.eqv (aeval S f (C c) y) (f c) :=
  lawS.add_of_right_zero (f c) (lawS.mul_zero y)

/-- The value of `X` at `y` is `y`. -/
theorem aeval_X (y : B) : S.eqv (aeval S f (X R) y) y :=
  lawS.trans (lawS.add_of_left_zero hf.map_zero (S.mul y (S.add (f R.one) (S.mul y S.zero))))
    (lawS.trans
      (lawS.mul_left y (lawS.trans
        (lawS.add_of_right_zero (f R.one) (lawS.mul_zero y)) hf.map_one))
      (lawS.mul_one y))

include law

/-- Evaluation at a point is a homomorphism from the polynomials. -/
theorem aeval_isHom (y : B) : (poly R).IsHom S (fun p => aeval S f p y) :=
  And.intro (fun _ _ h => aeval_congr law lawS hf h (lawS.refl y))
    (And.intro
      (And.intro (lawS.trans (aeval_C lawS R.zero y) hf.map_zero)
        (lawS.trans (aeval_C lawS R.one y) hf.map_one))
      (And.intro (fun p q => aeval_add lawS hf p q y) (fun p q => aeval_mul lawS hf p q y)))

end Evaluation

/-- The composite `p(q(X))`, computed by Horner's rule in the polynomials. -/
def comp (R : CommSemiringOps A relation) (p q : List A) : List A := aeval (poly R) C p q

/-- The value of a composite is the value of the outer polynomial at the value of the inner
one. -/
theorem aeval_comp {B : Type v} {relation' : B → B → Prop} {S : CommSemiringOps B relation'}
    {f : A → B} (law : R.Laws) (lawS : S.Laws) (hf : R.IsHom S f) (p q : List A) (y : B) :
    S.eqv (aeval S f (comp R p q) y) (aeval S f p (aeval S f q y)) :=
  lawS.trans (aeval_hom lawS (aeval_isHom law lawS hf y) p q)
    (aeval_congr_map lawS (fun c => aeval_C lawS c y) p (aeval S f q y))

end Omega.CoeffList
