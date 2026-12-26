/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Semiring.Jet

/-!
Omega original.

Polynomials over a commutative semiring as lists of coefficients, constant coefficient first.
Two lists are the same polynomial when all their coefficients agree, so zeros at the end of a
list do not matter. A polynomial is evaluated along a homomorphism of its coefficients by
Horner's rule, one multiplication and one addition for every entry of the list.
-/

noncomputable section

@[expose] public section

namespace Omega.CoeffList

variable {A : Type u} {relation : A → A → Prop} (R : CommSemiringOps A relation)

/-- The coefficient of degree `k`, zero beyond the end of the list. -/
def coeff (p : List A) (k : Nat) : A :=
  List.rec (motive := fun _ => Nat → A) (fun _ => R.zero)
    (fun a _ rest k => Nat.rec (motive := fun _ => A) a (fun j _ => rest j) k) p k

/-- Two coefficient lists are the same polynomial when all their coefficients agree. -/
def Same (p q : List A) : Prop := ∀ k, R.eqv (coeff R p k) (coeff R q k)

/-- The value at `y` of the polynomial `p` with its coefficients mapped by `f`, computed by
Horner's rule along the list. -/
def aeval {B : Type v} {relation' : B → B → Prop} (S : CommSemiringOps B relation') (f : A → B)
    (p : List A) (y : B) : B :=
  List.rec (motive := fun _ => B) S.zero (fun a _ value => S.add (f a) (S.mul y value)) p

/-- The value of a polynomial at an element of its coefficient semiring. -/
def eval (p : List A) (x : A) : A := aeval R (fun a => a) p x

/-- The sum of two polynomials. -/
def add (p q : List A) : List A :=
  List.rec (motive := fun _ => List A → List A) (fun q => q)
    (fun a p rest q => List.rec (motive := fun _ => List A) (List.cons a p)
      (fun b q _ => List.cons (R.add a b) (rest q)) q) p q

/-- The polynomial with every coefficient multiplied by `c`. -/
def smul (c : A) (p : List A) : List A :=
  List.rec (motive := fun _ => List A) List.nil (fun a _ rest => List.cons (R.mul c a) rest) p

/-- The product of two polynomials. -/
def mul (p q : List A) : List A :=
  List.rec (motive := fun _ => List A) List.nil
    (fun a _ rest => add R (smul R a q) (List.cons R.zero rest)) p

/-- A constant polynomial. -/
def C (c : A) : List A := List.cons c List.nil

/-- The polynomial `X`. -/
def X : List A := List.cons R.zero (List.cons R.one List.nil)

/-- The operations of the semiring of polynomials. -/
def poly : CommSemiringOps (List A) (Same R) where
  constant := fun flag => C (R.constant flag)
  add := add R
  mul := mul R

variable {R}

section Evaluation

variable {B : Type v} {relation' : B → B → Prop} {S : CommSemiringOps B relation'}
variable {f : A → B}

/-- A list whose coefficients are all zero has value zero. -/
theorem aeval_eq_zero (lawS : S.Laws) (hf : R.IsHom S f) {p : List A}
    (h : ∀ k, R.eqv (coeff R p k) R.zero) (y : B) : S.eqv (aeval S f p y) S.zero :=
  List.rec (motive := fun p => (∀ k, R.eqv (coeff R p k) R.zero) →
      S.eqv (aeval S f p y) S.zero)
    (fun _ => lawS.refl S.zero)
    (fun _ _ ih h => lawS.add_eq_zero (lawS.trans (hf.congr (h Nat.zero)) hf.map_zero)
      (lawS.mul_of_right_zero y (ih (fun k => h k.succ)))) p h

/-- The value of a polynomial does not depend on the list chosen for it, and it respects the
comparison of points. -/
theorem aeval_congr (law : R.Laws) (lawS : S.Laws) (hf : R.IsHom S f) {p q : List A}
    (h : Same R p q) {x y : B} (hxy : S.eqv x y) :
    S.eqv (aeval S f p x) (aeval S f q y) :=
  List.rec (motive := fun p => ∀ q, Same R p q → S.eqv (aeval S f p x) (aeval S f q y))
    (fun _ h => lawS.symm (aeval_eq_zero lawS hf (fun k => law.symm (h k)) y))
    (fun a p ih q => List.rec
      (motive := fun q => Same R (List.cons a p) q →
        S.eqv (aeval S f (List.cons a p) x) (aeval S f q y))
      (fun h => aeval_eq_zero lawS hf h x)
      (fun _ q _ h => lawS.add_congr (hf.congr (h Nat.zero))
        (lawS.mul_congr hxy (ih q (fun k => h k.succ)))) q) p q h

/-- Two maps of the coefficients that agree pointwise give the same values. -/
theorem aeval_congr_map (lawS : S.Laws) {g : A → B} (h : ∀ a, S.eqv (f a) (g a))
    (p : List A) (y : B) : S.eqv (aeval S f p y) (aeval S g p y) :=
  List.rec (motive := fun p => S.eqv (aeval S f p y) (aeval S g p y)) (lawS.refl S.zero)
    (fun a _ ih => lawS.add_congr (h a) (lawS.mul_left y ih)) p

/-- A homomorphism commutes with the evaluation of polynomials. -/
theorem aeval_hom {D : Type w} {relation'' : D → D → Prop} {T : CommSemiringOps D relation''}
    (lawT : T.Laws) {g : B → D} (hg : S.IsHom T g) (p : List A) (y : B) :
    T.eqv (g (aeval S f p y)) (aeval T (fun a => g (f a)) p (g y)) :=
  List.rec (motive := fun p =>
      T.eqv (g (aeval S f p y)) (aeval T (fun a => g (f a)) p (g y))) hg.map_zero
    (fun a p ih => lawT.trans (hg.map_add (f a) (S.mul y (aeval S f p y)))
      (lawT.add_left (g (f a)) (lawT.trans (hg.map_mul y (aeval S f p y))
        (lawT.mul_left (g y) ih)))) p

end Evaluation

end Omega.CoeffList
