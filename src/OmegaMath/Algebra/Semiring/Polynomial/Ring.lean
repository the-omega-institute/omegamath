/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Semiring.Polynomial.Semiring

/-!
Omega original.

Polynomials over a commutative ring, given by their coefficient lists and compared coefficient by
coefficient, form a commutative ring. Evaluation at a point respects negatives and differences.
-/

noncomputable section

@[expose] public section

namespace Omega

namespace CommSemiringOps.IsHom

variable {A B : Type} {relation : A → A → Prop} {relation' : B → B → Prop}
variable {r : CommRingOps A relation} {s : CommRingOps B relation'} {f : A → B}
variable (hf : r.toCommSemiringOps.IsHom s.toCommSemiringOps f) (law : r.Laws) (lawS : s.Laws)
include hf law lawS

/-- A homomorphism of semirings between commutative rings preserves negatives. -/
theorem map_neg (a : A) : s.eqv (f (r.neg a)) (s.neg (f a)) :=
  lawS.eq_neg_of_add_eq_zero (lawS.trans (lawS.symm (hf.map_add a (r.neg a)))
    (lawS.trans (hf.congr (law.add_neg a)) hf.map_zero))

/-- A homomorphism of semirings between commutative rings preserves differences. -/
theorem map_sub (a b : A) : s.eqv (f (r.sub a b)) (s.sub (f a) (f b)) :=
  lawS.trans (hf.map_add a (r.neg b))
    (lawS.add_congr (lawS.refl (f a)) (hf.map_neg law lawS b))

end CommSemiringOps.IsHom

namespace CoeffList

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)

/-- The polynomial with all coefficients negated. -/
def neg (p : List A) : List A :=
  List.rec (motive := fun _ => List A) List.nil (fun a _ rest => List.cons (r.neg a) rest) p

/-- The operations of the ring of polynomials over a commutative ring. -/
def polyRing : CommRingOps (List A) (Same r.toCommSemiringOps) where
  constant := fun flag => C (r.constant flag)
  add := add r.toCommSemiringOps
  mul := mul r.toCommSemiringOps
  neg := neg r

/-- The ring of polynomials, without its negatives, is the semiring of polynomials. -/
theorem polyRing_toCommSemiringOps :
    Eq (polyRing r).toCommSemiringOps (poly r.toCommSemiringOps) := rfl

variable {r} (law : r.Laws)
include law

/-- The coefficients of the negative are the negatives of the coefficients. -/
theorem coeff_neg (p : List A) (k : Nat) :
    r.eqv (coeff r.toCommSemiringOps (neg r p) k) (r.neg (coeff r.toCommSemiringOps p k)) :=
  List.rec (motive := fun p => ∀ k,
      r.eqv (coeff r.toCommSemiringOps (neg r p) k) (r.neg (coeff r.toCommSemiringOps p k)))
    (fun _ => law.symm law.neg_zero)
    (fun a p ih k => Nat.rec
      (motive := fun k => r.eqv (coeff r.toCommSemiringOps (neg r (List.cons a p)) k)
        (r.neg (coeff r.toCommSemiringOps (List.cons a p) k)))
      (law.refl (r.neg a)) (fun k _ => ih k) k) p k

/-- The coefficients of a difference are the differences of the coefficients. -/
theorem coeff_sub (p q : List A) (k : Nat) :
    r.eqv (coeff r.toCommSemiringOps ((polyRing r).sub p q) k)
      (r.sub (coeff r.toCommSemiringOps p k) (coeff r.toCommSemiringOps q k)) :=
  law.trans (coeff_add law.toCommSemiringLaws p (neg r q) k)
    (law.add_congr (law.refl _) (coeff_neg law q k))

/-- The polynomials over a commutative ring form a commutative ring. -/
theorem polyRingLaws : (polyRing r).Laws :=
  have semi := polyLaws law.toCommSemiringLaws
  CommRingOps.Laws.intro (r := polyRing r)
    semi.refl
    (fun h => semi.symm h)
    (fun h g => semi.trans h g)
    (fun h g => semi.add_congr h g)
    (fun h g => semi.mul_congr h g)
    (fun {p q} h k => law.trans (coeff_neg law p k)
      (law.trans (law.neg_congr (h k)) (law.symm (coeff_neg law q k))))
    semi.add_comm semi.add_assoc semi.add_zero
    (fun p k => law.trans (coeff_sub law p p k) (law.trans (law.add_neg _)
      (Nat.rec (motive := fun k =>
          r.eqv r.zero (coeff r.toCommSemiringOps (C (r.constant .false)) k))
        (law.refl r.zero) (fun _ _ => law.refl r.zero) k)))
    semi.mul_comm semi.mul_assoc semi.mul_one semi.mul_zero semi.mul_add

/-- The constant polynomials embed a commutative ring into its ring of polynomials. -/
theorem C_isRingHom :
    r.toCommSemiringOps.IsHom (polyRing r).toCommSemiringOps C :=
  C_isHom law.toCommSemiringLaws

section Evaluation

variable {B : Type} {relation' : B → B → Prop} {s : CommRingOps B relation'} (lawS : s.Laws)
variable {f : A → B} (hf : r.toCommSemiringOps.IsHom s.toCommSemiringOps f)
include lawS hf

/-- Evaluation at a point, with the coefficients mapped by a homomorphism, is a homomorphism from
the ring of polynomials. -/
theorem aeval_isRingHom (y : B) : (polyRing r).toCommSemiringOps.IsHom s.toCommSemiringOps
    (fun p => aeval s.toCommSemiringOps f p y) :=
  aeval_isHom law.toCommSemiringLaws lawS.toCommSemiringLaws hf y

/-- The value of the negative is the negative of the value. -/
theorem aeval_neg (p : List A) (y : B) :
    s.eqv (aeval s.toCommSemiringOps f (neg r p) y)
      (s.neg (aeval s.toCommSemiringOps f p y)) :=
  (aeval_isRingHom law lawS hf y).map_neg (r := polyRing r) (polyRingLaws law) lawS p

/-- The value of a difference is the difference of the values. -/
theorem aeval_sub (p q : List A) (y : B) :
    s.eqv (aeval s.toCommSemiringOps f ((polyRing r).sub p q) y)
      (s.sub (aeval s.toCommSemiringOps f p y) (aeval s.toCommSemiringOps f q y)) :=
  (aeval_isRingHom law lawS hf y).map_sub (r := polyRing r) (polyRingLaws law) lawS p q

end Evaluation

/-- Evaluation at a point of the ring is a homomorphism from the ring of polynomials. -/
theorem eval_isRingHom (x : A) : (polyRing r).toCommSemiringOps.IsHom r.toCommSemiringOps
    (fun p => eval r.toCommSemiringOps p x) :=
  aeval_isRingHom law law (r.toCommSemiringOps.isHom_id law.toCommSemiringLaws) x

end CoeffList

end Omega
