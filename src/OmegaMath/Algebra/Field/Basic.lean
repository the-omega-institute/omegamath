/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Data.FiniteRatio.Order

/-!
Omega original.

Fields over the commutative ring interface: an inverse that respects the coefficient relation and
cancels every nonzero element. Whether an element is zero is a separate, visible hypothesis.
-/

noncomputable section

@[expose] public section

namespace Omega

namespace CommRingOps

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)

/-- Every element is either zero or nonzero. This proposition allows a proof to split into cases; it
gives no Boolean test for zero. -/
def DecidableZero : Prop := ∀ x : A, Or (r.eqv x r.zero) (Not (r.eqv x r.zero))

variable {r}

/-- Two elements are related exactly when their difference is zero. -/
theorem Laws.sub_eq_zero_iff (law : r.Laws) {x y : A} :
    Iff (r.eqv (r.sub x y) r.zero) (r.eqv x y) :=
  have move : r.eqv (r.add (r.sub x y) y) x :=
    law.trans (law.add_assoc x (r.neg y) y)
      (law.trans (law.add_congr (law.refl x)
        (law.trans (law.add_comm (r.neg y) y) (law.add_neg y))) (law.add_zero x))
  Iff.intro
    (fun h => law.trans (law.symm move) (law.trans (law.add_congr h (law.refl y)) (law.zero_add y)))
    (fun h => law.trans (law.sub_congr h (law.refl y)) (law.add_neg y))

/-- When zero is decidable, any two elements are either related or not. -/
theorem DecidableZero.eqv_or_not (dec : r.DecidableZero) (law : r.Laws) (x y : A) :
    Or (r.eqv x y) (Not (r.eqv x y)) :=
  (dec (r.sub x y)).elim (fun h => Or.inl (law.sub_eq_zero_iff.mp h))
    (fun h => Or.inr (fun e => h (law.sub_eq_zero_iff.mpr e)))

end CommRingOps

/-- The operations of a field: those of a commutative ring and an inverse. The inverse of zero is
unspecified. -/
structure FieldOps (A : Type) (relation : A → A → Prop) where
  ring : CommRingOps A relation
  inv : A → A

namespace FieldOps

variable {A : Type} {relation : A → A → Prop} (f : FieldOps A relation)

/-- The field laws up to the relation: the commutative ring laws, an inverse that respects the
relation, one different from zero, and the cancellation of nonzero elements. -/
structure Laws : Prop where
  ring : f.ring.Laws
  inv_congr : ∀ {x y : A}, f.ring.eqv x y → f.ring.eqv (f.inv x) (f.inv y)
  one_ne_zero : Not (f.ring.eqv f.ring.one f.ring.zero)
  mul_inv : ∀ {x : A}, Not (f.ring.eqv x f.ring.zero) →
    f.ring.eqv (f.ring.mul x (f.inv x)) f.ring.one

namespace Laws

variable {f} (law : f.Laws)
include law

/-- Every element with a multiplicative inverse is nonzero. -/
theorem ne_zero_of_mul_eq_one {x y : A} (h : f.ring.eqv (f.ring.mul x y) f.ring.one) :
    Not (f.ring.eqv x f.ring.zero) := fun e =>
  law.one_ne_zero (law.ring.trans (law.ring.symm h)
    (law.ring.trans (law.ring.mul_congr e (law.ring.refl y)) (law.ring.zero_mul y)))

/-- A nonzero left factor may be cancelled. -/
theorem mul_left_cancel {a x y : A} (ha : Not (f.ring.eqv a f.ring.zero))
    (h : f.ring.eqv (f.ring.mul a x) (f.ring.mul a y)) : f.ring.eqv x y :=
  have undo (t : A) : f.ring.eqv (f.ring.mul (f.inv a) (f.ring.mul a t)) t :=
    law.ring.trans (law.ring.symm (law.ring.mul_assoc (f.inv a) a t))
      (law.ring.trans (law.ring.mul_congr
        (law.ring.trans (law.ring.mul_comm (f.inv a) a) (law.mul_inv ha)) (law.ring.refl t))
        (law.ring.one_mul t))
  law.ring.trans (law.ring.symm (undo x))
    (law.ring.trans (law.ring.mul_congr (law.ring.refl (f.inv a)) h) (undo y))

/-- A factor of a zero product is zero when the other factor is nonzero. -/
theorem eq_zero_of_mul {a x : A} (ha : Not (f.ring.eqv a f.ring.zero))
    (h : f.ring.eqv (f.ring.mul a x) f.ring.zero) : f.ring.eqv x f.ring.zero :=
  law.mul_left_cancel ha (law.ring.trans h (law.ring.symm (law.ring.mul_zero a)))

/-- A product of nonzero elements is nonzero. -/
theorem mul_ne_zero {x y : A} (hx : Not (f.ring.eqv x f.ring.zero))
    (hy : Not (f.ring.eqv y f.ring.zero)) : Not (f.ring.eqv (f.ring.mul x y) f.ring.zero) :=
  fun h => hy (law.eq_zero_of_mul hx h)

/-- The inverse of a nonzero element is nonzero. -/
theorem inv_ne_zero {x : A} (h : Not (f.ring.eqv x f.ring.zero)) :
    Not (f.ring.eqv (f.inv x) f.ring.zero) :=
  law.ne_zero_of_mul_eq_one (law.ring.trans (law.ring.mul_comm (f.inv x) x) (law.mul_inv h))

/-- A product is zero exactly when a factor is zero, once zero is decidable. -/
theorem mul_eq_zero_iff (dec : f.ring.DecidableZero) {x y : A} :
    Iff (f.ring.eqv (f.ring.mul x y) f.ring.zero)
      (Or (f.ring.eqv x f.ring.zero) (f.ring.eqv y f.ring.zero)) :=
  Iff.intro
    (fun h => (dec x).elim Or.inl (fun hx => Or.inr (law.eq_zero_of_mul hx h)))
    (Or.rec
      (fun h => law.ring.trans (law.ring.mul_congr h (law.ring.refl y)) (law.ring.zero_mul y))
      (fun h => law.ring.trans (law.ring.mul_congr (law.ring.refl x) h) (law.ring.mul_zero x)))

/-- Only zero has square zero, once zero is decidable. -/
theorem eq_zero_of_square (dec : f.ring.DecidableZero) {x : A}
    (h : f.ring.eqv (f.ring.square x) f.ring.zero) : f.ring.eqv x f.ring.zero :=
  ((law.mul_eq_zero_iff dec).mp h).elim (fun e => e) (fun e => e)

end Laws
end FieldOps

/-- The field of finite ratios. -/
def rationalField : FieldOps FiniteRatio FiniteRatio.Equivalent := ⟨rationalRing, FiniteRatio.inv⟩

/-- The finite ratios satisfy the field laws. -/
theorem rationalFieldLaws : rationalField.Laws where
  ring := rationalRingLaws
  inv_congr := FiniteRatio.inv_congr
  one_ne_zero := FiniteRatio.ne_zero_of_pos FiniteRatio.zero_lt_one
  mul_inv := FiniteRatio.mul_inv_cancel_of_ne

/-- Every finite ratio is either zero or nonzero. -/
theorem rationalRing_decidableZero : rationalRing.DecidableZero :=
  fun x => FiniteRatio.equivalent_or_not x FiniteRatio.zero

end Omega
