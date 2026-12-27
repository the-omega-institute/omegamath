/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.Ring.Basic

/-!
Omega original.

Division rings, not assumed commutative: rings with one different from zero in which every nonzero
element has a left inverse. The left inverse is then also a right inverse.
-/

noncomputable section

@[expose] public section

namespace Omega.RingOps

variable {A : Type u} {relation : A → A → Prop} {R : RingOps A relation}

/-- One differs from zero, and every nonzero element has a left inverse. Multiplication need not
be commutative. -/
def IsDivision (R : RingOps A relation) : Prop :=
  And (Not (R.eqv R.one R.zero))
    (∀ a, Not (R.eqv a R.zero) → Exists fun b => R.eqv (R.mul b a) R.one)

/-- Multiplying by a left inverse undoes a multiplication from the left. -/
theorem Laws.inverse_mul_cancel (law : R.Laws) {a b : A} (h : R.eqv (R.mul b a) R.one) (x : A) :
    R.eqv (R.mul b (R.mul a x)) x :=
  law.trans (law.symm (law.mul_assoc b a x)) (law.trans (law.mul_right h x) (law.one_mul x))

namespace IsDivision

variable (law : R.Laws) (div : R.IsDivision)
include law div

/-- In a division ring every nonzero element has a right inverse. -/
theorem right_inverse {a : A} (h : Not (R.eqv a R.zero)) :
    Exists fun b => R.eqv (R.mul a b) R.one :=
  let ⟨b, hb⟩ := div.right a h
  have nonzero : Not (R.eqv b R.zero) := fun z =>
    div.left (law.symm_trans hb (law.trans (law.mul_right z a) (law.zero_mul a)))
  let ⟨c, hc⟩ := div.right b nonzero
  have same : R.eqv c a := law.symm_trans
    (law.trans (law.mul_assoc c b a) (law.trans (law.mul_left c hb) (law.mul_one c)))
    (law.trans (law.mul_right hc a) (law.one_mul a))
  ⟨b, law.trans (law.mul_right (law.symm same) b) hc⟩

/-- A nonzero right factor can be cancelled. -/
theorem cancel_right {a b c : A} (h : Not (R.eqv c R.zero))
    (e : R.eqv (R.mul a c) (R.mul b c)) : R.eqv a b :=
  let ⟨d, hd⟩ := right_inverse law div h
  have back (x : A) : R.eqv (R.mul (R.mul x c) d) x :=
    law.trans (law.mul_assoc x c d) (law.trans (law.mul_left x hd) (law.mul_one x))
  law.symm_trans (back a) (law.trans (law.mul_right e d) (back b))

/-- A product with a nonzero right factor is zero only if its left factor is zero. -/
theorem eq_zero_of_mul {a c : A} (h : Not (R.eqv c R.zero)) (e : R.eqv (R.mul a c) R.zero) :
    R.eqv a R.zero :=
  cancel_right law div h (law.trans e (law.symm (law.zero_mul c)))

/-- A product with a nonzero left factor is zero only if its right factor is zero. -/
theorem right_eq_zero_of_mul {a c : A} (h : Not (R.eqv a R.zero))
    (e : R.eqv (R.mul a c) R.zero) : R.eqv c R.zero :=
  let ⟨b, hb⟩ := div.right a h
  law.symm_trans (law.inverse_mul_cancel hb c) (law.trans (law.mul_left b e) (law.mul_zero b))

end IsDivision

/-- The ring with the same elements and the factors of every product exchanged. -/
def opposite (R : RingOps A relation) : RingOps A relation :=
  ⟨R.constant, R.add, fun a b => R.mul b a, R.neg⟩

/-- The opposite of a ring is a ring. -/
theorem Laws.opposite (law : R.Laws) : R.opposite.Laws :=
  ⟨law.left, ⟨law.right.left.left, fun _ _ _ _ h g => law.mul_congr g h⟩,
    law.right.right.left,
    ⟨fun a b c => law.symm (law.mul_assoc c b a), law.mul_one, law.one_mul⟩,
    fun a b c => law.add_mul b c a, fun a b c => law.mul_add c a b⟩

/-- The opposite of a division ring is a division ring. -/
theorem IsDivision.opposite (law : R.Laws) (div : R.IsDivision) : R.opposite.IsDivision :=
  ⟨div.left, fun _ h => right_inverse law div h⟩

end Omega.RingOps
