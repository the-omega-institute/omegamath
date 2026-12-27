/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.QuadraticExt.Ring

/-!
Omega original.

The field with two elements: exclusive or as addition and "and" as multiplication.
-/

noncomputable section

@[expose] public section

namespace Omega

/-- The two elements of the prime field of characteristic two. -/
inductive F2 : Type where
  | zero | one

namespace F2

/-- The Boolean value of an element. -/
def toBool : F2 → Bool := F2.rec .false .true

/-- The element with a given Boolean value. -/
def ofBool : Bool → F2 := Bool.rec .zero .one

/-- Addition, exclusive or on the Boolean values. -/
def add (a b : F2) : F2 :=
  F2.rec (motive := fun _ => F2 → F2) (fun b => b) (F2.rec .one .zero) a b

/-- Multiplication, "and" on the Boolean values. -/
def mul (a b : F2) : F2 :=
  F2.rec (motive := fun _ => F2 → F2) (fun _ => .zero) (fun b => b) a b

/-- Negation, the identity in characteristic two. -/
def neg (a : F2) : F2 := a

/-- The Boolean equality test. -/
def beq (a b : F2) : Bool :=
  F2.rec (motive := fun _ => F2 → Bool) (F2.rec .true .false) (F2.rec .false .true) a b

/-- Reading the Boolean value and rebuilding the element returns it. -/
theorem ofBool_toBool (a : F2) : Eq (ofBool a.toBool) a :=
  F2.rec rfl rfl a

/-- Building an element and reading its Boolean value returns the value. -/
theorem toBool_ofBool (b : Bool) : Eq (ofBool b).toBool b :=
  Bool.rec rfl rfl b

/-- The two elements are different. -/
theorem zero_ne_one : Not (Eq zero one) :=
  fun h => Bool.ne_false_of_eq_true (congrArg toBool h) rfl

/-- The Boolean test decides equality. -/
theorem beq_eq_true_iff (a b : F2) : Iff (Eq (beq a b) .true) (Eq a b) :=
  have no {p : Prop} (h : Eq Bool.false Bool.true) : p :=
    False.elim (Bool.ne_false_of_eq_true h rfl)
  Iff.intro
    (F2.rec (motive := fun a => ∀ b, Eq (beq a b) .true → Eq a b)
      (F2.rec (fun _ => rfl) no) (F2.rec no (fun _ => rfl)) a b)
    (fun h => Eq.subst (motive := fun b => Eq (beq a b) .true) h
      (F2.rec (motive := fun a => Eq (beq a a) .true) rfl rfl a))

/-- Equality of two elements is decidable. -/
def decEq (a b : F2) : Decidable (Eq a b) :=
  Bool.rec (motive := fun t => Eq (beq a b) t → Decidable (Eq a b))
    (fun h => .isFalse (fun e =>
      Bool.ne_false_of_eq_true ((beq_eq_true_iff a b).mpr e) h))
    (fun h => .isTrue ((beq_eq_true_iff a b).mp h)) (beq a b) rfl

/-- Addition is commutative. -/
theorem add_comm (a b : F2) : Eq (a.add b) (b.add a) :=
  F2.rec (motive := fun a => ∀ b, Eq (add a b) (add b a))
    (F2.rec rfl rfl) (F2.rec rfl rfl) a b

/-- Addition is associative. -/
theorem add_assoc (a b c : F2) : Eq ((a.add b).add c) (a.add (b.add c)) :=
  F2.rec (motive := fun a => ∀ b c, Eq (add (add a b) c) (add a (add b c)))
    (fun _ _ => rfl)
    (F2.rec (fun _ => rfl) (F2.rec rfl rfl)) a b c

/-- Zero is neutral for addition. -/
theorem add_zero (a : F2) : Eq (a.add zero) a :=
  F2.rec rfl rfl a

/-- Every element is its own negative. -/
theorem add_self (a : F2) : Eq (a.add a) zero :=
  F2.rec rfl rfl a

/-- Multiplication is commutative. -/
theorem mul_comm (a b : F2) : Eq (a.mul b) (b.mul a) :=
  F2.rec (motive := fun a => ∀ b, Eq (mul a b) (mul b a))
    (F2.rec rfl rfl) (F2.rec rfl rfl) a b

/-- Multiplication is associative. -/
theorem mul_assoc (a b c : F2) : Eq ((a.mul b).mul c) (a.mul (b.mul c)) :=
  F2.rec (motive := fun a => Eq (mul (mul a b) c) (mul a (mul b c))) rfl rfl a

/-- One is neutral for multiplication. -/
theorem mul_one (a : F2) : Eq (a.mul one) a :=
  F2.rec rfl rfl a

/-- A product with zero is zero. -/
theorem mul_zero (a : F2) : Eq (a.mul zero) zero :=
  F2.rec rfl rfl a

/-- Multiplication distributes over addition. -/
theorem mul_add (a b c : F2) : Eq (a.mul (b.add c)) ((a.mul b).add (a.mul c)) :=
  F2.rec (motive := fun a => Eq (mul a (add b c)) (add (mul a b) (mul a c))) rfl rfl a

/-- Every element is equal to its square. -/
theorem mul_self (a : F2) : Eq (a.mul a) a :=
  F2.rec rfl rfl a

/-- The inverse, which fixes both elements. -/
def inv (a : F2) : F2 := a

/-- An element is nonzero exactly when its product with its inverse is one. -/
theorem mul_inv_iff (a : F2) : Iff (Eq (a.mul a.inv) one) (Not (Eq a zero)) :=
  F2.rec (motive := fun a => Iff (Eq (mul a (inv a)) one) (Not (Eq a zero)))
    (Iff.intro (fun h => False.elim (zero_ne_one h)) (fun h => False.elim (h rfl)))
    (Iff.intro (fun _ h => zero_ne_one h.symm) (fun _ => rfl)) a

/-- The commutative ring operations of the field with two elements. -/
def ring : CommRingOps F2 Eq := ⟨ofBool, add, mul, neg⟩

/-- The field with two elements satisfies the commutative ring laws. -/
theorem ringLaws : ring.Laws :=
  CommRingOps.Laws.intro (r := ring) Eq.refl Eq.symm Eq.trans (Eq.map₂ add) (Eq.map₂ mul)
    (congrArg neg) add_comm add_assoc add_zero add_self mul_comm mul_assoc mul_one mul_zero
    mul_add

end F2
end Omega
