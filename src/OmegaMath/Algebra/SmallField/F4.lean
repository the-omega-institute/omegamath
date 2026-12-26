/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaInit.Data.Nat.Basic
public import OmegaMath.Algebra.SmallField.F2

/-!
Omega original.

The field with four elements. An element is named by its code: `two` is a root `ω` of
`ω² = ω + 1`, and `three` is `ω + 1`. The code is `2 * high + low` for a pair of bits, and
addition is exclusive or on both bits.
-/

noncomputable section

@[expose] public section

namespace Omega

/-- The four elements `0`, `1`, `ω` and `ω + 1`, named by their codes. -/
inductive F4 : Type where
  | zero | one | two | three

namespace F4

/-- Addition, exclusive or on both bits. -/
def add (a b : F4) : F4 :=
  F4.rec (motive := fun _ => F4 → F4) (fun b => b)
    (F4.rec .one .zero .three .two)
    (F4.rec .two .three .zero .one)
    (F4.rec .three .two .one .zero) a b

/-- Multiplication, determined by `ω² = ω + 1`. -/
def mul (a b : F4) : F4 :=
  F4.rec (motive := fun _ => F4 → F4) (fun _ => .zero) (fun b => b)
    (F4.rec .zero .two .three .one)
    (F4.rec .zero .three .one .two) a b

/-- Negation, the identity in characteristic two. -/
def neg (a : F4) : F4 := a

/-- The inverse of a nonzero element; zero is sent to zero. -/
def inv : F4 → F4 := F4.rec .zero .one .three .two

/-- The numerical code of an element. -/
def code : F4 → Nat := F4.rec 0 1 2 3

/-- The high bit, worth two in the code. -/
def high : F4 → Bool := F4.rec .false .false .true .true

/-- The low bit, worth one in the code. -/
def low : F4 → Bool := F4.rec .false .true .false .true

/-- The element with a given high bit and low bit. -/
def ofBits (g p : Bool) : F4 :=
  Bool.rec (motive := fun _ => F4) (Bool.rec .zero .one p) (Bool.rec .two .three p) g

/-- The Boolean equality test. -/
def beq (a b : F4) : Bool :=
  F4.rec (motive := fun _ => F4 → Bool)
    (F4.rec .true .false .false .false)
    (F4.rec .false .true .false .false)
    (F4.rec .false .false .true .false)
    (F4.rec .false .false .false .true) a b

/-- The test whether a Boolean property holds for all four elements. -/
def all (p : F4 → Bool) : Bool :=
  (p zero).and ((p one).and ((p two).and (p three)))

private theorem both {a b : Bool} : Eq (a.and b) .true → And (Eq a .true) (Eq b .true) :=
  Bool.rec (motive := fun a => Eq (a.and b) .true → And (Eq a .true) (Eq b .true))
    (fun h => False.elim (Bool.ne_false_of_eq_true h rfl)) (fun h => And.intro rfl h) a

/-- The Boolean test holds exactly when the property holds for every element. -/
theorem all_eq_true_iff (p : F4 → Bool) : Iff (Eq (all p) .true) (∀ a, Eq (p a) .true) :=
  Iff.intro
    (fun h =>
      have h₀ := both h
      have h₁ := both h₀.right
      have h₂ := both h₁.right
      F4.rec h₀.left h₁.left h₂.left h₂.right)
    (fun h =>
      have join {a b : Bool} (ha : Eq a .true) (hb : Eq b .true) : Eq (a.and b) .true :=
        Eq.map₂ Bool.and ha hb
      join (h zero) (join (h one) (join (h two) (h three))))

/-- The Boolean test decides equality. -/
theorem beq_eq_true_iff (a b : F4) : Iff (Eq (beq a b) .true) (Eq a b) :=
  have no {p : Prop} (h : Eq Bool.false Bool.true) : p :=
    False.elim (Bool.ne_false_of_eq_true h rfl)
  Iff.intro
    (F4.rec (motive := fun a => ∀ b, Eq (beq a b) .true → Eq a b)
      (F4.rec (fun _ => rfl) no no no) (F4.rec no (fun _ => rfl) no no)
      (F4.rec no no (fun _ => rfl) no) (F4.rec no no no (fun _ => rfl)) a b)
    (fun h => Eq.subst (motive := fun b => Eq (beq a b) .true) h
      (F4.rec (motive := fun a => Eq (beq a a) .true) rfl rfl rfl rfl a))

/-- Equality of two elements is decidable. -/
def decEq (a b : F4) : Decidable (Eq a b) :=
  Bool.rec (motive := fun t => Eq (beq a b) t → Decidable (Eq a b))
    (fun h => .isFalse (fun e =>
      Bool.ne_false_of_eq_true ((beq_eq_true_iff a b).mpr e) h))
    (fun h => .isTrue ((beq_eq_true_iff a b).mp h)) (beq a b) rfl

/-- Two unary operations agree when the equality test succeeds on every element. -/
theorem eq_of_all {f g : F4 → F4}
    (h : Eq (all (fun a => beq (f a) (g a))) .true) (a : F4) : Eq (f a) (g a) :=
  (beq_eq_true_iff _ _).mp ((all_eq_true_iff _).mp h a)

/-- Two binary operations agree when the equality test succeeds on every pair. -/
theorem eq_of_all₂ {f g : F4 → F4 → F4}
    (h : Eq (all (fun a => all (fun b => beq (f a b) (g a b)))) .true) (a b : F4) :
    Eq (f a b) (g a b) :=
  eq_of_all ((all_eq_true_iff (fun a => all (fun b => beq (f a b) (g a b)))).mp h a) b

/-- Two ternary operations agree when the equality test succeeds on every triple. -/
theorem eq_of_all₃ {f g : F4 → F4 → F4 → F4}
    (h : Eq (all (fun a => all (fun b => all (fun c => beq (f a b c) (g a b c))))) .true)
    (a b c : F4) : Eq (f a b c) (g a b c) :=
  eq_of_all₂ ((all_eq_true_iff
    (fun a => all (fun b => all (fun c => beq (f a b c) (g a b c))))).mp h a) b c

/-- Addition is commutative. -/
theorem add_comm : ∀ a b : F4, Eq (a.add b) (b.add a) :=
  eq_of_all₂ (f := add) (g := fun a b => add b a) rfl

/-- Addition is associative. -/
theorem add_assoc : ∀ a b c : F4, Eq ((a.add b).add c) (a.add (b.add c)) :=
  eq_of_all₃ (f := fun a b c => add (add a b) c) (g := fun a b c => add a (add b c)) rfl

/-- Zero is a right neutral element for addition. -/
theorem add_zero (a : F4) : Eq (a.add zero) a :=
  F4.rec rfl rfl rfl rfl a

/-- Zero is a left neutral element for addition. -/
theorem zero_add (a : F4) : Eq (zero.add a) a := rfl

/-- Every element is its own negative. -/
theorem add_self (a : F4) : Eq (a.add a) zero :=
  F4.rec rfl rfl rfl rfl a

/-- Adding the same element twice changes nothing. -/
theorem add_add_self (a b : F4) : Eq ((a.add b).add b) a :=
  (add_assoc a b b).trans ((congrArg (add a) (add_self b)).trans (add_zero a))

/-- Multiplication is commutative. -/
theorem mul_comm : ∀ a b : F4, Eq (a.mul b) (b.mul a) :=
  eq_of_all₂ (f := mul) (g := fun a b => mul b a) rfl

/-- Multiplication is associative. -/
theorem mul_assoc : ∀ a b c : F4, Eq ((a.mul b).mul c) (a.mul (b.mul c)) :=
  eq_of_all₃ (f := fun a b c => mul (mul a b) c) (g := fun a b c => mul a (mul b c)) rfl

/-- One is a right neutral element for multiplication. -/
theorem mul_one (a : F4) : Eq (a.mul one) a :=
  F4.rec rfl rfl rfl rfl a

/-- One is a left neutral element for multiplication. -/
theorem one_mul (a : F4) : Eq (one.mul a) a := rfl

/-- A product with zero on the right is zero. -/
theorem mul_zero (a : F4) : Eq (a.mul zero) zero :=
  F4.rec rfl rfl rfl rfl a

/-- A product with zero on the left is zero. -/
theorem zero_mul (a : F4) : Eq (zero.mul a) zero := rfl

/-- Multiplication distributes over addition. -/
theorem mul_add : ∀ a b c : F4, Eq (a.mul (b.add c)) ((a.mul b).add (a.mul c)) :=
  eq_of_all₃ (f := fun a b c => mul a (add b c))
    (g := fun a b c => add (mul a b) (mul a c)) rfl

/-- The commutative ring operations of the field with four elements. -/
def ring : CommRingOps F4 Eq := ⟨Bool.rec zero one, add, mul, neg⟩

/-- The field with four elements satisfies the commutative ring laws. -/
theorem ringLaws : ring.Laws :=
  CommRingOps.Laws.intro (r := ring) Eq.refl Eq.symm Eq.trans (Eq.map₂ add) (Eq.map₂ mul)
    (congrArg neg) add_comm add_assoc add_zero add_self mul_comm mul_assoc mul_one mul_zero
    mul_add

private theorem ne_of_beq {a b : F4} (h : Eq (beq a b) .false) : Not (Eq a b) :=
  fun e => Bool.ne_false_of_eq_true ((beq_eq_true_iff a b).mpr e) h

/-- Zero and one are different. -/
theorem zero_ne_one : Not (Eq zero one) := ne_of_beq rfl

/-- An element is nonzero exactly when its product with its inverse is one. -/
theorem mul_inv_iff (a : F4) : Iff (Eq (a.mul a.inv) one) (Not (Eq a zero)) :=
  F4.rec (motive := fun a => Iff (Eq (mul a (inv a)) one) (Not (Eq a zero)))
    (Iff.intro (fun h => False.elim (zero_ne_one h)) (fun h => False.elim (h rfl)))
    (Iff.intro (fun _ => ne_of_beq rfl) (fun _ => rfl))
    (Iff.intro (fun _ => ne_of_beq rfl) (fun _ => rfl))
    (Iff.intro (fun _ => ne_of_beq rfl) (fun _ => rfl)) a

/-- A product is zero exactly when one of its factors is zero. -/
theorem mul_eq_zero_iff (a b : F4) :
    Iff (Eq (a.mul b) zero) (Or (Eq a zero) (Eq b zero)) :=
  have cancel (a : F4) (unit : Eq (mul a (inv a)) one) (h : Eq (mul a b) zero) : Eq b zero :=
    (congrArg (fun t => mul t b) ((mul_comm a.inv a).trans unit).symm).trans
      ((mul_assoc a.inv a b).trans ((congrArg (mul a.inv) h).trans (mul_zero a.inv)))
  Iff.intro
    (F4.rec (motive := fun a => Eq (mul a b) zero → Or (Eq a zero) (Eq b zero))
      (fun _ => Or.inl rfl) (fun h => Or.inr h) (fun h => Or.inr (cancel two rfl h))
      (fun h => Or.inr (cancel three rfl h)) a)
    (Or.rec (fun h => congrArg (fun t => mul t b) h)
      (fun h => (congrArg (mul a) h).trans (mul_zero a)))

/-- The only elements equal to their square are zero and one. -/
theorem mul_self_eq_self_iff (a : F4) :
    Iff (Eq (a.mul a) a) (Or (Eq a zero) (Eq a one)) :=
  Iff.intro
    (F4.rec (motive := fun a => Eq (mul a a) a → Or (Eq a zero) (Eq a one))
      (fun _ => Or.inl rfl) (fun _ => Or.inr rfl)
      (fun h => False.elim (ne_of_beq rfl h)) (fun h => False.elim (ne_of_beq rfl h)) a)
    (Or.rec
      (fun h => Eq.subst (motive := fun t => Eq (mul t t) t) h.symm rfl)
      (fun h => Eq.subst (motive := fun t => Eq (mul t t) t) h.symm rfl))

/-- The cube of an element is one exactly when the element is nonzero. -/
theorem cube_eq_one_iff (a : F4) : Iff (Eq ((a.mul a).mul a) one) (Not (Eq a zero)) :=
  F4.rec (motive := fun a => Iff (Eq (mul (mul a a) a) one) (Not (Eq a zero)))
    (Iff.intro (fun h => False.elim (zero_ne_one h)) (fun h => False.elim (h rfl)))
    (Iff.intro (fun _ => ne_of_beq rfl) (fun _ => rfl))
    (Iff.intro (fun _ => ne_of_beq rfl) (fun _ => rfl))
    (Iff.intro (fun _ => ne_of_beq rfl) (fun _ => rfl)) a

/-- Reading the two bits and rebuilding the element returns it. -/
theorem ofBits_high_low (a : F4) : Eq (ofBits a.high a.low) a :=
  F4.rec rfl rfl rfl rfl a

/-- The high bit of the element built from two bits. -/
theorem high_ofBits (g p : Bool) : Eq (ofBits g p).high g :=
  Bool.rec (Bool.rec rfl rfl p) (Bool.rec rfl rfl p) g

/-- The low bit of the element built from two bits. -/
theorem low_ofBits (g p : Bool) : Eq (ofBits g p).low p :=
  Bool.rec (Bool.rec rfl rfl p) (Bool.rec rfl rfl p) g

/-- The code is twice the high bit plus the low bit. -/
theorem code_eq_bits (a : F4) :
    Eq a.code (Nat.add (Nat.mul 2 (Bool.rec 0 1 a.high)) (Bool.rec 0 1 a.low)) :=
  F4.rec rfl rfl rfl rfl a

/-- The inclusion of the field with two elements. -/
def ofF2 : F2 → F4 := F2.rec zero one

/-- The inclusion of the field with two elements respects addition. -/
theorem ofF2_add (a b : F2) : Eq (ofF2 (a.add b)) ((ofF2 a).add (ofF2 b)) :=
  F2.rec (motive := fun a => ∀ b, Eq (ofF2 (F2.add a b)) (add (ofF2 a) (ofF2 b)))
    (F2.rec rfl rfl) (F2.rec rfl rfl) a b

/-- The inclusion of the field with two elements respects multiplication. -/
theorem ofF2_mul (a b : F2) : Eq (ofF2 (a.mul b)) ((ofF2 a).mul (ofF2 b)) :=
  F2.rec (motive := fun a => ∀ b, Eq (ofF2 (F2.mul a b)) (mul (ofF2 a) (ofF2 b)))
    (F2.rec rfl rfl) (F2.rec rfl rfl) a b

/-- Addition adds the high bits and the low bits modulo two, with no carry between them. -/
theorem add_eq_bits : ∀ a b : F4, Eq (a.add b)
    (ofBits ((F2.ofBool a.high).add (F2.ofBool b.high)).toBool
      ((F2.ofBool a.low).add (F2.ofBool b.low)).toBool) :=
  eq_of_all₂ rfl

/-- Every element is its high bit times `ω` plus its low bit. -/
theorem eq_high_mul_two_add_low (a : F4) :
    Eq a (((ofF2 (F2.ofBool a.high)).mul two).add (ofF2 (F2.ofBool a.low))) :=
  F4.rec rfl rfl rfl rfl a

/-- The generator is a root of `ω² = ω + 1`. -/
theorem two_mul_two : Eq (two.mul two) (two.add one) := rfl

/-- The product of `ω` and `ω + 1` is one. -/
theorem two_mul_three : Eq (two.mul three) one := rfl

/-- The square of `ω + 1` is `ω`. -/
theorem three_mul_three : Eq (three.mul three) two := rfl

end F4
end Omega
