/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Data.Nat

/-!
Omega original.

Monoids presented by their operations, with equality replaced by a relation of the user's choice,
and the powers of an element. With the relation `Eq` these are monoids in the usual sense.
-/

noncomputable section

@[expose] public section

namespace Omega

/-- The operations of a monoid whose elements are compared by the relation `E`. -/
structure Monoid (M : Type u) (E : M → M → Prop) where
  one : M
  mul : M → M → M

namespace Monoid

/-- The laws of a monoid: `E` is an equivalence respected by multiplication, multiplication is
associative, and `one` is neutral on both sides. -/
structure Laws {M : Type u} {E : M → M → Prop} (G : Monoid M E) : Prop where
  refl : ∀ a, E a a
  symm : ∀ {a b}, E a b → E b a
  trans : ∀ {a b c}, E a b → E b c → E a c
  mul_congr : ∀ {a b c d}, E a b → E c d → E (G.mul a c) (G.mul b d)
  mul_assoc : ∀ a b c, E (G.mul (G.mul a b) c) (G.mul a (G.mul b c))
  one_mul : ∀ a, E (G.mul G.one a) a
  mul_one : ∀ a, E (G.mul a G.one) a

/-- The powers of an element: `x^0 = 1` and `x^(n+1) = x^n * x`. -/
def pow {M : Type u} {E : M → M → Prop} (G : Monoid M E) (x : M) (n : Nat) : M :=
  Nat.rec (motive := fun _ => M) G.one (fun _ y => G.mul y x) n

variable {M : Type u} {E : M → M → Prop} {G : Monoid M E}

/-- A power with a sum as exponent is the product of the powers. -/
theorem pow_add (laws : G.Laws) (x : M) (a b : Nat) :
    E (G.pow x (a.add b)) (G.mul (G.pow x a) (G.pow x b)) :=
  Nat.rec (motive := fun b => E (G.pow x (a.add b)) (G.mul (G.pow x a) (G.pow x b)))
    (laws.symm (laws.mul_one (G.pow x a)))
    (fun b ih => laws.trans (laws.mul_congr ih (laws.refl x))
      (laws.mul_assoc (G.pow x a) (G.pow x b) x)) b

/-- If `x^a = 1`, then `x^(a+b) = 1` exactly when `x^b = 1`. -/
theorem pow_add_eq_one_iff (laws : G.Laws) {x : M} {a : Nat} (h : E (G.pow x a) G.one) (b : Nat) :
    Iff (E (G.pow x (a.add b)) G.one) (E (G.pow x b) G.one) :=
  have same : E (G.pow x (a.add b)) (G.pow x b) := laws.trans (pow_add laws x a b)
    (laws.trans (laws.mul_congr h (laws.refl _)) (laws.one_mul _))
  Iff.intro (fun g => laws.trans (laws.symm same) g) (fun g => laws.trans same g)

end Monoid

end Omega
