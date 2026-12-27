/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Algebra.Group.Relational
public import OmegaMath.Data.Nat

/-!
Omega original.

Monoids, not assumed commutative, whose laws hold up to an equivalence relation that products
respect. Taking the relation to be equality gives ordinary monoids. Every group is one.
-/

noncomputable section

@[expose] public section

namespace Omega

/-- The operations of a monoid whose elements are compared by `relation`. -/
structure MonoidOps (A : Type u) (relation : A → A → Prop) where
  one : A
  mul : A → A → A

namespace MonoidOps

variable {A : Type u} {relation : A → A → Prop} (G : MonoidOps A relation)

/-- The relation by which elements are compared. -/
def eqv (_ : MonoidOps A relation) : A → A → Prop := relation

/-- The laws of a monoid up to `relation`: the relation is an equivalence that products respect,
products are associative, and `one` is neutral on both sides. -/
structure Laws : Prop where
  refl : ∀ a, G.eqv a a
  symm : ∀ {a b}, G.eqv a b → G.eqv b a
  trans : ∀ {a b c}, G.eqv a b → G.eqv b c → G.eqv a c
  mul_congr : ∀ {a b c d}, G.eqv a b → G.eqv c d → G.eqv (G.mul a c) (G.mul b d)
  mul_assoc : ∀ a b c, G.eqv (G.mul (G.mul a b) c) (G.mul a (G.mul b c))
  one_mul : ∀ a, G.eqv (G.mul G.one a) a
  mul_one : ∀ a, G.eqv (G.mul a G.one) a

/-- The powers of an element, with exponent zero giving `one`. -/
def pow (a : A) (n : Nat) : A :=
  Nat.rec (motive := fun _ => A) G.one (fun _ power => G.mul power a) n

namespace Laws

variable {G} (law : G.Laws)
include law

/-- A power with a sum as exponent is the product of the powers. -/
theorem pow_add (x : A) (a b : Nat) :
    G.eqv (G.pow x (a.add b)) (G.mul (G.pow x a) (G.pow x b)) :=
  Nat.rec (motive := fun b => G.eqv (G.pow x (a.add b)) (G.mul (G.pow x a) (G.pow x b)))
    (law.symm (law.mul_one (G.pow x a)))
    (fun b ih => law.trans (law.mul_congr ih (law.refl x))
      (law.mul_assoc (G.pow x a) (G.pow x b) x)) b

/-- If `x^a = 1`, then `x^(a+b) = 1` exactly when `x^b = 1`. -/
theorem pow_add_eq_one_iff {x : A} {a : Nat} (h : G.eqv (G.pow x a) G.one) (b : Nat) :
    Iff (G.eqv (G.pow x (a.add b)) G.one) (G.eqv (G.pow x b) G.one) :=
  have same : G.eqv (G.pow x (a.add b)) (G.pow x b) := law.trans (law.pow_add x a b)
    (law.trans (law.mul_congr h (law.refl _)) (law.one_mul _))
  Iff.intro (fun g => law.trans (law.symm same) g) (fun g => law.trans same g)

end Laws

end MonoidOps

namespace GroupOps

variable {A : Type u} {relation : A → A → Prop} (G : GroupOps A relation)

/-- The monoid of a group: the same unit and the same products. -/
def toMonoid : MonoidOps A relation := ⟨G.one, G.mul⟩

/-- The monoid of a group satisfies the monoid laws. -/
theorem Laws.toMonoid {G : GroupOps A relation} (law : G.Laws) : G.toMonoid.Laws :=
  ⟨law.refl, law.symm, law.trans, law.mul_congr, law.mul_assoc, law.one_mul, law.mul_one⟩

/-- Powers in a group are the powers in its monoid. -/
theorem pow_toMonoid (a : A) (n : Nat) : Eq (G.toMonoid.pow a n) (G.pow a n) := rfl

end GroupOps

end Omega
