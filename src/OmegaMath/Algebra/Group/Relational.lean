/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaInit.Data.Nat.Basic

/-!
Omega original.

Groups, not assumed commutative, whose laws hold up to an equivalence relation that the
operations respect. Taking the relation to be equality gives ordinary groups.
-/

noncomputable section

@[expose] public section

namespace Omega

/-- The operations of a multiplicative group whose elements are compared by `relation`. -/
structure GroupOps (A : Type u) (relation : A → A → Prop) where
  oneAt : True → A
  mul : A → A → A
  inv : A → A

namespace GroupOps

variable {A : Type u} {relation : A → A → Prop} (G : GroupOps A relation)

/-- The relation by which elements are compared. -/
def eqv (_ : GroupOps A relation) : A → A → Prop := relation

/-- The unit element. -/
def one : A := G.oneAt True.intro

/-- The group laws up to `relation`: the relation is an equivalence that products respect,
products are associative, and there are a left unit and left inverses. -/
def Laws : Prop :=
  And (And (∀ a, G.eqv a a)
      (And (∀ a b, G.eqv a b → G.eqv b a) (∀ a b c, G.eqv a b → G.eqv b c → G.eqv a c)))
    (And (∀ a b c d, G.eqv a b → G.eqv c d → G.eqv (G.mul a c) (G.mul b d))
      (And (∀ a b c, G.eqv (G.mul (G.mul a b) c) (G.mul a (G.mul b c)))
        (And (∀ a, G.eqv (G.mul G.one a) a) (∀ a, G.eqv (G.mul (G.inv a) a) G.one))))

/-- The powers of an element, with exponent zero giving the unit. -/
def pow (a : A) (n : Nat) : A :=
  Nat.rec (motive := fun _ => A) G.one (fun _ power => G.mul power a) n

/-- The product `w 0 · w 1 ⋯ w (n - 1)` of the first `n` terms, in this order. -/
def orderedProduct (w : Nat → A) (n : Nat) : A :=
  Nat.rec (motive := fun _ => A) G.one (fun k product => G.mul product (w k)) n

namespace Laws

variable {G} (law : G.Laws)
include law

/-- Every element is related to itself. -/
theorem refl (a : A) : G.eqv a a := law.left.left a

/-- The comparison of elements is symmetric. -/
theorem symm {a b : A} (h : G.eqv a b) : G.eqv b a := law.left.right.left a b h

/-- The comparison of elements is transitive. -/
theorem trans {a b c : A} (h : G.eqv a b) (g : G.eqv b c) : G.eqv a c :=
  law.left.right.right a b c h g

/-- Products of related factors are related. -/
theorem mul_congr {a b c d : A} (h : G.eqv a b) (g : G.eqv c d) :
    G.eqv (G.mul a c) (G.mul b d) :=
  law.right.left a b c d h g

/-- Products are associative. -/
theorem mul_assoc (a b c : A) : G.eqv (G.mul (G.mul a b) c) (G.mul a (G.mul b c)) :=
  law.right.right.left a b c

/-- The unit is neutral on the left. -/
theorem one_mul (a : A) : G.eqv (G.mul G.one a) a := law.right.right.right.left a

/-- The inverse cancels its element from the left. -/
theorem inv_mul (a : A) : G.eqv (G.mul (G.inv a) a) G.one := law.right.right.right.right a

/-- Multiplying related elements on the left by the same factor keeps them related. -/
theorem mul_congr_right (a : A) {b c : A} (h : G.eqv b c) : G.eqv (G.mul a b) (G.mul a c) :=
  law.mul_congr (law.refl a) h

/-- Multiplying related elements on the right by the same factor keeps them related. -/
theorem mul_congr_left {a b : A} (h : G.eqv a b) (c : A) : G.eqv (G.mul a c) (G.mul b c) :=
  law.mul_congr h (law.refl c)

/-- An inverse followed by its element cancels on the left of a product. -/
theorem inv_mul_cancel_left (a b : A) : G.eqv (G.mul (G.inv a) (G.mul a b)) b :=
  law.trans (law.symm (law.mul_assoc (G.inv a) a b))
    (law.trans (law.mul_congr_left (law.inv_mul a) b) (law.one_mul b))

/-- A common left factor can be cancelled. -/
theorem mul_left_cancel {a b c : A} (h : G.eqv (G.mul a b) (G.mul a c)) : G.eqv b c :=
  law.trans (law.symm (law.inv_mul_cancel_left a b))
    (law.trans (law.mul_congr_right (G.inv a) h) (law.inv_mul_cancel_left a c))

/-- The left unit is neutral on the right as well. -/
theorem mul_one (a : A) : G.eqv (G.mul a G.one) a :=
  law.mul_left_cancel (a := G.inv a)
    (law.trans (law.inv_mul_cancel_left a G.one) (law.symm (law.inv_mul a)))

/-- The left inverse cancels its element from the right as well. -/
theorem mul_inv (a : A) : G.eqv (G.mul a (G.inv a)) G.one :=
  law.mul_left_cancel (a := G.inv a)
    (law.trans (law.inv_mul_cancel_left a (G.inv a)) (law.symm (law.mul_one (G.inv a))))

/-- An element whose product with `a` is the unit is the inverse of `a`. -/
theorem eq_inv_of_mul_eq_one {a b : A} (h : G.eqv (G.mul a b) G.one) : G.eqv b (G.inv a) :=
  law.mul_left_cancel (law.trans h (law.symm (law.mul_inv a)))

/-- Inverses of related elements are related. -/
theorem inv_congr {a b : A} (h : G.eqv a b) : G.eqv (G.inv a) (G.inv b) :=
  law.eq_inv_of_mul_eq_one
    (law.trans (law.mul_congr_left (law.symm h) (G.inv a)) (law.mul_inv a))

/-- An element followed by its inverse cancels on the left of a product. -/
theorem mul_inv_cancel_left (a b : A) : G.eqv (G.mul a (G.mul (G.inv a) b)) b :=
  law.trans (law.symm (law.mul_assoc a (G.inv a) b))
    (law.trans (law.mul_congr_left (law.mul_inv a) b) (law.one_mul b))

/-- An element followed by its inverse cancels on the right of a product. -/
theorem mul_inv_cancel_right (a b : A) : G.eqv (G.mul (G.mul a b) (G.inv b)) a :=
  law.trans (law.mul_assoc a b (G.inv b))
    (law.trans (law.mul_congr_right a (law.mul_inv b)) (law.mul_one a))

/-- An inverse followed by its element cancels on the right of a product. -/
theorem inv_mul_cancel_right (a b : A) : G.eqv (G.mul (G.mul a (G.inv b)) b) a :=
  law.trans (law.mul_assoc a (G.inv b) b)
    (law.trans (law.mul_congr_right a (law.inv_mul b)) (law.mul_one a))

/-- The unit is its own inverse. -/
theorem inv_one : G.eqv (G.inv G.one) G.one :=
  law.trans (law.symm (law.mul_one (G.inv G.one))) (law.inv_mul G.one)

/-- The inverse of a product is the product of the inverses in the opposite order. -/
theorem mul_inv_rev (a b : A) : G.eqv (G.inv (G.mul a b)) (G.mul (G.inv b) (G.inv a)) :=
  law.symm (law.eq_inv_of_mul_eq_one
    (law.trans (law.mul_assoc a b (G.mul (G.inv b) (G.inv a)))
      (law.trans (law.mul_congr_right a (law.mul_inv_cancel_left b (G.inv a)))
        (law.mul_inv a))))

/-- The first power of an element is the element. -/
theorem pow_one (a : A) : G.eqv (G.pow a Nat.zero.succ) a := law.one_mul a

/-- A power can be extended by its base on the left as well as on the right. -/
theorem mul_pow (a : A) (n : Nat) : G.eqv (G.mul a (G.pow a n)) (G.pow a n.succ) :=
  Nat.rec (motive := fun n => G.eqv (G.mul a (G.pow a n)) (G.pow a n.succ))
    (law.trans (law.mul_one a) (law.symm (law.one_mul a)))
    (fun k ih => law.trans (law.symm (law.mul_assoc a (G.pow a k) a)) (law.mul_congr_left ih a)) n

/-- Reflecting the power `aⁿ` in the power `aⁿ⁺¹` gives the power `aⁿ⁺²`. -/
theorem pow_reflect (a : A) (n : Nat) :
    G.eqv (G.mul (G.mul (G.pow a n.succ) (G.inv (G.pow a n))) (G.pow a n.succ))
      (G.pow a n.succ.succ) :=
  law.trans
    (law.mul_congr_left
      (law.trans (law.mul_congr_left (law.symm (law.mul_pow a n)) (G.inv (G.pow a n)))
        (law.mul_inv_cancel_right a (G.pow a n)))
      (G.pow a n.succ))
    (law.mul_pow a n.succ)

end Laws

/-- Two maps between groups that respect the comparisons, the first multiplicative, and each
undoing the other: the first map is a group isomorphism with inverse the second. -/
def IsIso {B : Type v} {other : B → B → Prop} (H : GroupOps B other) (f : A → B) (g : B → A) :
    Prop :=
  And (And (∀ x y, G.eqv x y → H.eqv (f x) (f y)) (∀ x y, H.eqv x y → G.eqv (g x) (g y)))
    (And (∀ x y, H.eqv (f (G.mul x y)) (H.mul (f x) (f y)))
      (And (∀ x, G.eqv (g (f x)) x) (∀ y, H.eqv (f (g y)) y)))

end GroupOps
end Omega
