/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.Group.Relational

/-!
Omega original.

Commutative groups, written additively, whose laws hold up to an equivalence relation, and the
homomorphisms between them. The operations are those of `GroupOps`; commutativity is one more law.
-/

noncomputable section

@[expose] public section

namespace Omega.GroupOps

variable {A : Type u} {relation : A → A → Prop} (G : GroupOps A relation)

/-- The unit of a group written additively. -/
abbrev zero : A := G.one

/-- The operation of a group written additively. -/
abbrev add (a b : A) : A := G.mul a b

/-- The inverse in a group written additively. -/
abbrev neg (a : A) : A := G.inv a

/-- The difference of two elements of a group written additively. -/
def sub (a b : A) : A := G.add a (G.neg b)

/-- The group laws up to `relation` together with commutativity. -/
def CommLaws : Prop := And G.Laws (∀ a b, G.eqv (G.add a b) (G.add b a))

/-- A map that respects the comparisons and takes sums to sums. -/
def IsHom {B : Type v} {other : B → B → Prop} (H : GroupOps B other) (f : A → B) : Prop :=
  And (∀ a b, G.eqv a b → H.eqv (f a) (f b))
    (∀ a b, H.eqv (f (G.add a b)) (H.add (f a) (f b)))

namespace CommLaws

variable {G} (law : G.CommLaws)
include law

/-- Every element is related to itself. -/
theorem refl (a : A) : G.eqv a a := law.left.refl a

/-- The comparison of elements is symmetric. -/
theorem symm {a b : A} (h : G.eqv a b) : G.eqv b a := law.left.symm h

/-- The comparison of elements is transitive. -/
theorem trans {a b c : A} (h : G.eqv a b) (g : G.eqv b c) : G.eqv a c := law.left.trans h g

/-- Equal elements are related. -/
theorem of_eq {a b : A} (h : Eq a b) : G.eqv a b :=
  Eq.subst (motive := fun b => G.eqv a b) h (law.refl a)

/-- Sums of related terms are related. -/
theorem add_congr {a b c d : A} (h : G.eqv a b) (g : G.eqv c d) :
    G.eqv (G.add a c) (G.add b d) := law.left.mul_congr h g

/-- Sums are associative. -/
theorem add_assoc (a b c : A) : G.eqv (G.add (G.add a b) c) (G.add a (G.add b c)) :=
  law.left.mul_assoc a b c

/-- Sums are commutative. -/
theorem add_comm (a b : A) : G.eqv (G.add a b) (G.add b a) := law.right a b

/-- Zero is neutral on the left. -/
theorem zero_add (a : A) : G.eqv (G.add G.zero a) a := law.left.one_mul a

/-- Zero is neutral on the right. -/
theorem add_zero (a : A) : G.eqv (G.add a G.zero) a := law.left.mul_one a

/-- The negative cancels its element from the left. -/
theorem neg_add (a : A) : G.eqv (G.add (G.neg a) a) G.zero := law.left.inv_mul a

/-- The negative cancels its element from the right. -/
theorem add_neg (a : A) : G.eqv (G.add a (G.neg a)) G.zero := law.left.mul_inv a

/-- Negatives of related elements are related. -/
theorem neg_congr {a b : A} (h : G.eqv a b) : G.eqv (G.neg a) (G.neg b) := law.left.inv_congr h

/-- Zero is its own negative. -/
theorem neg_zero : G.eqv (G.neg G.zero) G.zero := law.left.inv_one

/-- Two sums of two terms may exchange their inner terms. -/
theorem add_interchange (a b c d : A) :
    G.eqv (G.add (G.add a b) (G.add c d)) (G.add (G.add a c) (G.add b d)) :=
  law.trans (law.add_assoc a b (G.add c d))
    (law.trans (law.add_congr (law.refl a)
      (law.trans (law.symm (law.add_assoc b c d))
        (law.trans (law.add_congr (law.add_comm b c) (law.refl d)) (law.add_assoc c b d))))
      (law.symm (law.add_assoc a c (G.add b d))))

/-- The negative of a sum is the sum of the negatives. -/
theorem neg_add_distrib (a b : A) : G.eqv (G.neg (G.add a b)) (G.add (G.neg a) (G.neg b)) :=
  law.trans (law.left.mul_inv_rev a b) (law.add_comm (G.neg b) (G.neg a))

/-- The negative of a negative is the element. -/
theorem neg_neg (a : A) : G.eqv (G.neg (G.neg a)) a :=
  law.symm (law.left.eq_inv_of_mul_eq_one (law.neg_add a))

/-- Differences of related elements are related. -/
theorem sub_congr {a b c d : A} (h : G.eqv a b) (g : G.eqv c d) :
    G.eqv (G.sub a c) (G.sub b d) := law.add_congr h (law.neg_congr g)

/-- An element minus itself is zero. -/
theorem sub_self (a : A) : G.eqv (G.sub a a) G.zero := law.add_neg a

/-- Subtracting zero changes nothing. -/
theorem sub_zero (a : A) : G.eqv (G.sub a G.zero) a :=
  law.trans (law.add_congr (law.refl a) law.neg_zero) (law.add_zero a)

/-- Subtracting from zero gives the negative. -/
theorem zero_sub (a : A) : G.eqv (G.sub G.zero a) (G.neg a) := law.zero_add (G.neg a)

/-- Adding back what was subtracted returns the element. -/
theorem sub_add_cancel (a b : A) : G.eqv (G.add (G.sub a b) b) a :=
  law.left.inv_mul_cancel_right a b

/-- Subtracting what was added returns the element. -/
theorem add_sub_cancel (a b : A) : G.eqv (G.sub (G.add a b) b) a :=
  law.left.mul_inv_cancel_right a b

/-- A difference is zero exactly when its two terms are related. -/
theorem sub_eq_zero_iff (a b : A) : Iff (G.eqv (G.sub a b) G.zero) (G.eqv a b) :=
  Iff.intro
    (fun h => law.trans (law.symm (law.sub_add_cancel a b))
      (law.trans (law.add_congr h (law.refl b)) (law.zero_add b)))
    (fun h => law.trans (law.sub_congr h (law.refl b)) (law.sub_self b))

/-- The difference of two sums is the sum of the differences. -/
theorem add_sub_add (a b c d : A) :
    G.eqv (G.sub (G.add a b) (G.add c d)) (G.add (G.sub a c) (G.sub b d)) :=
  law.trans (law.add_congr (law.refl (G.add a b)) (law.neg_add_distrib c d))
    (law.add_interchange a b (G.neg c) (G.neg d))

/-- Consecutive differences telescope. -/
theorem sub_add_sub (a b c : A) : G.eqv (G.add (G.sub a b) (G.sub b c)) (G.sub a c) :=
  law.trans (law.symm (law.add_assoc (G.sub a b) b (G.neg c)))
    (law.add_congr (law.sub_add_cancel a b) (law.refl (G.neg c)))

/-- The negative of a difference is the opposite difference. -/
theorem neg_sub (a b : A) : G.eqv (G.neg (G.sub a b)) (G.sub b a) :=
  law.trans (law.neg_add_distrib a (G.neg b))
    (law.trans (law.add_congr (law.refl (G.neg a)) (law.neg_neg b))
      (law.add_comm (G.neg a) b))

/-- A common right term can be cancelled. -/
theorem add_right_cancel {a b c : A} (h : G.eqv (G.add a c) (G.add b c)) : G.eqv a b :=
  law.trans (law.symm (law.add_sub_cancel a c))
    (law.trans (law.sub_congr h (law.refl c)) (law.add_sub_cancel b c))

/-- Subtracting a difference from its first term returns the second term. -/
theorem sub_sub_self (a b : A) : G.eqv (G.sub a (G.sub a b)) b :=
  law.trans (law.add_congr (law.refl a) (law.neg_sub a b))
    (law.trans (law.add_comm a (G.sub b a)) (law.sub_add_cancel b a))

end CommLaws

namespace IsHom

variable {G} {B : Type v} {other : B → B → Prop} {H : GroupOps B other} {f : A → B}
  (hom : G.IsHom H f)
include hom

/-- A homomorphism takes related elements to related elements. -/
theorem congr {a b : A} (h : G.eqv a b) : H.eqv (f a) (f b) := hom.left a b h

/-- A homomorphism takes sums to sums. -/
theorem map_add (a b : A) : H.eqv (f (G.add a b)) (H.add (f a) (f b)) := hom.right a b

/-- The composition of two homomorphisms is a homomorphism. -/
theorem comp {C : Type w} {third : C → C → Prop} {K : GroupOps C third} (laws : K.CommLaws)
    {g : B → C} (hom' : H.IsHom K g) : G.IsHom K (fun a => g (f a)) :=
  And.intro (fun _ _ h => hom'.congr (hom.congr h))
    (fun a b => laws.trans (hom'.congr (hom.map_add a b)) (hom'.map_add (f a) (f b)))

variable (law : G.CommLaws) (law' : H.CommLaws)
include law law'

/-- A homomorphism takes zero to zero. -/
theorem map_zero : H.eqv (f G.zero) H.zero :=
  law'.add_right_cancel (c := f G.zero)
    (law'.trans (law'.symm (hom.map_add G.zero G.zero))
      (law'.trans (hom.congr (law.zero_add G.zero)) (law'.symm (law'.zero_add (f G.zero)))))

/-- A homomorphism takes negatives to negatives. -/
theorem map_neg (a : A) : H.eqv (f (G.neg a)) (H.neg (f a)) :=
  law'.left.eq_inv_of_mul_eq_one (law'.trans (law'.symm (hom.map_add a (G.neg a)))
    (law'.trans (hom.congr (law.add_neg a)) (hom.map_zero law law')))

/-- A homomorphism takes differences to differences. -/
theorem map_sub (a b : A) : H.eqv (f (G.sub a b)) (H.sub (f a) (f b)) :=
  law'.trans (hom.map_add a (G.neg b))
    (law'.add_congr (law'.refl (f a)) (hom.map_neg law law' b))

end IsHom

end Omega.GroupOps
