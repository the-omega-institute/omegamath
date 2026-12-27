/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.Group.Commutative

/-!
Omega original.

Groups built from a commutative group: functions compared at all indices or at some of them,
subgroups, quotients by a subgroup and products. A quotient keeps the elements and compares them
by a coarser relation: two elements agree when their difference lies in the subgroup.
-/

noncomputable section

@[expose] public section

namespace Omega.GroupOps

variable {A : Type u} {relation : A → A → Prop} (G : GroupOps A relation)

/-- The functions into a group, compared at every index. -/
def pointwise (I : Type v) : GroupOps (I → A) (fun v w => ∀ i, relation (v i) (w i)) :=
  ⟨fun _ _ => G.zero, fun v w i => G.add (v i) (w i), fun v i => G.neg (v i)⟩

/-- The functions into a group on the part of the index type where `P` holds: functions on the
whole type, compared only where `P` holds. -/
def functionsOn {I : Type v} (P : I → Prop) :
    GroupOps (I → A) (fun v w => ∀ i, P i → relation (v i) (w i)) :=
  ⟨fun _ _ => G.zero, fun v w i => G.add (v i) (w i), fun v i => G.neg (v i)⟩

/-- A property that respects the comparison, holds for zero and is kept by sums and negatives. -/
def IsSubgroup (P : A → Prop) : Prop :=
  And (∀ a b, G.eqv a b → P a → P b)
    (And (P G.zero) (And (∀ a b, P a → P b → P (G.add a b)) (∀ a, P a → P (G.neg a))))

/-- The group of the elements with a subgroup property. -/
def subgroup (P : A → Prop) (h : G.IsSubgroup P) :
    GroupOps (Subtype P) (fun a b => relation a.val b.val) :=
  ⟨fun _ => ⟨G.zero, h.right.left⟩,
    fun a b => ⟨G.add a.val b.val, h.right.right.left a.val b.val a.property b.property⟩,
    fun a => ⟨G.neg a.val, h.right.right.right a.val a.property⟩⟩

/-- The quotient by a subgroup: the same elements and operations, two elements being compared by
whether their difference lies in the subgroup. -/
def quotient (N : A → Prop) : GroupOps A (fun a b => N (G.sub a b)) :=
  ⟨fun _ => G.zero, G.mul, G.inv⟩

/-- The product of two groups, compared in both components. -/
def prod {B : Type v} {other : B → B → Prop} (H : GroupOps B other) :
    GroupOps (Prod A B) (fun p q => And (relation p.fst q.fst) (other p.snd q.snd)) :=
  ⟨fun _ => ⟨G.zero, H.zero⟩, fun p q => ⟨G.add p.fst q.fst, H.add p.snd q.snd⟩,
    fun p => ⟨G.neg p.fst, H.neg p.snd⟩⟩

/-- An isomorphism from a quotient is one from the quotient by any equivalent description of the
subgroup. -/
theorem IsIso.of_quotient_iff {G : GroupOps A relation} {N N' : A → Prop}
    (same : ∀ a, Iff (N a) (N' a)) {B : Type v} {other : B → B → Prop} {H : GroupOps B other}
    {f : A → B} {g : B → A} (h : (G.quotient N).IsIso H f g) : (G.quotient N').IsIso H f g :=
  And.intro
    (And.intro (fun a b r => h.left.left a b ((same _).mpr r))
      (fun a b r => (same _).mp (h.left.right a b r)))
    (And.intro h.right.left
      (And.intro (fun a => (same _).mp (h.right.right.left a)) h.right.right.right))

/-- A function on the indices that pass a test, extended by zero to all indices. -/
def extend {I : Type v} (T : I → Bool) (w : Subtype (fun i => Eq (T i) .true) → A) (i : I) : A :=
  Bool.rec (motive := fun b => Eq (T i) b → A) (fun _ => G.zero) (fun h => w ⟨i, h⟩) (T i) rfl

/-- The elements that are the double of some element. -/
def IsDouble (a : A) : Prop := Exists (fun x => G.eqv a (G.add x x))

variable {G}

/-- An intersection of subgroups is a subgroup. -/
theorem IsSubgroup.forall {ι : Sort v} {P : ι → A → Prop} (h : ∀ i, G.IsSubgroup (P i)) :
    G.IsSubgroup (fun a => ∀ i, P i a) :=
  And.intro (fun _ _ r p i => (h i).left _ _ r (p i))
    (And.intro (fun i => (h i).right.left)
      (And.intro (fun _ _ p q i => (h i).right.right.left _ _ (p i) (q i))
        (fun _ p i => (h i).right.right.right _ (p i))))

/-- The intersection of two subgroups is a subgroup. -/
theorem IsSubgroup.and {P Q : A → Prop} (h : G.IsSubgroup P) (g : G.IsSubgroup Q) :
    G.IsSubgroup (fun a => And (P a) (Q a)) :=
  And.intro (fun _ _ r p => And.intro (h.left _ _ r p.left) (g.left _ _ r p.right))
    (And.intro (And.intro h.right.left g.right.left)
      (And.intro
        (fun _ _ p q => And.intro (h.right.right.left _ _ p.left q.left)
          (g.right.right.left _ _ p.right q.right))
        (fun _ p => And.intro (h.right.right.right _ p.left) (g.right.right.right _ p.right))))

namespace CommLaws

variable (law : G.CommLaws)
include law

/-- Functions into a commutative group, compared where `P` holds, form a commutative group. -/
theorem functionsOn {I : Type v} (P : I → Prop) : (G.functionsOn P).CommLaws :=
  And.intro
    (And.intro
      (And.intro (fun _ _ _ => law.refl _)
        (And.intro (fun _ _ h i p => law.symm (h i p))
          (fun _ _ _ h g i p => law.trans (h i p) (g i p))))
      (And.intro (fun _ _ _ _ h g i p => law.add_congr (h i p) (g i p))
        (And.intro (fun _ _ _ _ _ => law.add_assoc _ _ _)
          (And.intro (fun _ _ _ => law.zero_add _) (fun _ _ _ => law.neg_add _)))))
    (fun _ _ _ _ => law.add_comm _ _)

/-- Functions into a commutative group form a commutative group. -/
theorem pointwise (I : Type v) : (G.pointwise I).CommLaws :=
  And.intro
    (And.intro
      (And.intro (fun _ _ => law.refl _)
        (And.intro (fun _ _ h i => law.symm (h i)) (fun _ _ _ h g i => law.trans (h i) (g i))))
      (And.intro (fun _ _ _ _ h g i => law.add_congr (h i) (g i))
        (And.intro (fun _ _ _ _ => law.add_assoc _ _ _)
          (And.intro (fun _ _ => law.zero_add _) (fun _ _ => law.neg_add _)))))
    (fun _ _ _ => law.add_comm _ _)

/-- The elements with a subgroup property form a commutative group. -/
theorem subgroup (P : A → Prop) (h : G.IsSubgroup P) : (G.subgroup P h).CommLaws :=
  And.intro
    (And.intro
      (And.intro (fun _ => law.refl _)
        (And.intro (fun _ _ h => law.symm h) (fun _ _ _ h g => law.trans h g)))
      (And.intro (fun _ _ _ _ h g => law.add_congr h g)
        (And.intro (fun _ _ _ => law.add_assoc _ _ _)
          (And.intro (fun _ => law.zero_add _) (fun _ => law.neg_add _)))))
    (fun _ _ => law.add_comm _ _)

/-- Related elements are related in every quotient. -/
theorem quotient_of_eqv {N : A → Prop} (h : G.IsSubgroup N) {a b : A} (r : G.eqv a b) :
    (G.quotient N).eqv a b :=
  h.left G.zero (G.sub a b) (law.symm ((law.sub_eq_zero_iff a b).mpr r)) h.right.left

/-- The quotient of a commutative group by a subgroup is a commutative group. -/
theorem quotient (N : A → Prop) (h : G.IsSubgroup N) : (G.quotient N).CommLaws :=
  And.intro
    (And.intro
      (And.intro (fun a => law.quotient_of_eqv h (law.refl a))
        (And.intro
          (fun a b r => h.left _ _ (law.neg_sub a b) (h.right.right.right _ r))
          (fun a b c r s => h.left _ _ (law.sub_add_sub a b c) (h.right.right.left _ _ r s))))
      (And.intro
        (fun a b c d r s => h.left _ _ (law.symm (law.add_sub_add a c b d))
          (h.right.right.left _ _ r s))
        (And.intro (fun _ _ _ => law.quotient_of_eqv h (law.add_assoc _ _ _))
          (And.intro (fun _ => law.quotient_of_eqv h (law.zero_add _))
            (fun _ => law.quotient_of_eqv h (law.neg_add _))))))
    (fun _ _ => law.quotient_of_eqv h (law.add_comm _ _))

/-- The product of two commutative groups is a commutative group. -/
theorem prod {B : Type v} {other : B → B → Prop} {H : GroupOps B other} (law' : H.CommLaws) :
    (G.prod H).CommLaws :=
  And.intro
    (And.intro
      (And.intro (fun _ => And.intro (law.refl _) (law'.refl _))
        (And.intro (fun _ _ h => And.intro (law.symm h.left) (law'.symm h.right))
          (fun _ _ _ h g =>
            And.intro (law.trans h.left g.left) (law'.trans h.right g.right))))
      (And.intro
        (fun _ _ _ _ h g =>
          And.intro (law.add_congr h.left g.left) (law'.add_congr h.right g.right))
        (And.intro (fun _ _ _ => And.intro (law.add_assoc _ _ _) (law'.add_assoc _ _ _))
          (And.intro (fun _ => And.intro (law.zero_add _) (law'.zero_add _))
            (fun _ => And.intro (law.neg_add _) (law'.neg_add _))))))
    (fun _ _ => And.intro (law.add_comm _ _) (law'.add_comm _ _))

/-- The doubles form a subgroup. -/
theorem isDouble_isSubgroup : G.IsSubgroup G.IsDouble :=
  And.intro
    (fun _ _ r h => h.elim (fun x e => Exists.intro x (law.trans (law.symm r) e)))
    (And.intro (Exists.intro G.zero (law.symm (law.zero_add G.zero)))
      (And.intro
        (fun _ _ h g => h.elim (fun x e => g.elim (fun y k => Exists.intro (G.add x y)
          (law.trans (law.add_congr e k) (law.add_interchange x x y y)))))
        (fun _ h => h.elim (fun x e => Exists.intro (G.neg x)
          (law.trans (law.neg_congr e) (law.neg_add_distrib x x))))))

/-- Homomorphisms take a subgroup property back to a subgroup property. -/
theorem preimage {B : Type v} {other : B → B → Prop} {H : GroupOps B other} (law' : H.CommLaws)
    {f : A → B} (hom : G.IsHom H f) {P : B → Prop} (h : H.IsSubgroup P) :
    G.IsSubgroup (fun a => P (f a)) :=
  And.intro (fun _ _ r p => h.left _ _ (hom.congr r) p)
    (And.intro (h.left _ _ (law'.symm (hom.map_zero law law')) h.right.left)
      (And.intro
        (fun a b p q => h.left _ _ (law'.symm (hom.map_add a b)) (h.right.right.left _ _ p q))
        (fun a p => h.left _ _ (law'.symm (hom.map_neg law law' a))
          (h.right.right.right _ p))))

/-- A subgroup restricted to the elements of another subgroup is a subgroup there. -/
theorem comap_subgroup {P Q : A → Prop} (h : G.IsSubgroup P) (g : G.IsSubgroup Q) :
    (G.subgroup P h).IsSubgroup (fun a => Q a.val) :=
  (law.subgroup P h).preimage law (f := fun a => a.val)
    (And.intro (fun _ _ r => r) (fun _ _ => law.refl _)) g

/-- The values of a homomorphism form a subgroup. -/
theorem range_isSubgroup {B : Type v} {other : B → B → Prop} {H : GroupOps B other}
    (law' : H.CommLaws) {f : A → B} (hom : G.IsHom H f) :
    H.IsSubgroup (fun b => Exists (fun a => H.eqv (f a) b)) :=
  And.intro
    (fun _ _ r h => h.elim (fun a e => Exists.intro a (law'.trans e r)))
    (And.intro (Exists.intro G.zero (hom.map_zero law law'))
      (And.intro
        (fun _ _ h g => h.elim (fun a e => g.elim (fun b k => Exists.intro (G.add a b)
          (law'.trans (hom.map_add a b) (law'.add_congr e k)))))
        (fun _ h => h.elim (fun a e => Exists.intro (G.neg a)
          (law'.trans (hom.map_neg law law' a) (law'.neg_congr e))))))

/-- The elements related to zero form a subgroup. -/
theorem zero_isSubgroup : G.IsSubgroup (fun a => G.eqv a G.zero) :=
  And.intro (fun _ _ r h => law.trans (law.symm r) h)
    (And.intro (law.refl G.zero)
      (And.intro (fun _ _ h g => law.trans (law.add_congr h g) (law.zero_add G.zero))
        (fun _ h => law.trans (law.neg_congr h) law.neg_zero)))

/-- The functions that vanish wherever `P` holds form a subgroup. -/
theorem vanishing_isSubgroup {I : Type v} (P : I → Prop) :
    (G.pointwise I).IsSubgroup (fun v => ∀ i, P i → G.eqv (v i) G.zero) :=
  IsSubgroup.forall (fun i => IsSubgroup.forall (fun _ =>
    (law.pointwise I).preimage law
      (And.intro (fun _ _ h => h i) (fun _ _ => law.refl _)) law.zero_isSubgroup))

/-- A homomorphism with an explicit section gives an isomorphism from the quotient by a
description `N` of its kernel, with the section as inverse. -/
theorem quotient_isIso {B : Type v} {other : B → B → Prop} {H : GroupOps B other}
    (law' : H.CommLaws) {f : A → B} {g : B → A} {N : A → Prop} (hom : G.IsHom H f)
    (kernel : ∀ a, Iff (N a) (H.eqv (f a) H.zero))
    (sect : ∀ y, H.eqv (f (g y)) y) :
    (G.quotient N).IsIso H f g :=
  have compare (a b : A) (h : H.eqv (f a) (f b)) : N (G.sub a b) :=
    (kernel (G.sub a b)).mpr
      (law'.trans (hom.map_sub law law' a b) ((law'.sub_eq_zero_iff (f a) (f b)).mpr h))
  And.intro
    (And.intro
      (fun a b r => (law'.sub_eq_zero_iff (f a) (f b)).mp
        (law'.trans (law'.symm (hom.map_sub law law' a b)) ((kernel (G.sub a b)).mp r)))
      (fun x y r => compare (g x) (g y)
        (law'.trans (sect x) (law'.trans r (law'.symm (sect y))))))
    (And.intro hom.right (And.intro (fun a => compare (g (f a)) a (sect (f a))) sect))

/-- The inverse of an isomorphism may be replaced by any map with related values. -/
theorem isIso_of_inverse_eqv {B : Type v} {other : B → B → Prop} {H : GroupOps B other}
    {f : A → B} {g g' : B → A} (h : G.IsIso H f g) (same : ∀ b, G.eqv (g b) (g' b))
    (law' : H.CommLaws) : G.IsIso H f g' :=
  And.intro
    (And.intro h.left.left (fun a b r =>
      law.trans (law.symm (same a)) (law.trans (h.left.right a b r) (same b))))
    (And.intro h.right.left
      (And.intro (fun a => law.trans (law.symm (same (f a))) (h.right.right.left a))
        (fun b => law'.trans (law'.symm (h.left.left _ _ (same b))) (h.right.right.right b))))

/-- If a group is a product of `H` and `K`, and another is a product of `K` and `L`, then `H` with
the second group is the first group with `L`. -/
theorem isIso_exchange {B : Type v} {eqB : B → B → Prop} {H : GroupOps B eqB}
    {C : Type w} {eqC : C → C → Prop} {K : GroupOps C eqC}
    {D : Type x} {eqD : D → D → Prop} {L : GroupOps D eqD}
    {T : Type y} {eqT : T → T → Prop} {J : GroupOps T eqT}
    (lawH : H.CommLaws) (lawK : K.CommLaws) (lawL : L.CommLaws) (lawJ : J.CommLaws)
    {f : A → Prod B C} {g : Prod B C → A} (first : G.IsIso (H.prod K) f g)
    {f' : T → Prod C D} {g' : Prod C D → T} (second : J.IsIso (K.prod L) f' g') :
    (H.prod J).IsIso (G.prod L)
      (fun a => ⟨g ⟨a.fst, (f' a.snd).fst⟩, (f' a.snd).snd⟩)
      (fun b => ⟨(f b.fst).fst, g' ⟨(f b.fst).snd, b.snd⟩⟩) :=
  have additive (a b : Prod B C) :
      G.eqv (g ((H.prod K).add a b)) (G.add (g a) (g b)) :=
    law.trans (first.left.right _ _ ((lawH.prod lawK).symm ((lawH.prod lawK).trans
      (first.right.left (g a) (g b)) ((lawH.prod lawK).add_congr
        (first.right.right.right a) (first.right.right.right b)))))
      (first.right.right.left _)
  And.intro
    (And.intro
      (fun a b h =>
        have moved := second.left.left a.snd b.snd h.right
        And.intro (first.left.right _ _ (And.intro h.left moved.left)) moved.right)
      (fun a b h =>
        have moved := first.left.left a.fst b.fst h.left
        And.intro moved.left (second.left.right _ _ (And.intro moved.right h.right))))
    (And.intro
      (fun a b =>
        have moved := second.right.left a.snd b.snd
        And.intro
          (law.trans (first.left.right _
              ((H.prod K).add ⟨a.fst, (f' a.snd).fst⟩ ⟨b.fst, (f' b.snd).fst⟩)
              (And.intro (lawH.refl _) moved.left))
            (additive ⟨a.fst, (f' a.snd).fst⟩ ⟨b.fst, (f' b.snd).fst⟩))
          moved.right)
      (And.intro
        (fun a =>
          have back := first.right.right.right ⟨a.fst, (f' a.snd).fst⟩
          And.intro back.left (lawJ.trans
            (second.left.right _ _ (And.intro back.right (lawL.refl _)))
            (second.right.right.left a.snd)))
        (fun b =>
          have back := second.right.right.right ⟨(f b.fst).snd, b.snd⟩
          And.intro (law.trans
            (first.left.right _ (f b.fst) (And.intro (lawH.refl _) back.left))
            (first.right.right.left b.fst)) back.right)))

/-- On an index that passes the test, the extension has the given value. -/
theorem extend_eqv {I : Type v} (T : I → Bool) (w : Subtype (fun i => Eq (T i) .true) → A)
    (i : Subtype (fun i => Eq (T i) .true)) : G.eqv (G.extend T w i.val) (w i) :=
  have value (b : Bool) (e : Eq (T i.val) b) (t : Eq b .true) :
      G.eqv (Bool.rec (motive := fun b => Eq (T i.val) b → A) (fun _ => G.zero)
        (fun h => w ⟨i.val, h⟩) b e) (w i) :=
    Bool.rec (motive := fun b => ∀ e : Eq (T i.val) b, Eq b Bool.true →
        G.eqv (Bool.rec (motive := fun b => Eq (T i.val) b → A) (fun _ => G.zero)
          (fun h => w ⟨i.val, h⟩) b e) (w i))
      (fun _ t => (Bool.ne_false_of_eq_true t rfl).elim) (fun _ _ => law.refl (w i)) b e t
  value (T i.val) rfl i.property

/-- Functions compared where a test succeeds are the functions on the indices passing the test:
restriction is an isomorphism with extension by zero as inverse. -/
theorem functionsOn_isIso {I : Type v} (T : I → Bool) :
    (G.functionsOn (fun i => Eq (T i) .true)).IsIso
      (G.pointwise (Subtype (fun i => Eq (T i) .true)))
      (fun v i => v i.val) (G.extend T) :=
  And.intro
    (And.intro (fun _ _ h i => h i.val i.property)
      (fun v w h i t => law.trans (law.extend_eqv T v ⟨i, t⟩)
        (law.trans (h ⟨i, t⟩) (law.symm (law.extend_eqv T w ⟨i, t⟩)))))
    (And.intro (fun _ _ _ => law.refl _)
      (And.intro (fun v i t => law.extend_eqv T (fun i => v i.val) ⟨i, t⟩)
        (law.extend_eqv T)))

end CommLaws

end Omega.GroupOps
