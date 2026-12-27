/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaInit.Core

/-!
Omega original.

Why the theorems on order-reversing involutions of a power set speak of Boolean subsets. When a
subset is an arbitrary predicate, an inhabited type has an order-reversing involution of its
subsets only if every proposition is true or false, and the description of these involutions on a
one-point type is equivalent to that principle.
-/

noncomputable section

@[expose] public section

namespace Omega.DeMorgan.Propositional

open Omega

variable {X : Type u}

/-- Every element with `S` has `T`. -/
def Included (S T : X → Prop) : Prop := ∀ x, S x → T x

/-- The operator on predicates reverses inclusion. -/
def Antitone (k : (X → Prop) → X → Prop) : Prop := ∀ S T, Included S T → Included (k T) (k S)

/-- Applying the operator on predicates twice gives an equivalent predicate. -/
def Involutive (k : (X → Prop) → X → Prop) : Prop := ∀ S x, Iff (k (k S) x) (S x)

/-- The operator sends every predicate to the negation of its preimage under `s`. -/
def HasShape (k : (X → Prop) → X → Prop) (s : X → X) : Prop :=
  ∀ S x, Iff (k S x) (Not (S (s x)))

private theorem included_of_left {k : (X → Prop) → X → Prop} (anti : Antitone k)
    (inv : Involutive k) {S T : X → Prop} (h : Included (k S) T) : Included (k T) S :=
  fun x e => (inv S x).mp (anti _ _ h x e)

private theorem full_empty {k : (X → Prop) → X → Prop} (anti : Antitone k)
    (inv : Involutive k) (x : X) : Not (k (fun _ => True) x) :=
  included_of_left anti inv (S := fun _ => False) (fun _ _ => True.intro) x

/-- **Order-reversing involutions of all subsets need excluded middle.** If the predicates on an
inhabited type have an order-reversing involution, every proposition is true or false. -/
theorem excluded_middle_of_antitone_involutive (x : X) {k : (X → Prop) → X → Prop}
    (anti : Antitone k) (inv : Involutive k) (p : Prop) : Or p (Not p) :=
  have left : Included (k (fun _ => p)) (fun _ => Not p) := fun y h hp =>
    full_empty anti inv y (anti (fun _ => True) (fun _ => p) (fun _ _ => hp) y h)
  have right : Included (k (fun _ => Not p)) (fun _ => p) := included_of_left anti inv left
  have none : Included (k (fun _ => Or p (Not p))) (k (fun _ => True)) := fun y h =>
    False.elim (left y (anti (fun _ => p) _ (fun _ => Or.inl) y h)
      (right y (anti (fun _ => Not p) _ (fun _ => Or.inr) y h)))
  included_of_left anti inv none x ((inv (fun _ => True) x).mpr True.intro)

private theorem complement_antitone : Antitone (fun (S : X → Prop) x => Not (S x)) :=
  fun _ _ h x n s => n (h x s)

private theorem not_not_iff (em : ∀ p : Prop, Or p (Not p)) (p : Prop) : Iff (Not (Not p)) p :=
  ⟨fun h => (em p).elim (fun hp => hp) (fun n => False.elim (h n)), fun hp n => n hp⟩

/-- The predicates on an inhabited type have an order-reversing involution if and only if every
proposition is true or false. -/
theorem exists_antitone_involutive_iff (x : X) :
    Iff (Exists fun k : (X → Prop) → X → Prop => And (Antitone k) (Involutive k))
      (∀ p : Prop, Or p (Not p)) :=
  ⟨fun ⟨_, anti, inv⟩ => excluded_middle_of_antitone_involutive x anti inv,
    fun em => ⟨fun S x => Not (S x), complement_antitone, fun S x => not_not_iff em (S x)⟩⟩

/-- **The shape theorem for all subsets of a point is excluded middle.** For a type with exactly one
element, the statement that the order-reversing involutions of the predicates are the negated
preimages under a unique involution of the type holds if and only if every proposition is true or
false. -/
theorem shape_iff_excluded_middle (x : X) (only : ∀ y, Eq y x) :
    Iff (∀ k : (X → Prop) → X → Prop, Iff (And (Antitone k) (Involutive k))
        (Exists fun s : X → X => And (∀ y, Eq (s (s y)) y) (And (HasShape k s)
          (∀ t : X → X, HasShape k t → ∀ y, Eq (t y) (s y)))))
      (∀ p : Prop, Or p (Not p)) :=
  have same (a b : X) : Eq a b := (only a).trans (only b).symm
  ⟨fun h =>
      let ⟨anti, inv⟩ := (h (fun S y => Not (S y))).mpr ⟨fun y => y, fun _ => rfl,
        fun _ _ => Iff.rfl, fun _ _ _ => same _ _⟩
      excluded_middle_of_antitone_involutive x anti inv,
    fun em k => ⟨fun ⟨anti, inv⟩ => ⟨fun y => y, fun _ => rfl,
        fun S y => ⟨fun h hS => full_empty anti inv y (anti (fun _ => True) S
            (fun z _ => Eq.subst (motive := S) (same y z) hS) y h),
          fun n => anti S (fun _ => False) (fun z hS => n (Eq.subst (motive := S) (same z y) hS)) y
            (anti (fun _ => False) (k (fun _ => True)) (fun _ h => False.elim h) y
              ((inv (fun _ => True) y).mpr True.intro))⟩, fun _ _ _ => same _ _⟩,
      fun ⟨s, square, hs, _⟩ => ⟨fun S T sub y h => (hs S y).mpr (fun m =>
          (hs T y).mp h (sub _ m)),
        fun S y => Iff.trans (hs (k S) y) (Iff.trans (not_congr (hs S (s y)))
          (Iff.trans (not_not_iff em _) (Eq.subst (motive := fun z => Iff (S z) (S y))
            (square y).symm Iff.rfl)))⟩⟩⟩

end Omega.DeMorgan.Propositional
