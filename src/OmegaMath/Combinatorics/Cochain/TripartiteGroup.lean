/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.Group.Operations

/-!
Omega original.

Edge labellings of a complete tripartite graph with values in any group, not
necessarily commutative. When every class has a vertex, the labels compose around
every triangle exactly when each label is the difference of two vertex labels.
-/

noncomputable section

@[expose] public section

namespace Omega.GroupCochain

universe u v w m

/-- A value on every edge of the complete tripartite graph on three vertex classes. -/
structure Edge (M : Type m) (A : Type u) (B : Type v) (C : Type w) where
  ab : A → B → M
  ac : A → C → M
  bc : B → C → M

/-- A value on every vertex of the three classes. -/
structure Potential (M : Type m) (A : Type u) (B : Type v) (C : Type w) where
  a : A → M
  b : B → M
  c : C → M

variable {M : Type m} {A : Type u} {B : Type v} {C : Type w} {G : AddGroup M}

/-- On every triangle the first two labels add to the third. -/
def Composes (G : AddGroup M) (f : Edge M A B C) : Prop :=
  ∀ a b c, Eq (G.add (f.ab a b) (f.bc b c)) (f.ac a c)

/-- Every edge label is the label of its first vertex minus that of its second vertex. -/
def IsGradient (G : AddGroup M) (f : Edge M A B C) (g : Potential M A B C) : Prop :=
  And (∀ a b, Eq (f.ab a b) (G.sub (g.a a) (g.b b)))
    (And (∀ a c, Eq (f.ac a c) (G.sub (g.a a) (g.c c)))
      (∀ b c, Eq (f.bc b c) (G.sub (g.b b) (g.c c))))

/-- The vertex labelling read from one edge row at `a₀` and one edge column at `b₀`. -/
def anchored (G : AddGroup M) (a₀ : A) (b₀ : B) (f : Edge M A B C) : Potential M A B C :=
  ⟨fun a => f.ab a b₀, fun b => G.add (G.neg (f.ab a₀ b)) (f.ab a₀ b₀),
    fun c => G.add (G.neg (f.ac a₀ c)) (f.ab a₀ b₀)⟩

private theorem add_zero (laws : G.Laws) (x : M) : Eq (G.add x G.zero) x :=
  (congrArg (G.add x) (laws.right.right x)).symm.trans ((laws.left x (G.neg x) x).symm.trans
    ((congrArg (fun y => G.add y x) (AddGroup.addNegCancel laws x)).trans (laws.right.left x)))

private theorem neg_add_cancel_left (laws : G.Laws) (x y : M) :
    Eq (G.add (G.neg x) (G.add x y)) y :=
  (laws.left (G.neg x) x y).symm.trans
    ((congrArg (fun z => G.add z y) (laws.right.right x)).trans (laws.right.left y))

private theorem add_sub_cancel (laws : G.Laws) (x y : M) : Eq (G.sub (G.add x y) y) x :=
  (laws.left x y (G.neg y)).trans
    ((congrArg (G.add x) (AddGroup.addNegCancel laws y)).trans (add_zero laws x))

private theorem eq_sub (laws : G.Laws) {x y z : M} (h : Eq (G.add x y) z) : Eq x (G.sub z y) :=
  (add_sub_cancel laws x y).symm.trans (congrArg (fun z => G.sub z y) h)

/-- Labels that compose around every triangle are the gradient of the anchored labelling. -/
theorem isGradient_anchored (laws : G.Laws) (a₀ : A) (b₀ : B) (c₀ : C) {f : Edge M A B C}
    (composes : Composes G f) : IsGradient G f (anchored G a₀ b₀ f) :=
  have cancelRight : ∀ {x y : M} (z : M), Eq (G.add x z) (G.add y z) → Eq x y :=
    fun {_ y} z h => (eq_sub laws h).trans (add_sub_cancel laws y z)
  have square : ∀ a b, Eq (G.add (f.ab a b) (G.add (G.neg (f.ab a₀ b)) (f.ab a₀ b₀)))
      (f.ab a b₀) := fun a b => cancelRight (f.bc b₀ c₀)
    ((laws.left _ _ _).trans ((congrArg (G.add (f.ab a b)) ((laws.left _ _ _).trans
      ((congrArg (G.add (G.neg (f.ab a₀ b)))
        ((composes a₀ b₀ c₀).trans (composes a₀ b c₀).symm)).trans
        (neg_add_cancel_left laws _ _)))).trans
      ((composes a b c₀).trans (composes a b₀ c₀).symm)))
  have triangle : ∀ a c, Eq (G.add (f.ac a c) (G.add (G.neg (f.ac a₀ c)) (f.ab a₀ b₀)))
      (f.ab a b₀) := fun a c => cancelRight (f.bc b₀ c)
    ((laws.left _ _ _).trans ((congrArg (G.add (f.ac a c)) ((laws.left _ _ _).trans
      ((congrArg (G.add (G.neg (f.ac a₀ c))) (composes a₀ b₀ c)).trans
        (laws.right.right _)))).trans
      ((add_zero laws _).trans (composes a b₀ c).symm)))
  have side : ∀ b c, Eq (G.add (f.bc b c) (G.neg (f.ac a₀ c))) (G.neg (f.ab a₀ b)) := fun b c =>
    (neg_add_cancel_left laws (f.ab a₀ b) _).symm.trans
      ((congrArg (G.add (G.neg (f.ab a₀ b))) ((laws.left _ _ _).symm.trans
        ((congrArg (fun x => G.add x (G.neg (f.ac a₀ c))) (composes a₀ b c)).trans
          (AddGroup.addNegCancel laws _)))).trans (add_zero laws _))
  And.intro (fun a b => eq_sub laws (square a b))
    (And.intro (fun a c => eq_sub laws (triangle a c))
      (fun b c => eq_sub laws ((laws.left _ _ _).symm.trans
        (congrArg (fun x => G.add x (f.ab a₀ b₀)) (side b c)))))

/-- The labels of a gradient compose around every triangle. -/
theorem composes_of_isGradient (laws : G.Laws) {f : Edge M A B C} {g : Potential M A B C}
    (gradient : IsGradient G f g) : Composes G f := fun a b c =>
  (congrArg (fun x => G.add x (f.bc b c)) (gradient.left a b)).trans
    ((congrArg (G.add (G.sub (g.a a) (g.b b))) (gradient.right.right b c)).trans
      ((laws.left _ _ _).trans
        ((congrArg (G.add (g.a a)) (neg_add_cancel_left laws (g.b b) _)).trans
          (gradient.right.left a c).symm)))

/-- In any group, on a complete tripartite graph with a vertex in every class, the edge
labels satisfy `f.ab a b + f.bc b c = f.ac a c` on every triangle, in this order, exactly
when there is a vertex labelling `g` with each edge label the label of its first vertex
minus that of its second, `g.a a + (-g.b b)` for an edge from the first class to the second.
The order matters when the group is not commutative. The group laws are equalities of
elements, so a carrier whose laws hold only up to an equivalence relation is not covered. -/
theorem composes_iff_gradient (laws : G.Laws) (a₀ : A) (b₀ : B) (c₀ : C)
    (f : Edge M A B C) : Iff (Composes G f) (Exists (IsGradient G f)) :=
  Iff.intro (fun composes => Exists.intro _ (isGradient_anchored laws a₀ b₀ c₀ composes))
    (fun found => found.elim (fun _ gradient => composes_of_isGradient laws gradient))

end Omega.GroupCochain
