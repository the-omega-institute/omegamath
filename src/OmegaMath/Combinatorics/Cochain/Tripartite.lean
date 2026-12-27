/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.SmallField.F2
public import OmegaMath.Combinatorics.Cochain.Bits
public import OmegaMath.Combinatorics.Cochain.TripartiteGroup

/-!
Omega original.

Binary cochains on complete tripartite graphs of any size. An edge joins two
vertices of different classes and a triangle takes one vertex from each class.
When every class has a vertex, an edge labelling has zero curl on every triangle
exactly when it is the gradient of a vertex labelling. This is the case of the
two-element group in the theorem for labels in any group.
-/

noncomputable section

@[expose] public section

namespace Omega.BinaryCochain

universe u v w

/-- A bit on every edge of the complete tripartite graph on three vertex classes. -/
structure Edge (A : Type u) (B : Type v) (C : Type w) where
  ab : A → B → Bool
  ac : A → C → Bool
  bc : B → C → Bool

/-- A bit on every vertex of the three classes. -/
structure Potential (A : Type u) (B : Type v) (C : Type w) where
  a : A → Bool
  b : B → Bool
  c : C → Bool

variable {A : Type u} {B : Type v} {C : Type w}

namespace Edge

/-- Two edge labellings have the same value on every edge. -/
def Same (f h : Edge A B C) : Prop :=
  And (∀ a b, Eq (f.ab a b) (h.ab a b))
    (And (∀ a c, Eq (f.ac a c) (h.ac a c)) (∀ b c, Eq (f.bc b c) (h.bc b c)))

/-- Add two edge labellings on every edge. -/
def add (f h : Edge A B C) : Edge A B C :=
  ⟨fun a b => xor (f.ab a b) (h.ab a b), fun a c => xor (f.ac a c) (h.ac a c),
    fun b c => xor (f.bc b c) (h.bc b c)⟩

/-- The edge labelling with value false on every edge. -/
def zero : Edge A B C := ⟨fun _ _ => .false, fun _ _ => .false, fun _ _ => .false⟩

/-- Every edge labelling agrees with itself. -/
theorem Same.refl (f : Edge A B C) : Same f f :=
  And.intro (fun _ _ => rfl) (And.intro (fun _ _ => rfl) (fun _ _ => rfl))

/-- Agreement on every edge is symmetric. -/
theorem Same.symm {f h : Edge A B C} (s : Same f h) : Same h f :=
  And.intro (fun a b => (s.left a b).symm)
    (And.intro (fun a c => (s.right.left a c).symm) (fun b c => (s.right.right b c).symm))

/-- Agreement on every edge is transitive. -/
theorem Same.trans {f h k : Edge A B C} (s : Same f h) (t : Same h k) : Same f k :=
  And.intro (fun a b => (s.left a b).trans (t.left a b))
    (And.intro (fun a c => (s.right.left a c).trans (t.right.left a c))
      (fun b c => (s.right.right b c).trans (t.right.right b c)))

end Edge

/-- The gradient of a vertex labelling adds the two end values on each edge. -/
def d0 (g : Potential A B C) : Edge A B C :=
  ⟨fun a b => xor (g.a a) (g.b b), fun a c => xor (g.a a) (g.c c),
    fun b c => xor (g.b b) (g.c c)⟩

/-- The curl of an edge labelling adds the three edge values around each triangle. -/
def d1 (f : Edge A B C) (a : A) (b : B) (c : C) : Bool :=
  xor (xor (f.ab a b) (f.ac a c)) (f.bc b c)

/-- A gradient has zero curl on every triangle. -/
theorem d1_d0 (g : Potential A B C) (a : A) (b : B) (c : C) :
    Eq (d1 (d0 g) a b c) .false :=
  identity3 (fun x y z => xor (xor (xor x y) (xor x z)) (xor y z)) (fun _ _ _ => .false) rfl
    (g.a a) (g.b b) (g.c c)

/-- The curl is additive. -/
theorem d1_add (f h : Edge A B C) (a : A) (b : B) (c : C) :
    Eq (d1 (f.add h) a b c) (xor (d1 f a b c) (d1 h a b c)) :=
  (congrArg (fun x => xor x (xor (f.bc b c) (h.bc b c)))
    (xor_interchange (f.ab a b) (h.ab a b) (f.ac a c) (h.ac a c))).trans
    (xor_interchange _ _ _ _)

/-- Edge labellings that agree on every edge have the same curl. -/
theorem d1_congr {f h : Edge A B C} (s : Edge.Same f h) (a : A) (b : B) (c : C) :
    Eq (d1 f a b c) (d1 h a b c) :=
  xor_congr (xor_congr (s.left a b) (s.right.left a c)) (s.right.right b c)

/-- Adding a gradient leaves the curl unchanged. -/
theorem d1_add_d0 (f : Edge A B C) (g : Potential A B C) (a : A) (b : B) (c : C) :
    Eq (d1 (f.add (d0 g)) a b c) (d1 f a b c) :=
  (d1_add f (d0 g) a b c).trans (congrArg (xor (d1 f a b c)) (d1_d0 g a b c))

/-- The vertex labelling read from one edge row at `a₀` and one edge column at `b₀`. -/
def anchored (a₀ : A) (b₀ : B) (f : Edge A B C) : Potential A B C :=
  ⟨fun a => f.ab a b₀, fun b => xor (f.ab a₀ b) (f.ab a₀ b₀),
    fun c => xor (f.ac a₀ c) (f.ab a₀ b₀)⟩

/-! ## The two-element group -/

/-- The bits with exclusive or as addition. Every bit is its own negative. -/
def bitGroup : AddGroup Bool :=
  AddGroup.ofOperations .false (fun a b => xor a b) (fun a => a)

/-- The bits satisfy the group laws. -/
theorem bitGroup_laws : bitGroup.Laws :=
  And.intro xor_assoc (And.intro xor_false_left xor_self)

/-- The bits with exclusive or are the additive group of the field with two elements: reading the
Boolean value carries addition to addition, and rebuilding the element undoes it on both sides. -/
theorem bitGroup_equiv_F2 :
    And (∀ a b : F2, Eq (a.add b).toBool (bitGroup.add a.toBool b.toBool))
      (And (∀ a : F2, Eq (F2.ofBool a.toBool) a) (∀ b : Bool, Eq (F2.ofBool b).toBool b)) :=
  And.intro
    (F2.rec (motive := fun a => ∀ b, Eq (F2.add a b).toBool (bitGroup.add a.toBool b.toBool))
      (F2.rec rfl rfl) (F2.rec rfl rfl))
    (And.intro F2.ofBool_toBool F2.toBool_ofBool)

/-- A binary edge labelling as an edge labelling with values in the two-element group. -/
def Edge.toGroup (f : Edge A B C) : GroupCochain.Edge Bool A B C := ⟨f.ab, f.ac, f.bc⟩

/-- An edge labelling with values in the two-element group as a binary edge labelling. -/
def Edge.ofGroup (f : GroupCochain.Edge Bool A B C) : Edge A B C := ⟨f.ab, f.ac, f.bc⟩

/-- A binary vertex labelling as one with values in the two-element group. -/
def Potential.toGroup (g : Potential A B C) : GroupCochain.Potential Bool A B C :=
  ⟨g.a, g.b, g.c⟩

/-- A vertex labelling with values in the two-element group as a binary one. -/
def Potential.ofGroup (g : GroupCochain.Potential Bool A B C) : Potential A B C :=
  ⟨g.a, g.b, g.c⟩

/-- Binary edge and vertex labellings and those with values in the two-element group are the
same data: both conversions undo each other. -/
theorem group_round_trips :
    And (And (∀ f : Edge A B C, Eq (Edge.ofGroup f.toGroup) f)
        (∀ f : GroupCochain.Edge Bool A B C, Eq (Edge.ofGroup f).toGroup f))
      (And (∀ g : Potential A B C, Eq (Potential.ofGroup g.toGroup) g)
        (∀ g : GroupCochain.Potential Bool A B C, Eq (Potential.ofGroup g).toGroup g)) :=
  And.intro (And.intro (fun _ => rfl) (fun _ => rfl)) (And.intro (fun _ => rfl) (fun _ => rfl))

/-- The curl vanishes on every triangle exactly when the labels compose in the two-element
group. -/
theorem composes_toGroup_iff (f : Edge A B C) :
    Iff (GroupCochain.Composes bitGroup f.toGroup) (∀ a b c, Eq (d1 f a b c) .false) :=
  have reorder : ∀ p q r, Eq (xor (xor p r) q) (xor (xor p q) r) :=
    identity3 (fun p q r => xor (xor p r) q) (fun p q r => xor (xor p q) r) rfl
  Iff.intro
    (fun composes a b c => (reorder (f.ab a b) (f.ac a c) (f.bc b c)).symm.trans
      ((xor_eq_false_iff _ _).mpr (composes a b c)))
    (fun closed a b c => (xor_eq_false_iff _ _).mp
      ((reorder (f.ab a b) (f.ac a c) (f.bc b c)).trans (closed a b c)))

/-- Being the gradient of a vertex labelling is the same for bits and for the two-element
group. -/
theorem isGradient_toGroup_iff (f : Edge A B C) (g : Potential A B C) :
    Iff (GroupCochain.IsGradient bitGroup f.toGroup g.toGroup) (Edge.Same f (d0 g)) :=
  Iff.intro (fun gradient => gradient) (fun same => same)

/-- An edge labelling with zero curl is the gradient of its anchored vertex labelling. -/
theorem same_d0_anchored (a₀ : A) (b₀ : B) (c₀ : C) {f : Edge A B C}
    (closed : ∀ a b c, Eq (d1 f a b c) .false) : Edge.Same f (d0 (anchored a₀ b₀ f)) :=
  (isGradient_toGroup_iff f (anchored a₀ b₀ f)).mp
    (GroupCochain.isGradient_anchored bitGroup_laws a₀ b₀ c₀
      ((composes_toGroup_iff f).mpr closed))

/-- On a complete tripartite graph with a vertex in every class, the curl vanishes on every
triangle exactly when the labelling is the gradient of its anchored vertex labelling. -/
theorem closed_iff_same_anchored (a₀ : A) (b₀ : B) (c₀ : C) (f : Edge A B C) :
    Iff (∀ a b c, Eq (d1 f a b c) .false) (Edge.Same f (d0 (anchored a₀ b₀ f))) :=
  Iff.intro (same_d0_anchored a₀ b₀ c₀)
    (fun same a b c => (d1_congr same a b c).trans (d1_d0 _ a b c))

/-- On a complete tripartite graph with a vertex in every class, the curl vanishes on every
triangle exactly when the labelling is a gradient. -/
theorem closed_iff_gradient (a₀ : A) (b₀ : B) (c₀ : C) (f : Edge A B C) :
    Iff (∀ a b c, Eq (d1 f a b c) .false) (Exists (fun g => Edge.Same f (d0 g))) :=
  Iff.intro (fun closed => Exists.intro _ (same_d0_anchored a₀ b₀ c₀ closed))
    (fun found => found.elim (fun g same a b c =>
      (d1_congr same a b c).trans (d1_d0 g a b c)))

/-- Two edge labellings have the same curl exactly when they differ by a gradient. -/
theorem same_curl_iff (a₀ : A) (b₀ : B) (c₀ : C) (f h : Edge A B C) :
    Iff (∀ a b c, Eq (d1 f a b c) (d1 h a b c))
      (Exists (fun g => Edge.Same (f.add (d0 g)) h)) :=
  Iff.intro
    (fun equal => ((closed_iff_gradient a₀ b₀ c₀ (f.add h)).mp (fun a b c =>
      (d1_add f h a b c).trans ((xor_eq_false_iff _ _).mpr (equal a b c)))).elim
      (fun g same =>
        have cancel : ∀ x y, Eq (xor x (xor x y)) y :=
          identity2 (fun x y => xor x (xor x y)) (fun _ y => y) rfl
        Exists.intro g (And.intro
          (fun a b => (congrArg (xor (f.ab a b)) (same.left a b)).symm.trans (cancel _ _))
          (And.intro
            (fun a c => (congrArg (xor (f.ac a c)) (same.right.left a c)).symm.trans
              (cancel _ _))
            (fun b c => (congrArg (xor (f.bc b c)) (same.right.right b c)).symm.trans
              (cancel _ _))))))
    (fun found => found.elim (fun g same a b c =>
      (d1_add_d0 f g a b c).symm.trans (d1_congr same a b c)))

private theorem cross {p q r s : Bool} (h : Eq (xor p q) (xor r s)) :
    Eq (xor p r) (xor q s) :=
  (xor_eq_false_iff _ _).mp ((xor_interchange p r q s).trans ((xor_eq_false_iff _ _).mpr h))

private theorem shift {p q k : Bool} (h : Eq (xor p q) k) : Eq p (xor q k) :=
  (identity2 (fun p _ => p) (fun p q => xor q (xor p q)) rfl p q).trans (congrArg (xor q) h)

/-- With a vertex in the first two classes, two vertex labellings have the same gradient
exactly when one constant bit added to every vertex takes the second to the first. -/
theorem same_gradient_iff (a₀ : A) (b₀ : B) (g h : Potential A B C) :
    Iff (Edge.Same (d0 g) (d0 h))
      (Exists (fun k => And (∀ a, Eq (g.a a) (xor (h.a a) k))
        (And (∀ b, Eq (g.b b) (xor (h.b b) k)) (∀ c, Eq (g.c c) (xor (h.c c) k))))) :=
  Iff.intro
    (fun same => Exists.intro (xor (g.a a₀) (h.a a₀)) (And.intro
      (fun a => shift ((cross (same.left a b₀)).trans (cross (same.left a₀ b₀)).symm))
      (And.intro (fun b => shift (cross (same.left a₀ b)).symm)
        (fun c => shift (cross (same.right.left a₀ c)).symm))))
    (fun found => found.elim (fun k at_ =>
      have cancel : ∀ x y, Eq (xor (xor x k) (xor y k)) (xor x y) :=
        fun x y => identity3 (fun x y k => xor (xor x k) (xor y k)) (fun x y _ => xor x y) rfl
          x y k
      And.intro (fun a b => (xor_congr (at_.left a) (at_.right.left b)).trans (cancel _ _))
        (And.intro
          (fun a c => (xor_congr (at_.left a) (at_.right.right c)).trans (cancel _ _))
          (fun b c => (xor_congr (at_.right.left b) (at_.right.right c)).trans (cancel _ _)))))

/-- The labelling of a four-cycle, with an empty third class, that is true on one edge. -/
def oneEdge : Edge Bool Bool Empty :=
  ⟨fun a b => Bool.and a b, fun _ _ => .false, fun _ _ => .false⟩

/-- The third class must have a vertex: with two classes of two vertices and an empty third
class, a labelling with zero curl on every triangle need not be a gradient. -/
theorem empty_class_counterexample :
    And (∀ a b c, Eq (d1 oneEdge a b c) .false)
      (Not (Exists (fun g => Edge.Same oneEdge (d0 g)))) :=
  And.intro (fun _ _ c => c.elim) (fun found => found.elim (fun g same =>
    Bool.ne_false_of_eq_true (parity2_congr same.left).symm
      ((parity2_xor (fun a _ => g.a a) (fun _ b => g.b b)).trans
        (xor_congr (parity2_columns g.a) (parity2_rows g.b)))))

end Omega.BinaryCochain
