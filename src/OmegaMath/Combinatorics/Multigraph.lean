/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Data.Enumeration

/-!
Omega original.

Finite directed multigraphs and their linked classes. Processing the edges one by one computes a
representative of every class, so that linkedness is decided by comparing representatives.
-/

noncomputable section

@[expose] public section

namespace Omega

/-- A finite list of edges with a source and a target in a type with an equality test. Repeated
edges and loops are allowed, and the vertices need not be finite in number. -/
structure Multigraph (E : Type u) (V : Type v) where
  edges : Enumeration E
  test : EqTest V
  source : E → V
  target : E → V

namespace Multigraph

variable {E : Type u} {V : Type v} (M : Multigraph E V)

/-- Two vertices are linked when a finite chain of edges, each crossed in either direction,
joins them. -/
inductive Linked : V → V → Prop where
  | edge (e : E) : Linked (M.source e) (M.target e)
  | refl (x : V) : Linked x x
  | symm {x y : V} : Linked x y → Linked y x
  | trans {x y z : V} : Linked x y → Linked y z → Linked x z

/-- Replace the vertex `a` by `b` and keep every other vertex. -/
def redirect (a b x : V) : V := Bool.rec (motive := fun _ => V) x b (M.test.same a x)

/-- The representative of a vertex after merging the ends of the listed edges, from the last edge
of the list to the first. -/
def representativeAfter (es : List E) : V → V :=
  List.rec (motive := fun _ => V → V) (fun x => x)
    (fun e _ rep x => M.redirect (rep (M.source e)) (rep (M.target e)) (rep x)) es

/-- The representative of the linked class of a vertex. -/
def representative : V → V := M.representativeAfter M.edges.list

/-- The computed test whether two vertices are linked. -/
def linkedTest (x y : V) : Bool := M.test.same (M.representative x) (M.representative y)

/-- Redirecting returns the target when the vertex is `a`, and otherwise the vertex. -/
theorem redirect_cases (a b x : V) :
    Or (And (Eq a x) (Eq (M.redirect a b x) b)) (And (Not (Eq a x)) (Eq (M.redirect a b x) x)) :=
  (bool_cases (M.test.same a x)).elim
    (fun f => Or.inr (And.intro
      (fun h => Bool.ne_false_of_eq_true ((M.test.same_iff a x).mpr h) f)
      (congrArg (fun t => Bool.rec (motive := fun _ => V) x b t) f)))
    (fun t => Or.inl (And.intro ((M.test.same_iff a x).mp t)
      (congrArg (fun t => Bool.rec (motive := fun _ => V) x b t) t)))

/-- Every vertex is linked to its representative at every stage. -/
theorem linked_representativeAfter (es : List E) (x : V) :
    M.Linked x (M.representativeAfter es x) :=
  List.rec (motive := fun es => ∀ x, M.Linked x (M.representativeAfter es x))
    (fun x => .refl x)
    (fun e es ih x =>
      (M.redirect_cases (M.representativeAfter es (M.source e))
        (M.representativeAfter es (M.target e)) (M.representativeAfter es x)).elim
        (fun h => Eq.subst (motive := M.Linked x) h.right.symm
          (((ih x).trans (Eq.subst (motive := fun y => M.Linked y (M.source e)) h.left
            (ih (M.source e)).symm)).trans ((Linked.edge e).trans (ih (M.target e)))))
        (fun h => Eq.subst (motive := M.Linked x) h.right.symm (ih x))) es x

private theorem redirect_self (a b : V) : Eq (M.redirect a b a) b :=
  (M.redirect_cases a b a).elim (fun h => h.right) (fun h => (h.left rfl).elim)

private theorem redirect_target (a b : V) : Eq (M.redirect a b b) b :=
  (M.redirect_cases a b b).elim (fun h => h.right) (fun h => h.right)

private theorem merged (es : List E) (e : E) :
    Or (Eq (countTrue (M.edges.test.same e) es) Nat.zero)
      (Eq (M.representativeAfter es (M.source e)) (M.representativeAfter es (M.target e))) :=
  List.rec
    (motive := fun es => Or (Eq (countTrue (M.edges.test.same e) es) Nat.zero)
      (Eq (M.representativeAfter es (M.source e)) (M.representativeAfter es (M.target e))))
    (Or.inl rfl)
    (fun e' es ih =>
      (bool_cases (M.edges.test.same e e')).elim
        (fun f => ih.elim
          (fun h => Or.inl ((congrArg (fun b => Bool.rec (motive := fun _ => Nat)
            (countTrue (M.edges.test.same e) es) (countTrue (M.edges.test.same e) es).succ b)
              f).trans h))
          (fun h => Or.inr (congrArg (M.redirect _ _) h)))
        (fun t => Or.inr (Eq.subst
          (motive := fun e' => Eq (M.representativeAfter (.cons e' es) (M.source e))
            (M.representativeAfter (.cons e' es) (M.target e)))
          ((M.edges.test.same_iff e e').mp t)
          ((M.redirect_self _ _).trans (M.redirect_target _ _).symm)))) es

/-- The two ends of an edge have the same representative. -/
theorem representative_edge (e : E) :
    Eq (M.representative (M.source e)) (M.representative (M.target e)) :=
  (M.merged M.edges.list e).elim
    (fun h => (Nat.noConfusion ((M.edges.once e).symm.trans h) :)) (fun h => h)

/-- Every vertex is linked to its representative. -/
theorem linked_representative (x : V) : M.Linked x (M.representative x) :=
  M.linked_representativeAfter M.edges.list x

/-- Two vertices are linked exactly when they have the same representative. -/
theorem linked_iff (x y : V) :
    Iff (M.Linked x y) (Eq (M.representative x) (M.representative y)) :=
  Iff.intro
    (fun h => Linked.rec (motive := fun x y _ => Eq (M.representative x) (M.representative y))
      M.representative_edge (fun _ => rfl) (fun _ h => h.symm) (fun _ _ h g => h.trans g) h)
    (fun h => (M.linked_representative x).trans
      (Eq.subst (motive := fun z => M.Linked z y) h.symm (M.linked_representative y).symm))

/-- A representative represents itself. -/
theorem representative_idem (x : V) :
    Eq (M.representative (M.representative x)) (M.representative x) :=
  ((M.linked_iff x (M.representative x)).mp (M.linked_representative x)).symm

/-- The computed test succeeds exactly on linked vertices. -/
theorem linkedTest_iff (x y : V) : Iff (Eq (M.linkedTest x y) .true) (M.Linked x y) :=
  (M.test.same_iff _ _).trans (M.linked_iff x y).symm

/-- Two vertices are linked or they are not. -/
theorem linked_or_not (x y : V) : Or (M.Linked x y) (Not (M.Linked x y)) :=
  (M.test.eq_or_ne (M.representative x) (M.representative y)).elim
    (fun h => Or.inl ((M.linked_iff x y).mpr h))
    (fun h => Or.inr (fun g => h ((M.linked_iff x y).mp g)))

/-- Linked vertices give the same answers to the test of a third vertex. -/
theorem linkedTest_congr (x : V) {y z : V} (h : M.Linked y z) :
    Eq (M.linkedTest x y) (M.linkedTest x z) :=
  congrArg (M.test.same (M.representative x)) ((M.linked_iff y z).mp h)

/-- Linked vertices have the same class. -/
theorem linkedTest_congr_left {x y : V} (h : M.Linked x y) (z : V) :
    Eq (M.linkedTest x z) (M.linkedTest y z) :=
  congrArg (fun a => M.test.same a (M.representative z)) ((M.linked_iff x y).mp h)

end Multigraph

end Omega
