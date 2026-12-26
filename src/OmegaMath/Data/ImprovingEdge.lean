/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Data.Nat
import OmegaMath.Data.Pigeonhole

/-! Omega original.

Search for an edge of a weighted graph that improves the label of its end.
-/

noncomputable section
@[expose] public section

namespace Omega.ImprovingEdge
open Omega

/-- Some edge improves the label of its end. -/
def Improvable {V : Type} (edge : V → V → Nat → Prop) (d : V → Nat) : Prop :=
  Exists (fun x => Exists (fun y => Exists (fun w =>
    And (edge x y w) (Nat.lt ((d x).add w) (d y)))))

/-- A finite family of edges contains one that improves a label, or none does. -/
theorem improve_family {V : Type} {edge : V → V → Nat → Prop} (m : Nat) {source target : Nat → V}
    {weight : Nat → Nat} (edges : ∀ k, Nat.lt k m → edge (source k) (target k) (weight k))
    (d : V → Nat) : Or (Improvable edge d)
      (∀ k, Nat.lt k m → Nat.le (d (target k)) ((d (source k)).add (weight k))) :=
  (Pigeonhole.all_or_exists (P := fun _ => Improvable edge d)
    (Q := fun k => Nat.lt k m → Nat.le (d (target k)) ((d (source k)).add (weight k))) m
    (fun k _ => (Nat.lt_or_ge k m).elim
      (fun inside => (Nat.lt_or_ge ((d (source k)).add (weight k)) (d (target k))).elim
        (fun h => Or.inl (Exists.intro _ (Exists.intro _ (Exists.intro _
          (And.intro (edges k inside) h)))))
        (fun h => Or.inr (fun _ => h)))
      (fun outside => Or.inr (fun inside => False.elim (Nat.lt_irrefl k
        (Nat.lt_of_lt_of_le inside outside)))))).elim
    (fun every => Or.inr (fun k inside => every k (Nat.le_of_lt inside) inside))
    (fun found => found.elim (fun _ h => Or.inl h.right))

/-- Either some edge is found, or both searches end without one. -/
theorem or_both {A B C : Prop} (h : Or C A) (g : Or C B) : Or C (And A B) :=
  h.elim Or.inl (fun a => g.elim Or.inl (fun b => Or.inr (And.intro a b)))

end Omega.ImprovingEdge
