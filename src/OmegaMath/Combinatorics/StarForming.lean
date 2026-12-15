/-
Copyright (c) 2026 The Omega Institute and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaInit.Core

/-! Omega original.

Private clauses in star-forming sets and binary incidence. Adapted from PrivateClauses,
PortClauseOwnership, BareHeawoodPorts and HeawoodIncidence in the-omega-institute/subquorum-colorings
at 48728b42d39ab3de5de251c61da5a404ec418a69 (Apache-2.0).
The local support and ownership arguments need no decision procedure on vertices.
-/

noncomputable section
@[expose] public section

namespace Omega.StarForming

/-- Binary incidence pairing on the three low bits of the point and line labels. -/
def heawoodDot (first second : Nat) : Nat :=
  let two := Nat.succ (Nat.succ Nat.zero)
  let four := Nat.add two two
  let low := Nat.mul (Nat.mod first two) (Nat.mod second two)
  let mid := Nat.mul (Nat.mod (Nat.div first two) two) (Nat.mod (Nat.div second two) two)
  let high := Nat.mul (Nat.div first four) (Nat.div second four)
  Nat.mod (Nat.add (Nat.add low mid) high) two

variable {V : Type u}

inductive Clause (V : Type u) where
  | closed (center : V)
  | oriented (center neighbor : V)

def Valid (adj : V → V → Prop) : Clause V → Prop :=
  Clause.rec (fun _ => True) (fun c n => adj c n)

def Support (adj : V → V → Prop) : Clause V → V → Prop :=
  Clause.rec (fun c v => Or (Eq v c) (adj c v))
    (fun c n v => Or (Eq v c) (Or (And (adj c v) (Ne v n)) (And (adj n v) (Ne v c))))

def Hits (adj : V → V → Prop) (selected : V → Prop) : Prop :=
  ∀ clause, Valid adj clause → Exists (fun v => And (selected v) (Support adj clause v))

def Private (adj : V → V → Prop) (selected : V → Prop) (clause : Clause V) (owner : V) : Prop :=
  And (Valid adj clause) (And (Support adj clause owner)
    (∀ v, selected v → Support adj clause v → Eq v owner))

theorem private_owner_unique (adj : V → V → Prop) (selected : V → Prop)
    (clause : Clause V) (a b : V) (ha : selected a)
    (pa : Private adj selected clause a) (pb : Private adj selected clause b) : Eq a b :=
  pb.right.right a ha pa.right.left

theorem support_mono (inside ambient : V → V → Prop)
    (incl : ∀ x y, inside x y → ambient x y) (clause : Clause V) (v : V) :
    Support inside clause v → Support ambient clause v :=
  Clause.rec (motive := fun c => Support inside c v → Support ambient c v)
    (fun c h => Or.elim h Or.inl (fun edge => Or.inr (incl c v edge)))
    (fun c n h => Or.elim h Or.inl (fun sides => Or.inr (Or.elim sides
      (fun l => Or.inl ⟨incl c v l.left, l.right⟩)
      (fun r => Or.inr ⟨incl n v r.left, r.right⟩)))) clause

def BasedAt (internal : V → Prop) (port : V) : Clause V → Prop :=
  Clause.rec (fun c => Eq c port)
    (fun c n => Or (And (Eq c port) (internal n)) (And (Eq n port) (internal c)))

theorem external_neighbor_in_support (adj : V → V → Prop) (internal : V → Prop)
    (port v : V) (clause : Clause V) (based : BasedAt internal port clause)
    (outside : Not (internal v)) (edge : adj port v) : Support adj clause v :=
  let atPort : ∀ c, Eq c port → adj c v :=
    fun _ h => Eq.subst (motive := fun a => adj a v) h.symm edge
  let distinct : ∀ c, internal c → Ne v c :=
    fun _ h e => outside (Eq.subst (motive := internal) e.symm h)
  Clause.rec (motive := fun c => BasedAt internal port c → Support adj c v)
    (fun c h => Or.inr (atPort c h))
    (fun c n h => Or.elim h
      (fun left => Or.inr (Or.inl ⟨atPort c left.left, distinct n left.right⟩))
      (fun right => Or.inr (Or.inr ⟨atPort n right.left, distinct c right.right⟩))) clause based

theorem outside_neighbors_unique (adj : V → V → Prop) (internal selected : V → Prop)
    (port owner : V) (clause : Clause V) (based : BasedAt internal port clause)
    (owned : Private adj selected clause owner) :
    ∀ v, Not (internal v) → selected v → adj port v → Eq v owner :=
  fun v outside chosen edge => owned.right.right v chosen
    (external_neighbor_in_support adj internal port v clause based outside edge)

theorem internal_neighbors_omitted (adj : V → V → Prop) (selected internal : V → Prop)
    (port support : V) (boundary : And (Not (selected port))
      (∀ v, adj port v → selected v → Eq v support)) (external : Not (internal support)) :
    And (Not (selected port)) (∀ v, internal v → adj port v → Not (selected v)) :=
  ⟨boundary.left, fun v hv edge chosen =>
    external (Eq.subst (motive := internal) (boundary.right v edge chosen) hv)⟩

end Omega.StarForming
