/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import OmegaMath.Computability.ArchiveClockObservedPhaseGraph
import all OmegaMath.Computability.ArchiveClockObservedPhaseGraph
import Init.Data.List.Erase
import Init.Data.List.Nat.Count
import Init.Data.List.FinRange
import Init.Omega

public section
namespace Omega.Computability.ArchiveTables.ArchivePhaseGraph

private structure ComponentLabels (V : Type) where
  label : V → V
  representatives : List V
  nodup : representatives.Nodup
  covers : ∀ v, v ∈ representatives ↔ ∃ a, label a = v

private def mergeLabels {V : Type} [DecidableEq V] (label : V → V) (a b v : V) : V :=
  if label v = label b then label a else label v

private theorem mergeLabels_eq {V : Type} [DecidableEq V] (label : V → V) (a b x y : V) :
    mergeLabels label a b x = mergeLabels label a b y ↔
      label x = label y ∨ (label x = label a ∧ label y = label b) ∨
        (label x = label b ∧ label y = label a) := by
  unfold mergeLabels
  by_cases bx : label x = label b
  · by_cases by' : label y = label b
    · simp [bx,by']
    · simp [bx,by',Ne.symm by']
      exact ⟨Eq.symm,Eq.symm⟩
  · by_cases by' : label y = label b
    · simp [bx,by',eq_comm]
    · simp [bx,by']

private def ComponentLabels.merge {V : Type} [DecidableEq V] (state : ComponentLabels V)
    (a b : V) : ComponentLabels V :=
  if already : state.label a = state.label b then state else {
    label := mergeLabels state.label a b
    representatives := state.representatives.erase (state.label b)
    nodup := state.nodup.erase _
    covers := by
      intro v
      by_cases dropped : v = state.label b
      · subst v
        have missing := state.nodup.not_mem_erase (a := state.label b)
        have notLabel : ¬ ∃ x, mergeLabels state.label a b x = state.label b := by
          rintro ⟨x,label⟩
          unfold mergeLabels at label
          split at label
          · exact already label
          · contradiction
        simp [missing, notLabel]
      · rw [List.mem_erase_of_ne dropped, state.covers v]
        constructor
        · rintro ⟨x, found⟩
          exact ⟨x, by simp [mergeLabels,found,dropped]⟩
        · rintro ⟨x, grows⟩
          unfold mergeLabels at grows
          split at grows
          · exact ⟨a,grows⟩
          · exact ⟨x,grows⟩
  }

private theorem ComponentLabels.merge_label {V : Type} [DecidableEq V] (state : ComponentLabels V)
    (a b x : V) : (state.merge a b).label x = mergeLabels state.label a b x := by
  unfold ComponentLabels.merge
  split
  · rename_i equal
    by_cases atB : state.label x = state.label b
    · simp [mergeLabels,atB,equal]
    · simp [mergeLabels,atB]
  · rfl

private theorem ComponentLabels.merge_count {V : Type} [DecidableEq V] (state : ComponentLabels V)
    (a b : V) :
    (state.merge a b).representatives.length =
      state.representatives.length - (if state.label a = state.label b then 0 else 1) := by
  unfold ComponentLabels.merge
  split
  · simp
  · rename_i different
    have member := (state.covers (state.label b)).mpr ⟨b,rfl⟩
    simpa [different] using List.length_erase_of_mem member

private def ComponentLabels.initial {V : Type} (vertices : List V)
    (nodup : vertices.Nodup) (all : ∀ v, v ∈ vertices) : ComponentLabels V where
  label := id
  representatives := vertices
  nodup := nodup
  covers v := ⟨fun _ => ⟨v,rfl⟩,fun _ => all v⟩

/-- Undirected adjacency induced by a list of edge pairs. -/
def IncludesArc {V : Type} (arcs : List (V × V)) (a b : V) : Prop :=
  (a,b) ∈ arcs ∨ (b,a) ∈ arcs

private theorem Walk.append {V : Type} {edge : V → V → Prop} {a b c : V} {m n : Nat}
    (first : Walk edge a m b) (last : Walk edge b n c) : Walk edge a (m+n) c := by
  induction last with
  | nil => simpa only [Nat.add_zero] using first
  | snoc _ link previous =>
    rw [← Nat.add_assoc]
    exact .snoc previous link

private theorem Walk.extendArcs {V : Type} {arcs : List (V × V)} {newArc : V × V}
    {a b : V} {n : Nat} (path : Walk (IncludesArc arcs) a n b) :
    Walk (IncludesArc (newArc :: arcs)) a n b := by
  induction path with
  | nil => exact .nil
  | snoc _ link previous =>
    apply Walk.snoc previous
    rcases link with left | right
    · exact Or.inl (List.mem_cons.mpr (Or.inr left))
    · exact Or.inr (List.mem_cons.mpr (Or.inr right))

private theorem ComponentLabels.merge_correct {V : Type} [DecidableEq V] (state : ComponentLabels V)
    (arcs : List (V × V)) (a b : V)
    (valid : ∀ x y, state.label x = state.label y ↔ ∃ n, Walk (IncludesArc arcs) x n y)
    (x y : V) :
    (state.merge a b).label x = (state.merge a b).label y ↔
      ∃ n, Walk (IncludesArc ((a,b) :: arcs)) x n y := by
  constructor
  · rw [ComponentLabels.merge_label, ComponentLabels.merge_label, mergeLabels_eq]
    rintro (existing | ⟨toA,fromB⟩ | ⟨toB,fromA⟩)
    · obtain ⟨n, trail⟩ := (valid x y).1 existing
      exact ⟨n, trail.extendArcs⟩
    · obtain ⟨m, first⟩ := (valid x a).1 toA
      obtain ⟨n, last⟩ := (valid b y).1 fromB.symm
      have prefixPath : Walk (IncludesArc ((a,b)::arcs)) x (m+1) b :=
        .snoc first.extendArcs (Or.inl (List.mem_cons.mpr (Or.inl rfl)))
      exact ⟨m+1+n, prefixPath.append last.extendArcs⟩
    · obtain ⟨m, first⟩ := (valid x b).1 toB
      obtain ⟨n, last⟩ := (valid a y).1 fromA.symm
      have prefixPath : Walk (IncludesArc ((a,b)::arcs)) x (m+1) a :=
        .snoc first.extendArcs (Or.inr (List.mem_cons.mpr (Or.inl rfl)))
      exact ⟨m+1+n, prefixPath.append last.extendArcs⟩
  · rintro ⟨n, trail⟩
    induction trail with
    | nil => rfl
    | @snoc n u v _ link prior =>
      apply prior.trans
      rw [ComponentLabels.merge_label, ComponentLabels.merge_label, mergeLabels_eq]
      rcases link with edge | edge
      · rcases List.mem_cons.mp edge with newEdge | oldEdge
        · cases newEdge
          exact Or.inr (Or.inl ⟨rfl,rfl⟩)
        · exact Or.inl ((valid u v).2 ⟨1,.snoc .nil (Or.inl oldEdge)⟩)
      · rcases List.mem_cons.mp edge with newEdge | oldEdge
        · cases newEdge
          exact Or.inr (Or.inr ⟨rfl,rfl⟩)
        · exact Or.inl ((valid u v).2 ⟨1,.snoc .nil (Or.inr oldEdge)⟩)

private def componentsFor {V : Type} [DecidableEq V] (initial : ComponentLabels V) :
    List (V × V) → ComponentLabels V
  | [] => initial
  | (a,b) :: tail => (componentsFor initial tail).merge a b

private theorem componentsFor_correct {V : Type} [DecidableEq V] (initial : ComponentLabels V)
    (distinctAtStart : ∀ x y, initial.label x = initial.label y ↔ x = y)
    (arcs : List (V × V)) (x y : V) :
    (componentsFor initial arcs).label x = (componentsFor initial arcs).label y ↔
      ∃ n, Walk (IncludesArc arcs) x n y := by
  induction arcs generalizing x y with
  | nil =>
    rw [componentsFor, distinctAtStart]
    constructor
    · intro equality
      subst y
      exact ⟨0,.nil⟩
    · rintro ⟨n, path⟩
      cases path with
      | nil => rfl
      | snoc _ edge => simp [IncludesArc] at edge
  | cons arc tail prior =>
    obtain ⟨a,b⟩ := arc
    exact (componentsFor initial tail).merge_correct tail a b prior x y

private theorem componentsFor_lower_count {V : Type} [DecidableEq V] (initial : ComponentLabels V)
    (arcs : List (V × V)) :
    initial.representatives.length ≤ (componentsFor initial arcs).representatives.length + arcs.length := by
  induction arcs with
  | nil => simp [componentsFor]
  | cons arc tail prior =>
    obtain ⟨a,b⟩ := arc
    rw [componentsFor, ComponentLabels.merge_count]
    simp only [List.length_cons]
    split <;> omega

/-- Every edge connects distinct components of the remaining edges. -/
def FormsForest {V : Type} : List (V × V) → Prop
  | [] => True
  | (a,b) :: tail => (¬ ∃ n, Walk (IncludesArc tail) a n b) ∧ FormsForest tail

private theorem forest_of_component_count {V : Type} [DecidableEq V] (initial : ComponentLabels V)
    (distinctAtStart : ∀ x y, initial.label x = initial.label y ↔ x = y)
    (arcs : List (V × V))
    (tight : (componentsFor initial arcs).representatives.length + arcs.length =
      initial.representatives.length) : FormsForest arcs := by
  induction arcs with
  | nil => trivial
  | cons arc tail prior =>
    obtain ⟨a,b⟩ := arc
    let state := componentsFor initial tail
    have bound := componentsFor_lower_count initial tail
    have exactCount := state.merge_count a b
    have remaining : (state.merge a b).representatives.length + (tail.length+1) =
        initial.representatives.length := tight
    rw [exactCount] at remaining
    have unequal : state.label a ≠ state.label b := by
      intro same
      rw [ite_eq_left same, Nat.sub_zero] at remaining
      change initial.representatives.length ≤ state.representatives.length + tail.length at bound
      omega
    have rootMem : state.label b ∈ state.representatives := (state.covers _).2 ⟨b,rfl⟩
    have positive : 0 < state.representatives.length := List.length_pos_of_mem rootMem
    rw [ite_eq_right unequal] at remaining
    refine ⟨fun path => unequal ((componentsFor_correct initial distinctAtStart tail a b).2 path), prior ?_⟩
    change state.representatives.length + tail.length = initial.representatives.length
    omega

private theorem distinctFinRange (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => simp
  | succ n prior =>
    rw [List.finRange_succ, List.nodup_cons]
    constructor
    · intro present
      obtain ⟨i, _, equals⟩ := List.mem_map.mp present
      have values := congrArg Fin.val equals
      simp at values
    · exact List.Pairwise.map Fin.succ (fun _ _ ne eq => ne (Fin.succ_inj.mp eq)) prior

private def observationVertices (p q : Nat) : List (Phase p q) :=
  (List.finRange p).map Sum.inl ++ (List.finRange q).map Sum.inr

private theorem observationVertices_nodup (p q : Nat) : (observationVertices p q).Nodup := by
  rw [observationVertices, List.nodup_append]
  refine ⟨List.Pairwise.map Sum.inl (fun _ _ h eq => h (Sum.inl.inj eq)) (distinctFinRange p),
    List.Pairwise.map Sum.inr (fun _ _ h eq => h (Sum.inr.inj eq)) (distinctFinRange q), ?_⟩
  intro a left b right
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp left
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp right
  intro equality
  cases equality

private theorem observationVertices_cover (p q : Nat) (v : Phase p q) :
    v ∈ observationVertices p q := by
  cases v with
  | inl i => exact List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)
  | inr j => exact List.mem_append_right _ (List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩)

/-- One edge for every tick in the complete observation window. -/
def observationArcs (p q : Nat) (hp : 0 < p) (hq : 0 < q) : List (Phase p q × Phase p q) :=
  (List.range (p+q-Nat.gcd p q)).map fun k => (leftAt p q hp k, rightAt p q hq k)

private theorem observationArcs_matches (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (a b : Phase p q) : IncludesArc (observationArcs p q hp hq) a b ↔ ObservedEdge p q hp hq a b := by
  constructor
  · rintro (left | right)
    · obtain ⟨k, within, equals⟩ := List.mem_map.mp left
      exact ⟨k,List.mem_range.mp within,Or.inl
        ⟨(congrArg Prod.fst equals).symm,(congrArg Prod.snd equals).symm⟩⟩
    · obtain ⟨k, within, equals⟩ := List.mem_map.mp right
      exact ⟨k,List.mem_range.mp within,Or.inr
        ⟨(congrArg Prod.fst equals).symm,(congrArg Prod.snd equals).symm⟩⟩
  · rintro ⟨k, within, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact Or.inl (List.mem_map.mpr ⟨k,List.mem_range.mpr within,rfl⟩)
    · exact Or.inr (List.mem_map.mpr ⟨k,List.mem_range.mpr within,rfl⟩)

private theorem Walk.replaceEdges {V : Type} {edge other : V → V → Prop}
    {a b : V} {n : Nat} (path : Walk edge a n b) (changeEdge : ∀ x y, edge x y → other x y) :
    Walk other a n b := by
  induction path with
  | nil => exact .nil
  | snoc _ link prior => exact .snoc prior (changeEdge _ _ link)

/-- The complete observation graph has no cycle. There are exactly as
many observed edges as the number of phases minus the number of components. -/
theorem complete_observation_forest (p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    FormsForest (observationArcs p q hp hq) := by
  let initial := ComponentLabels.initial (observationVertices p q) (observationVertices_nodup p q)
    (observationVertices_cover p q)
  let arcs := observationArcs p q hp hq
  let state := componentsFor initial arcs
  let d := Nat.gcd p q
  have dPositive : 0 < d := Nat.gcd_pos_of_pos_left q hp
  have dLe : d ≤ p := Nat.gcd_le_left q hp
  have correct (a b : Phase p q) :
      state.label a = state.label b ↔ phaseResidue d a = phaseResidue d b := by
    have same := componentsFor_correct initial (fun _ _ => Iff.rfl) arcs a b
    rw [same, ← observation_components_iff p q hp hq a b]
    constructor
    · rintro ⟨n, route⟩
      exact ⟨n, route.replaceEdges (fun x y edge => (observationArcs_matches p q hp hq x y).1 edge)⟩
    · rintro ⟨n, route⟩
      exact ⟨n, route.replaceEdges (fun x y edge => (observationArcs_matches p q hp hq x y).2 edge)⟩
  let canonical (r : Fin d) := leftAt p q hp r.val
  have residue (r : Fin d) : phaseResidue d (canonical r) = r.val := by
    change (r.val%p)%d = r.val
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le r.isLt dLe), Nat.mod_eq_of_lt r.isLt]
  let expected := (List.finRange d).map (fun r => state.label (canonical r))
  have expectedDistinct : expected.Nodup := by
    apply List.Pairwise.map _ _ (distinctFinRange d)
    intro a b ne equal
    have same := (correct _ _).1 equal
    rw [residue, residue] at same
    exact ne (Fin.eq_of_val_eq same)
  have equalMembers (label : Phase p q) : label ∈ expected ↔ label ∈ state.representatives := by
    rw [state.covers label]
    constructor
    · intro member
      obtain ⟨r, _, equal⟩ := List.mem_map.mp member
      exact ⟨canonical r,equal⟩
    · rintro ⟨v,rfl⟩
      have small : phaseResidue d v < d := by
        cases v with
        | inl i => exact Nat.mod_lt _ dPositive
        | inr j => exact Nat.mod_lt _ dPositive
      let r : Fin d := ⟨phaseResidue d v,small⟩
      refine List.mem_map.mpr ⟨r,List.mem_finRange r,(correct _ _).2 ?_⟩
      exact residue r
  have count : state.representatives.length = d := by
    have forward := state.nodup.length_le_of_subset (fun _ h => (equalMembers _).2 h)
    have backward := expectedDistinct.length_le_of_subset (fun _ h => (equalMembers _).1 h)
    have expectedLength : expected.length = d := by simp [expected]
    omega
  apply forest_of_component_count initial (fun _ _ => Iff.rfl)
  change state.representatives.length + arcs.length = (observationVertices p q).length
  have arcCount : arcs.length = p+q-d := by simp [arcs, observationArcs, d]
  have vertexCount : (observationVertices p q).length = p+q := by simp [observationVertices]
  rw [count, arcCount, vertexCount]
  omega

end Omega.Computability.ArchiveTables.ArchivePhaseGraph
