/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OmegaMath.Computability.ArchiveClockSignedTables
import all OmegaMath.Computability.ArchiveClockSignedTables
import all OmegaMath.Computability.ArchiveClockApproximation
import all OmegaMath.Computability.ArchiveClockLasso
import Init.Data.Array.Lemmas
import OmegaBuild.Commands

compile_only_with_mathlib

/-! Omega original.

Array evaluation of the exact signed discrepancy recurrence.
-/

public section

namespace Omega.Computability.ArchiveTables

/-- Rows hold target indices and signed edge costs. An index beyond the
    supplied rows denotes a terminal vertex with no outgoing edges. -/
abbrev IndexedGraph := Array (List (PProd Nat Int))

private def zeroBounds : Bounds := ⟨0, 0⟩

private def nativeMerge (a b : Bounds) : Bounds :=
  ⟨min a.fst b.fst, max a.snd b.snd⟩

private theorem nativeMerge_eq (a b : Bounds) : nativeMerge a b = merge a b := by
  apply Eq.map₂ PProd.mk
  · have low := addCostLower a.fst b
    apply Int.le_antisymm
    · rcases low.right.right with h | h
      · simpa only [h] using Int.min_le_left a.fst b.fst
      · simpa only [h] using Int.min_le_right a.fst b.fst
    · exact Int.le_min.mpr ⟨low.left, low.right.left⟩
  · have high := addCostUpper a.snd b
    apply Int.le_antisymm
    · exact Int.max_le.mpr ⟨high.left, high.right.left⟩
    · rcases high.right.right with h | h
      · simpa only [h] using Int.le_max_left a.snd b.snd
      · simpa only [h] using Int.le_max_right a.snd b.snd

private def nativeRow (previous : Nat → Bounds) (edges : List (PProd Nat Int)) : Bounds :=
  edges.foldr (fun edge tail =>
    let next := previous edge.fst
    nativeMerge ⟨edge.snd + next.fst, edge.snd + next.snd⟩ tail) zeroBounds

private theorem nativeRow_eq {previous expected : Nat → Bounds}
    (same : ∀ v, previous v = expected v) (edges : List (PProd Nat Int)) :
    nativeRow previous edges = update expected edges := by
  induction edges with
  | nil => rfl
  | cons edge rest ih =>
    change nativeMerge _ (nativeRow previous rest) =
      merge (move edge.snd (expected edge.fst)) (update expected rest)
    rw [same, ih, nativeMerge_eq]
    rfl

private theorem getD_map (f : A → B) (xs : Array A) (i : Nat) (empty : A) :
    (xs.map f).getD i (f empty) = f (xs.getD i empty) := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases xs[i]? <;> rfl

private def advance (graph : IndexedGraph) (previous : Array Bounds) : Array Bounds :=
  graph.map (nativeRow fun v => previous.getD v zeroBounds)

private def iterate (f : A → A) : Nat → A → A
  | 0, x => x
  | k + 1, x => iterate f k (f x)

private theorem iterate_succ (f : A → A) (k : Nat) (x : A) :
    iterate f k.succ x = f (iterate f k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simpa only [iterate] using ih (f x)

/-- Compute all extrema through a length bound using successive array layers. -/
def indexedBounds (graph : IndexedGraph) (k : Nat) : Array Bounds :=
  iterate (advance graph) k (graph.map fun _ => zeroBounds)

private theorem indexedBounds_succ (graph : IndexedGraph) (k : Nat) :
    indexedBounds graph k.succ = advance graph (indexedBounds graph k) :=
  iterate_succ (advance graph) k _

/-- Every array cell agrees with the exact recurrence, including the terminal
    convention for indices beyond the supplied rows. -/
theorem indexedBoundsAt_eq (graph : IndexedGraph) (k v : Nat) :
    (indexedBounds graph k).getD v ⟨0, 0⟩ = bounds (fun i => graph.getD i []) k v := by
  induction k generalizing v with
  | zero => exact getD_map (fun _ => zeroBounds) graph v []
  | succ k ih =>
    unfold indexedBounds
    rw [iterate_succ]
    change (graph.map (nativeRow fun i => (indexedBounds graph k).getD i zeroBounds)).getD v
      (nativeRow (fun i => (indexedBounds graph k).getD i zeroBounds) []) =
        update (bounds (fun i => graph.getD i []) k) (graph.getD v [])
    rw [getD_map]
    exact nativeRow_eq ih _

private def equalBounds (a b : Bounds) : Bool :=
  (a.fst == b.fst) && (a.snd == b.snd)

private theorem equalBounds_eq_true (a b : Bounds) : equalBounds a b = true ↔ a = b := by
  simp only [equalBounds, Bool.and_eq_true, beq_iff_eq]
  exact ⟨fun h => PProd.ext h.1 h.2, fun h => ⟨congrArg PProd.fst h, congrArg PProd.snd h⟩⟩

/-- Compare two successive layers by advancing only the supplied vertices. -/
def indexedStableOn (graph : IndexedGraph) (k : Nat) (reachable : List Nat) : Bool :=
  let previous := indexedBounds graph k
  let atVertex := fun v => previous.getD v zeroBounds
  reachable.all fun v => equalBounds (nativeRow atVertex (graph.getD v [])) (atVertex v)

private theorem indexedStableOn_iff (graph : IndexedGraph) (k : Nat) (reachable : List Nat) :
    indexedStableOn graph k reachable = true ↔
      ∀ v ∈ reachable, (indexedBounds graph k.succ).getD v ⟨0, 0⟩ =
        (indexedBounds graph k).getD v ⟨0, 0⟩ := by
  have advanceAt (v : Nat) : (advance graph (indexedBounds graph k)).getD v zeroBounds =
      nativeRow (fun i => (indexedBounds graph k).getD i zeroBounds) (graph.getD v []) :=
    getD_map _ graph v []
  change indexedStableOn graph k reachable = true ↔
    ∀ v ∈ reachable, (indexedBounds graph k.succ).getD v zeroBounds =
      (indexedBounds graph k).getD v zeroBounds
  simp only [indexedStableOn, List.all_eq_true, equalBounds_eq_true, indexedBounds_succ, advanceAt]

/-- Materialize the adjacency lists in the supplied vertex order. -/
def encodeRows (vertices : Array V) (index : V → Nat)
    (edges : V → List (PProd V Int)) : IndexedGraph :=
  vertices.map fun v => (edges v).map fun edge => ⟨index edge.fst, edge.snd⟩

private theorem encodeRows_at (vertices : Array V) (index : V → Nat)
    (edges : V → List (PProd V Int)) (v : V) (located : vertices[index v]? = some v) :
    (encodeRows vertices index edges).getD (index v) [] =
      (edges v).map fun edge => ⟨index edge.fst, edge.snd⟩ := by
  simp [encodeRows, Array.getD_eq_getD_getElem?, Array.getElem?_map, located]

private theorem update_encoded (index : V → Nat) (previous : Nat → Bounds)
    (expected : V → Bounds) (same : ∀ v, previous (index v) = expected v)
    (edges : List (PProd V Int)) :
    update previous (edges.map fun edge => ⟨index edge.fst, edge.snd⟩) = update expected edges := by
  induction edges with
  | nil => rfl
  | cons edge rest ih =>
    change merge (move edge.snd (previous (index edge.fst)))
      (update previous (rest.map fun e => ⟨index e.fst, e.snd⟩)) =
      merge (move edge.snd (expected edge.fst)) (update expected rest)
    rw [same, ih]

/-- A vertex lookup that recovers the original vertex suffices to transfer the
    exact recurrence to the materialized graph. -/
theorem indexedBoundsAt_eq_encoded (vertices : Array V) (index : V → Nat)
    (edges : V → List (PProd V Int)) (located : ∀ v, vertices[index v]? = some v)
    (k : Nat) (v : V) :
    (indexedBounds (encodeRows vertices index edges) k).getD (index v) ⟨0, 0⟩ = bounds edges k v := by
  rw [indexedBoundsAt_eq]
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    change update (bounds (fun i => (encodeRows vertices index edges).getD i []) k)
      ((encodeRows vertices index edges).getD (index v) []) = update (bounds edges k) (edges v)
    rw [encodeRows_at vertices index edges v (located v)]
    exact update_encoded index _ _ ih (edges v)

universe u v w
variable {S : Type u} {A : Type v} {R : Type w}

private def nativeEdge (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (origin : PProd S S) (action : A) :
    Option (WeightedRowEntry S) :=
  match step origin.fst action with
  | none => none
  | some left =>
    match step origin.snd action with
    | none => none
    | some right =>
      if sameReading left.snd right.snd then
        some ⟨⟨left.fst, right.fst⟩, (cost origin.fst action).sub (cost origin.snd action)⟩
      else
        none

private theorem nativeEdge_eq (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (origin : PProd S S) (action : A) :
    nativeEdge step cost sameReading origin action = archiveSynchronizedEdge step cost sameReading origin action := by
  cases hleft : step origin.fst action with
  | none => simp [nativeEdge, archiveSynchronizedEdge, onArrival, hleft]
  | some left =>
    cases hright : step origin.snd action with
    | none => simp [nativeEdge, archiveSynchronizedEdge, onArrival, hleft, hright]
    | some right =>
      cases hread : sameReading left.snd right.snd <;>
        simp [nativeEdge, archiveSynchronizedEdge, onArrival, readingEdge, hleft, hright, hread]

private def nativeEdges (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (actions : List A) (origin : PProd S S) : List (WeightedRowEntry S) :=
  actions.filterMap (nativeEdge step cost sameReading origin)

private theorem nativeEdges_eq (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (actions : List A) (origin : PProd S S) :
    nativeEdges step cost sameReading actions origin = archiveSynchronizedRow step cost sameReading actions origin := by
  induction actions with
  | nil => rfl
  | cons action rest ih =>
    unfold nativeEdges
    rw [List.filterMap_cons, nativeEdge_eq]
    change _ = Option.casesOn (motive := fun _ => List (WeightedRowEntry S))
      (archiveSynchronizedEdge step cost sameReading origin action)
      (archiveSynchronizedRow step cost sameReading rest origin)
      (fun next => next :: archiveSynchronizedRow step cost sameReading rest origin)
    rw [← ih]
    cases archiveSynchronizedEdge step cost sameReading origin action <;> rfl

/-- Try each action once per ordered pair. Emit an edge only when both
    transitions succeed and the readings agree. -/
def archiveIndexedGraph (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (actions : List A) : IndexedGraph :=
  encodeRows vertices index (nativeEdges step cost sameReading actions)

private theorem archiveIndexedBounds_eq (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (located : ∀ p, vertices[index p]? = some p)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (actions : List A) (k : Nat) (origin : PProd S S) :
    (indexedBounds (archiveIndexedGraph vertices index step cost sameReading actions) k).getD
        (index origin) ⟨0, 0⟩ = bounds (archiveSynchronizedRow step cost sameReading actions) k origin := by
  unfold archiveIndexedGraph
  rw [indexedBoundsAt_eq_encoded vertices index _ located]
  rw [show nativeEdges step cost sameReading actions = archiveSynchronizedRow step cost sameReading actions
    from funext (nativeEdges_eq step cost sameReading actions)]

/-- The executable array attains both extrema by legal common replays with
    length at most the supplied bound. -/
theorem archiveIndexedBounds_tight (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (located : ∀ p, vertices[index p]? = some p)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (actions : List A)
    (reflected : ∀ a b, sameReading a b = true ↔ a = b)
    (complete : ∀ a, ∃ i, archiveStartAt actions i = some a)
    (k : Nat) (origin : PProd S S) :
    Tight (ShortGap step cost k origin)
      ((indexedBounds (archiveIndexedGraph vertices index step cost sameReading actions) k).getD
        (index origin) ⟨0, 0⟩) := by
  rw [archiveIndexedBounds_eq vertices index located]
  exact archive_table_tight step cost sameReading actions reflected complete k origin

/-- A complete list of reachable pair indices turns the layer comparison into
    an exact test for vanishing signed costs on reachable closed walks. -/
theorem archiveIndexedStable_iff (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (located : ∀ p, vertices[index p]? = some p)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (actions : List A)
    (reflected : ∀ a b, sameReading a b = true ↔ a = b)
    (complete : ∀ a, ∃ i, archiveStartAt actions i = some a)
    (states : List S) (listsStates : ∀ a, ∃ i, archiveStartAt states i = some a)
    (compare : ∀ a b : S, a = b ∨ a ≠ b)
    (root : PProd S S) (reachable : List Nat)
    (reaches_iff : ∀ i, i ∈ reachable ↔ ∃ p, ArchiveReaches step cost root p ∧ index p = i) :
    indexedStableOn (archiveIndexedGraph vertices index step cost sameReading actions)
      (states.length.mul states.length.pred) reachable = true ↔
      ∀ p, ArchiveReaches step cost root p → ∀ segment gap,
        archiveWeightedWalk step cost segment p p gap → gap = 0 := by
  rw [indexedStableOn_iff]
  refine Iff.trans ?_ (archive_table_stable_iff_reachable_closed_zero
    step cost sameReading actions reflected complete root compare states listsStates)
  constructor
  · intro stable p reached
    have same := stable (index p) ((reaches_iff (index p)).mpr ⟨p, reached, rfl⟩)
    simpa only [archiveIndexedBounds_eq vertices index located] using same
  · intro stable i listed
    obtain ⟨p, reached, rfl⟩ := (reaches_iff i).mp listed
    simpa only [archiveIndexedBounds_eq vertices index located] using stable p reached

end Omega.Computability.ArchiveTables
