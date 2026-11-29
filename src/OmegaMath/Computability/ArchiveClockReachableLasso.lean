/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OmegaMath.Computability.ArchiveClockReachableHorizon
import all OmegaMath.Computability.ArchiveClockReachableHorizon

import all OmegaMath.Computability.ArchiveClockIndexedLasso
import all OmegaMath.Computability.ArchiveClockIndexedLassoCompleteness
import all OmegaMath.Computability.ArchiveClockIndexedRadius
import all OmegaMath.Computability.ArchiveClockIndexedTables
import all OmegaMath.Computability.ArchiveClockReachability
import all OmegaMath.Computability.ArchiveClockRankedPotential

/-! Omega original.

Recover a labelled nonzero closed return using the reachable search horizon.
-/

public section
namespace Omega.Computability.ArchiveTables

universe u v w
variable {S : Type u} {A : Type v} {R : Type w}

private theorem discovery_reachableIndices_iff (graph : IndexedGraph)
    (index : PProd S S → Nat) (starts : List S) (row : Nat) (within : row < graph.size) :
    row ∈ reachableIndices graph ((orderedStarts starts).map index) ↔
      row ∈ (discoverRows graph index starts).toList.map RowDiscovery.vertex := by
  let queue := discoverRows graph index starts
  let listed := queue.toList.map RowDiscovery.vertex
  let seeds := (orderedStarts starts).map index
  let next := fun i => (graph.getD i []).map PProd.fst
  -- The list worklist can retain an out-of-bounds seed or target. It has no
  -- outgoing edges, and cannot contribute to the off-diagonal row count.
  let P := fun i => i ∈ listed ∨ graph.size ≤ i ∧
    (i ∈ seeds ∨ ∃ j ∈ listed, i ∈ next j)
  obtain ⟨_, bounded, seeded, closed⟩ := discoverRows_bounded graph index starts
  have noEdges (i : Nat) (outside : graph.size ≤ i) : next i = [] := by
    simp only [next, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none_iff.mpr outside,
      Option.getD_none, List.map_nil]
  have exactP := grow_exact next P
    (by
      intro i known j edge
      rcases known with listedI | ⟨outside, _⟩
      · by_cases fits : j < graph.size
        · obtain ⟨p, queued, rfl⟩ := List.mem_map.mp listedI
          obtain ⟨e, present, rfl⟩ := List.mem_map.mp edge
          exact Or.inl (closed p (by simpa using queued) e present fits)
        · exact Or.inr ⟨Nat.le_of_not_gt fits, Or.inr ⟨i, listedI, edge⟩⟩
      · exact (List.not_mem_nil (noEdges i outside ▸ edge)).elim)
    (List.range graph.size) seeds
    (by
      intro i seed
      by_cases fits : i < graph.size
      · obtain ⟨pair, allowed, rfl⟩ := List.mem_map.mp seed
        obtain ⟨hx, hy⟩ := (mem_orderedStarts starts pair).mp allowed
        exact Or.inl (seeded pair.fst hx pair.snd hy fits)
      · exact Or.inr ⟨Nat.le_of_not_gt fits, Or.inl seed⟩)
    (by
      intro i known
      rcases known with listedI | ⟨outside, _⟩
      · exact Or.inl (List.mem_range.mpr (bounded i listedI))
      · exact Or.inr fun j hj => (List.not_mem_nil (noEdges i outside ▸ hj)).elim)
    (by
      intro T fromSeed closedT
      have fromQueue (i : Nat) (listedI : i ∈ listed) : T i := by
        obtain ⟨q, queued, rfl⟩ := List.mem_map.mp listedI
        obtain ⟨x, y, first, second, follows⟩ :=
          discoverRows_valid graph index starts q (by simpa using queued)
        have allowed : (⟨x,y⟩ : PProd S S) ∈ orderedStarts starts :=
          (mem_orderedStarts starts _).mpr
            ⟨List.mem_of_getElem? first, List.mem_of_getElem? second⟩
        exact followRows_in_closed_set graph T
          (fun v here e member => closedT v here e.fst (List.mem_map.mpr ⟨e, member, rfl⟩))
          q.reversedSlots.reverse _ _ (fromSeed _ (List.mem_map.mpr ⟨⟨x,y⟩, allowed, rfl⟩)) follows
      rintro i (listedI | ⟨_, seed | ⟨j, listedJ, edge⟩⟩)
      · exact fromQueue i listedI
      · exact fromSeed i seed
      · exact closedT j (fromQueue j listedJ) i edge)
    row
  rw [reachableIndices_eq_grow]
  exact exactP.trans ⟨fun h => h.elim id (fun outside => (Nat.not_le_of_lt within outside.1).elim),
    Or.inl⟩

private theorem discovery_reachable_count (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (actions : List A) (starts : List S) :
    let graph := archiveIndexedGraph vertices index step cost sameReading actions
    let queue := discoverRows graph index starts
    queue.countP (fun p => offDiagonalRow vertices index p.vertex) =
      ((reachableIndices graph ((orderedStarts starts).map index)).filter
        (offDiagonalRow vertices index)).length := by
  dsimp only
  let graph := archiveIndexedGraph vertices index step cost sameReading actions
  let queue := discoverRows graph index starts
  let listed := queue.toList.map RowDiscovery.vertex
  let reachable := reachableIndices graph ((orderedStarts starts).map index)
  let predicate := offDiagonalRow vertices index
  change queue.countP (fun p => predicate p.vertex) = (reachable.filter predicate).length
  rw [← Array.countP_toList, List.countP_eq_length_filter]
  have counts : (listed.filter predicate).length =
      (queue.toList.filter (fun p => predicate p.vertex)).length := by
    simp only [listed, List.filter_map, List.length_map, Function.comp_def]
  rw [← counts]
  have uniqueQueue : listed.Nodup := (discoverRows_bounded graph index starts).1
  have uniqueReachable : reachable.Nodup := reachableIndices_nodup graph ((orderedStarts starts).map index)
  have same (row : Nat) : row ∈ reachable.filter predicate ↔ row ∈ listed.filter predicate := by
    rw [List.mem_filter, List.mem_filter]
    have within (yes : predicate row = true) : row < graph.size := by
      have size : graph.size = vertices.size := by simp [graph, archiveIndexedGraph, encodeRows]
      rw [size]
      cases picked : vertices[row]? with
      | none => simp [predicate, offDiagonalRow, picked] at yes
      | some pair => exact (Array.getElem?_eq_some_iff.mp picked).1
    exact ⟨fun ⟨member, yes⟩ => ⟨(discovery_reachableIndices_iff graph index starts row
      (within yes)).mp member, yes⟩, fun ⟨member, yes⟩ =>
      ⟨(discovery_reachableIndices_iff graph index starts row (within yes)).mpr member, yes⟩⟩
  exact Nat.le_antisymm
    (List.filter_sublist.nodup uniqueQueue |>.length_le_of_subset (fun row h => (same row).mpr h))
    (List.filter_sublist.nodup uniqueReachable |>.length_le_of_subset (fun row h => (same row).mp h))

/-- Extract a labelled lasso at the number of distinct off-diagonal reachable rows. -/
def extractIndexedArchiveLassoAtReachableHorizon
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (actions : List A) (starts : List S) :
    Option (IndexedArchiveLasso S A R) :=
  let graph := archiveIndexedGraph vertices index step cost sameReading actions
  let queue := discoverRows graph index starts
  let cutoff := queue.countP (fun p => offDiagonalRow vertices index p.vertex)
  extractIndexedArchiveLassoFrom graph (fun _ => queue)
    vertices index step cost sameReading actions cutoff starts

private theorem extractIndexedArchiveLassoAtReachableHorizon_eq
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (actions : List A) (starts : List S) :
    let graph := archiveIndexedGraph vertices index step cost sameReading actions
    let reachable := reachableIndices graph ((orderedStarts starts).map index)
    let cutoff := (reachable.filter (offDiagonalRow vertices index)).length
    extractIndexedArchiveLassoAtReachableHorizon vertices index step cost sameReading actions starts =
      extractIndexedArchiveLassoAt vertices index step cost sameReading actions cutoff starts := by
  dsimp only [extractIndexedArchiveLassoAtReachableHorizon, extractIndexedArchiveLassoAt]
  rw [discovery_reachable_count vertices index step cost sameReading actions starts]

theorem extractIndexedArchiveLassoAtReachableHorizon_sound
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (located : ∀ p, vertices[index p]? = some p)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (reflects : ∀ a b, sameReading a b = true ↔ a = b)
    (actions : List A) (starts : List S) (w : IndexedArchiveLasso S A R)
    (found : extractIndexedArchiveLassoAtReachableHorizon vertices index step cost
      sameReading actions starts = some w) :
    let graph := archiveIndexedGraph vertices index step cost sameReading actions
    let roots : List (PProd S S) := starts.flatMap fun x => starts.map fun y => ⟨x,y⟩
    let reachable := reachableIndices graph (roots.map index)
    let cutoff := (reachable.filter (fun row =>
      match vertices[row]? with
      | none => false
      | some p => index ⟨p.fst,p.fst⟩ != row)).length
    w.initial.archive.length + w.cycle.archive.length ≤ cutoff ∧
      ∃ x y, archiveStartAt starts w.leftStart = some x ∧
        archiveStartAt starts w.rightStart = some y ∧
        archiveWeightedWalk step cost w.initial.archive ⟨x,y⟩ w.initial.finalPair w.initial.gap ∧
        archiveWeightedWalk step cost w.cycle.archive w.initial.finalPair w.initial.finalPair w.cycle.gap ∧
        w.cycle.gap ≠ 0 ∧ ∀ r, ¬ HasUniformArchiveDecoder step cost sameReading starts r := by
  rw [extractIndexedArchiveLassoAtReachableHorizon_eq vertices index step cost sameReading actions starts]
    at found
  exact extractIndexedArchiveLassoAt_sound vertices index located step cost sameReading reflects actions
    _ starts w found

private theorem extractIndexedArchiveLassoAt_iff_no_uniform_decoder_of_seed_bound
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (located : ∀ p, vertices[index p]? = some p)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (actions : List A)
    (reflects : ∀ a b, sameReading a b = true ↔ a = b)
    (complete : ∀ a, ∃ i, archiveStartAt actions i = some a)
    (starts : List S) (k : Nat)
    (small : ∀ root ∈ orderedStarts starts,
      (reachableOffDiagonalRows vertices index
        (archiveIndexedGraph vertices index step cost sameReading actions) root).length ≤ k) :
    (∃ w, extractIndexedArchiveLassoAt vertices index step cost sameReading actions k starts = some w) ↔
      ∀ r, ¬ HasUniformArchiveDecoder step cost sameReading starts r := by
  constructor
  · intro ⟨w, found⟩ r decoder
    obtain ⟨_, _, _, _, _, _, _, _, unbounded⟩ := extractIndexedArchiveLassoAt_sound
      vertices index located step cost sameReading reflects actions k starts w found
    exact unbounded r decoder
  · intro unbounded
    let graph := archiveIndexedGraph vertices index step cost sameReading actions
    let reachable := reachableIndices graph ((orderedStarts starts).map index)
    let cutoff := (reachable.filter (offDiagonalRow vertices index)).length
    let stable := archiveIndexedStableForStarts vertices index step cost sameReading actions k starts
    have pooled := offDiagonalSeed_count_le_pool vertices index located step cost sameReading
      actions reflects complete starts
    have stableAtK := indexedStableOn_iff_of_reachable_horizon vertices index located step cost
      sameReading actions reflects complete starts k small
    have stableAtCutoff := indexedStableOn_iff_of_reachable_horizon vertices index located step cost
      sameReading actions reflects complete starts cutoff pooled
    have pooledDecision :
        indexedStableOn graph cutoff reachable = true ↔
          ∃ r, HasUniformArchiveDecoder step cost sameReading starts r := by
      simpa only [indexedArchiveStableAtReachableHorizon, indexedStableWithPotentials_eq] using
        (indexedArchiveStableAtReachableHorizon_iff_has_decoder vertices index located step cost
          sameReading actions reflects complete starts)
    have correct : stable = true ↔ ∃ r, HasUniformArchiveDecoder step cost sameReading starts r :=
      stableAtK.trans (stableAtCutoff.symm.trans pooledDecision)
    have unstable : stable = false := by
      cases test : stable with
      | false => rfl
      | true =>
        obtain ⟨r, decoder⟩ := correct.mp test
        exact (unbounded r decoder).elim
    obtain ⟨w, found, _, _⟩ := extractIndexedArchiveLassoAt_complete_of_unstable vertices index
      located step cost sameReading actions reflects complete starts k small unstable
    exact ⟨w, found⟩

/-- With complete actions and pair indices, the reachable search returns a certificate
exactly when no finite uniform decoder exists. -/
theorem extractIndexedArchiveLassoAtReachableHorizon_iff_no_uniform_decoder
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (located : ∀ p, vertices[index p]? = some p)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (actions : List A)
    (reflects : ∀ a b, sameReading a b = true ↔ a = b)
    (complete : ∀ a, ∃ i, archiveStartAt actions i = some a) (starts : List S) :
    (∃ w, extractIndexedArchiveLassoAtReachableHorizon vertices index step cost
      sameReading actions starts = some w) ↔ ∀ r, ¬ HasUniformArchiveDecoder step cost sameReading starts r := by
  simp only [extractIndexedArchiveLassoAtReachableHorizon_eq vertices index step cost sameReading actions starts]
  exact extractIndexedArchiveLassoAt_iff_no_uniform_decoder_of_seed_bound vertices index located step cost
    sameReading actions reflects complete starts _
    (offDiagonalSeed_count_le_pool vertices index located step cost sameReading actions reflects complete starts)

end Omega.Computability.ArchiveTables
