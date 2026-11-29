/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OmegaMath.Computability.ArchiveClockIndexedTables
import all OmegaMath.Computability.ArchiveClockIndexedTables
import all OmegaMath.Computability.ArchiveClockLassoEnumeration
import all OmegaMath.Computability.ArchiveClockFiniteWalk
import Init.Data.Array.Lemmas

/-! Omega original.

A finite worklist identifies the rows relevant to an archive-clock comparison.
-/

public section

namespace Omega.Computability.ArchiveTables
private def grow (next : Nat → List Nat) (pool pending : List Nat) : List Nat :=
  match _h : pool.find? pending.contains with
  | none => pending.eraseDups
  | some v => grow next (pool.erase v) (next v ++ pending)
termination_by pool.length
decreasing_by
  have hm := List.mem_of_find?_eq_some _h
  simpa [List.length_erase_of_mem hm] using Nat.sub_lt (List.length_pos_of_mem hm) (Nat.zero_lt_succ 0)

private theorem grow_keeps_pending (next : Nat → List Nat) (pool pending : List Nat) :
    pending ⊆ grow next pool pending := by
  fun_induction grow next pool pending with
  | case1 pool pending h =>
    intro u hu
    exact List.mem_eraseDups.mpr hu
  | case2 pool pending v h ih =>
    intro u hu
    exact ih (List.mem_append_right _ hu)

private theorem grow_exact (next : Nat → List Nat) (P : Nat → Prop)
    (stepP : ∀ x, P x → ∀ y ∈ next x, P y) (pool pending : List Nat)
    (sound : ∀ x ∈ pending, P x)
    (cover : ∀ x, P x → x ∈ pool ∨ ∀ y ∈ next x, y ∈ pending)
    (least : ∀ T : Nat → Prop, (∀ x ∈ pending, T x) →
      (∀ x, T x → ∀ y ∈ next x, T y) → ∀ x, P x → T x) :
    ∀ x, x ∈ grow next pool pending ↔ P x := by
  fun_induction grow next pool pending with
  | case1 pool pending h =>
    intro x
    rw [List.mem_eraseDups]
    refine ⟨sound x, least (· ∈ pending) (fun _ h => h) ?_ x⟩
    intro a ha
    exact (cover a (sound a ha)).resolve_left fun hp =>
      List.find?_eq_none.mp h a hp (List.contains_iff_mem.mpr ha)
  | case2 pool pending v h ih =>
    have hv := List.contains_iff_mem.mp (List.find?_some h)
    apply ih
    · exact fun x hx => (List.mem_append.mp hx).elim (stepP v (sound v hv) x) (sound x)
    · intro x hx
      by_cases eq : x = v
      · subst x; exact .inr fun y hy => List.mem_append_left _ hy
      · exact (cover x hx).elim (fun hp => .inl ((List.mem_erase_of_ne eq).mpr hp))
          (fun done => .inr fun y hy => List.mem_append_right _ (done y hy))
    · exact fun T seeds => least T (fun x hx => seeds x (List.mem_append_right _ hx))

/-- Expand each discovered row once. Merge duplicate seeds and endpoints. -/
def reachableIndices (graph : IndexedGraph) (seeds : List Nat) : List Nat :=
  grow (fun i => (graph.getD i []).map PProd.fst) (List.range graph.size) seeds

private theorem reachableIndices_keeps_seeds (graph : IndexedGraph) (seeds : List Nat) :
    seeds ⊆ reachableIndices graph seeds :=
  grow_keeps_pending _ _ seeds

private theorem listed_iff_mem (xs : List V) (value : V) :
    Listed value xs ↔ value ∈ xs := by
  induction xs with
  | nil => exact ⟨False.elim, fun missing => (List.not_mem_nil missing).elim⟩
  | cons head tail ih =>
    change (value = head ∨ Listed value tail) ↔ _
    simp only [List.mem_cons, ih]

universe u v w
variable {S : Type u} {A : Type v} {R : Type w}

/-- Starting start the supplied ordered pairs, the worklist enumerates
    exactly the endpoints of legal synchronized replays. -/
theorem archiveReachableIndices_iff
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (located : ∀ p, vertices[index p]? = some p)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (actions : List A)
    (reflects : ∀ a b, sameReading a b = true ↔ a = b)
    (complete : ∀ a, ∃ i, archiveStartAt actions i = some a) (roots : List (PProd S S)) :
    ∀ i, i ∈ reachableIndices (archiveIndexedGraph vertices index step cost sameReading actions)
      (roots.map index) ↔ ∃ root ∈ roots, ∃ reached, ArchiveReaches step cost root reached ∧ index reached = i := by
  let graph := archiveIndexedGraph vertices index step cost sameReading actions
  have rows (p : PProd S S) : (graph.getD (index p) []).map PProd.fst =
      (archiveSynchronizedRow step cost sameReading actions p).map (fun e => index e.fst) := by
    unfold graph archiveIndexedGraph
    rw [encodeRows_at vertices index _ p (located p), nativeEdges_eq, List.map_map]
    rfl
  change ∀ i, i ∈ reachableIndices graph (roots.map index) ↔ _
  unfold reachableIndices
  rw [show graph.size = vertices.size by simp [graph, archiveIndexedGraph, encodeRows]]
  apply grow_exact
  · rintro _ ⟨root, allowed, p, reached, rfl⟩ j hj
    rw [rows] at hj
    obtain ⟨edge, member, rfl⟩ := List.mem_map.mp hj
    have concrete := (archiveSynchronizedRow_correct_iff step cost sameReading reflects actions p
      edge.fst edge.snd).mp ((listed_iff_index _ _).mp ((listed_iff_mem _ _).mpr member))
    obtain ⟨action, _, reading, replay⟩ := concrete
    obtain ⟨initial, discrepancy, run⟩ := reached
    exact ⟨root, allowed, edge.fst, ⟨initial.append [⟨action, reading⟩], discrepancy.add edge.snd,
      append_weighted_archive_walk step cost run replay⟩, rfl⟩
  · intro i hi
    obtain ⟨root, allowed, rfl⟩ := List.mem_map.mp hi
    exact ⟨root, allowed, root, ⟨[], Int.zero, empty_weighted step cost root⟩, rfl⟩
  · rintro _ ⟨_, _, p, _, rfl⟩
    exact Or.inl (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp (located p)).choose)
  · rintro T seeds closed _ ⟨root, allowed, p, reached, rfl⟩
    obtain ⟨word, discrepancy, run⟩ := reached
    suffices visit : ∀ (entries : List (PProd A R)) start charge,
        archiveWeightedWalk step cost entries start p charge → T (index start) → T (index p) from
      visit word root discrepancy run (seeds _ (List.mem_map.mpr ⟨root, allowed, rfl⟩))
    intro entries start charge replay known
    induction entries generalizing start charge with
    | nil =>
      cases (empty_endpoints step cost replay).left
      exact known
    | cons entry tail ih =>
      obtain ⟨next, edgeCharge, remainder, first, rest, _⟩ :=
        split_weighted_archive_walk step cost (front := [entry]) (back := tail) replay
      have hit := (archiveSynchronizedRow_correct_iff step cost sameReading reflects actions start
        next edgeCharge).mpr ⟨entry.fst, complete entry.fst, entry.snd, first⟩
      apply ih next remainder rest (closed _ known _ ?_)
      rw [rows]
      exact List.mem_map.mpr ⟨⟨next, edgeCharge⟩, (listed_iff_mem _ _).mp
        ((listed_iff_index _ _).mpr hit), rfl⟩

/-- Check all genuinely reachable pairs at two consecutive horizons. -/
def archiveIndexedStableFrom
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (actions : List A) (horizon : Nat) (root : PProd S S) : Bool :=
  let graph := archiveIndexedGraph vertices index step cost sameReading actions
  indexedStableOn graph horizon (reachableIndices graph [index root])

/-- Starting with one pair, the executable test detects precisely whether
    a reachable synchronized return can accumulate a nonzero charge. -/
theorem archiveIndexedStableFrom_iff
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (located : ∀ p, vertices[index p]? = some p)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (actions : List A)
    (reflects : ∀ a b, sameReading a b = true ↔ a = b)
    (complete : ∀ a, ∃ i, archiveStartAt actions i = some a)
    (states : List S) (listsStates : ∀ a, ∃ i, archiveStartAt states i = some a)
    (compare : ∀ a b : S, a = b ∨ a ≠ b) (root : PProd S S) :
    archiveIndexedStableFrom vertices index step cost sameReading actions
      (states.length.mul states.length.pred) root = true ↔
      ∀ p, ArchiveReaches step cost root p → ∀ segment gap,
        archiveWeightedWalk step cost segment p p gap → gap = 0 := by
  unfold archiveIndexedStableFrom
  apply archiveIndexedStable_iff vertices index located step cost sameReading actions
    reflects complete states listsStates compare root
  intro i
  simpa using
    archiveReachableIndices_iff vertices index located step cost sameReading actions reflects complete [root] i

end Omega.Computability.ArchiveTables
