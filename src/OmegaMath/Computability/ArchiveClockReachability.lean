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
import Std.Data.HashSet.Lemmas
import Std.Data.TreeSet.Lemmas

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

private def eraseDupsWith (seen : Std.HashSet Nat) (earlier : List Nat) : List Nat → List Nat
  | [] => earlier.reverse
  | u :: tail =>
    if seen.contains u then eraseDupsWith seen earlier tail
    else eraseDupsWith (seen.insert u) (u :: earlier) tail

private theorem eraseDupsWith_eq (seen : Std.HashSet Nat) (earlier tail : List Nat)
    (contents : ∀ u, u ∈ seen ↔ u ∈ earlier) :
    eraseDupsWith seen earlier tail = List.eraseDupsBy.loop (· == ·) tail earlier := by
  induction tail generalizing seen earlier with
  | nil => rfl
  | cons u tail ih =>
    have same : seen.contains u = earlier.any (fun v => u == v) := by
      apply Bool.eq_iff_iff.mpr
      rw [Std.HashSet.contains_iff_mem, contents]
      constructor
      · intro present
        exact List.any_eq_true.mpr ⟨u, present, beq_self_eq_true u⟩
      · intro found
        obtain ⟨v, present, sameValue⟩ := List.any_eq_true.mp found
        exact (beq_iff_eq.mp sameValue) ▸ present
    cases chosen : earlier.any (fun v => u == v) with
    | true => simpa only [eraseDupsWith, List.eraseDupsBy.loop, same, chosen, ite_true]
        using ih seen earlier contents
    | false =>
      simp only [eraseDupsWith, List.eraseDupsBy.loop, same, chosen, Bool.false_eq_true, ite_false]
      apply ih
      intro v
      rw [Std.HashSet.mem_insert, List.mem_cons, contents]
      simp only [beq_iff_eq]
      exact or_congr ⟨Eq.symm, Eq.symm⟩ Iff.rfl

private def extendFrontier (size : Nat) (expanded : Std.HashSet Nat)
    (frontier : Std.TreeSet Nat) (discovered : List Nat) : Std.TreeSet Nat :=
  discovered.foldl (fun work u =>
    if u < size && !expanded.contains u then work.insert u else work) frontier

private theorem mem_extendFrontier (size : Nat) (expanded : Std.HashSet Nat)
    (frontier : Std.TreeSet Nat) (discovered : List Nat) (u : Nat) :
    u ∈ extendFrontier size expanded frontier discovered ↔
      u ∈ frontier ∨ u < size ∧ u ∉ expanded ∧ u ∈ discovered := by
  induction discovered generalizing frontier with
  | nil => simp [extendFrontier]
  | cons v rest ih =>
    simp only [extendFrontier, List.foldl_cons] at ih ⊢
    rw [ih]
    by_cases valid : v < size ∧ v ∉ expanded
    · have take : (decide (v < size) && !expanded.contains v) = true := by
        simpa only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
          Std.HashSet.contains_eq_false_iff_not_mem] using valid
      rw [ite_eq_left take, Std.TreeSet.mem_insert, List.mem_cons]
      simp only [Nat.compare_eq_eq]
      constructor
      · rintro ((same | present) | ⟨within, fresh, found⟩)
        · subst v
          exact Or.inr ⟨valid.1, valid.2, Or.inl rfl⟩
        · exact Or.inl present
        · exact Or.inr ⟨within, fresh, Or.inr found⟩
      · rintro (present | ⟨within, fresh, same | found⟩)
        · exact Or.inl (Or.inr present)
        · exact Or.inl (Or.inl same.symm)
        · exact Or.inr ⟨within, fresh, found⟩
    · have skip : ¬ (decide (v < size) && !expanded.contains v) = true := by
        simpa only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
          Std.HashSet.contains_eq_false_iff_not_mem] using valid
      rw [ite_eq_right skip, List.mem_cons]
      constructor
      · rintro (present | ⟨within, fresh, found⟩)
        · exact Or.inl present
        · exact Or.inr ⟨within, fresh, Or.inr found⟩
      · rintro (present | ⟨within, fresh, same | found⟩)
        · exact Or.inl present
        · subst v; exact (valid ⟨within, fresh⟩).elim
        · exact Or.inr ⟨within, fresh, found⟩

private def growFrontier (next : Nat → List Nat) (size : Nat) :
    Nat → List Nat → Std.TreeSet Nat → Std.HashSet Nat → List Nat
  | 0, pending, _, _ => eraseDupsWith {} [] pending
  | fuel+1, pending, frontier, expanded =>
    match frontier.min? with
    | none => eraseDupsWith {} [] pending
    | some u =>
      let expanded := expanded.insert u
      let discovered := next u
      growFrontier next size fuel (discovered ++ pending)
        (extendFrontier size expanded (frontier.erase u) discovered) expanded

private def fastReachableIndices (graph : IndexedGraph) (seeds : List Nat) : List Nat :=
  growFrontier (fun u => (graph.getD u []).map PProd.fst) graph.size graph.size seeds
    (extendFrontier graph.size {} {} seeds) {}

private theorem frontier_min_eq_find (frontier : Std.TreeSet Nat) (pool pending : List Nat)
    (sorted : pool.Pairwise (· < ·))
    (exactFrontier : ∀ u, u ∈ frontier ↔ u ∈ pool ∧ u ∈ pending) :
    frontier.min? = pool.find? pending.contains := by
  cases found : pool.find? pending.contains with
  | none =>
    cases best : frontier.min? with
    | none => rfl
    | some u =>
      obtain ⟨remaining, discovered⟩ := (exactFrontier u).mp
        (Std.TreeSet.min?_eq_some_iff_mem_and_forall.mp best).1
      exact (List.find?_eq_none.mp found u remaining (List.contains_iff_mem.mpr discovered)).elim
  | some u =>
    apply Std.TreeSet.min?_eq_some_iff_mem_and_forall.mpr
    refine ⟨(exactFrontier u).mpr
      ⟨List.mem_of_find?_eq_some found, List.contains_iff_mem.mp (List.find?_some found)⟩, ?_⟩
    obtain ⟨earlier, later, shape, skipped⟩ := List.find?_eq_some_iff_append.mp found |>.2
    intro v inFrontier
    obtain ⟨remaining, discovered⟩ := (exactFrontier v).mp inFrontier
    rw [shape, List.mem_append, List.mem_cons] at remaining
    rcases remaining with before | rfl | after
    · have rejected := skipped v before
      simp only [List.contains_iff_mem.mpr discovered, Bool.not_true, Bool.false_eq_true] at rejected
    · simp
    · rw [shape, List.pairwise_append] at sorted
      have lower := (List.pairwise_cons.mp sorted.2.1).1 v after
      exact Std.isLE_compare.mpr (Nat.le_of_lt lower)

private theorem eraseDupsWith_empty (pending : List Nat) : eraseDupsWith {} [] pending = pending.eraseDups := by
  exact eraseDupsWith_eq {} [] pending (by intro u; simp)

private theorem growFrontier_eq_grow (next : Nat → List Nat) (size fuel : Nat)
    (pool pending : List Nat) (frontier : Std.TreeSet Nat) (expanded : Std.HashSet Nat)
    (fuelCount : pool.length = fuel) (sorted : pool.Pairwise (· < ·))
    (inPool : ∀ u, u ∈ pool ↔ u < size ∧ u ∉ expanded)
    (inFrontier : ∀ u, u ∈ frontier ↔ u ∈ pool ∧ u ∈ pending) :
    growFrontier next size fuel pending frontier expanded = grow next pool pending := by
  induction fuel generalizing pool pending frontier expanded with
  | zero =>
    have empty := List.length_eq_zero_iff.mp fuelCount
    subst pool
    rw [growFrontier, grow.eq_def, List.find?_nil]
    exact eraseDupsWith_empty pending
  | succ fuel ih =>
    have choose := frontier_min_eq_find frontier pool pending sorted inFrontier
    rw [growFrontier, choose, grow.eq_def]
    cases picked : pool.find? pending.contains with
    | none => exact eraseDupsWith_empty pending
    | some u =>
      have present := List.mem_of_find?_eq_some picked
      have still : (pool.erase u).length = fuel := by
        rw [List.length_erase_of_mem present, fuelCount]
        rfl
      have ordered : (pool.erase u).Pairwise (· < ·) := sorted.erase u
      have unique : pool.Nodup := sorted.imp (fun h => Nat.ne_of_lt h)
      have remaining (v : Nat) :
          v ∈ pool.erase u ↔ v < size ∧ v ∉ expanded.insert u := by
        rw [unique.mem_erase_iff, inPool, Std.HashSet.mem_insert, beq_iff_eq]
        constructor
        · rintro ⟨different, within, fresh⟩
          exact ⟨within, fun seen => seen.elim (fun same => different same.symm) fresh⟩
        · rintro ⟨within, fresh⟩
          exact ⟨fun same => fresh (Or.inl same.symm), within, fun seen => fresh (Or.inr seen)⟩
      apply ih _ _ _ _ still ordered remaining
      intro v
      simp only [mem_extendFrontier, Std.TreeSet.mem_erase, inFrontier,
        List.mem_append]
      constructor
      · rintro (⟨different, inOriginal, known⟩ | ⟨within, fresh, new⟩)
        · exact ⟨unique.mem_erase_iff.mpr
            ⟨fun same => different (Nat.compare_eq_eq.mpr same.symm), inOriginal⟩, Or.inr known⟩
        · exact ⟨(remaining v).mpr ⟨within, fresh⟩, Or.inl new⟩
      · rintro ⟨stays, new | known⟩
        · exact Or.inr ⟨((remaining v).mp stays).1, ((remaining v).mp stays).2, new⟩
        · obtain ⟨diff, original⟩ := unique.mem_erase_iff.mp stays
          exact Or.inl ⟨fun same => diff (Nat.compare_eq_eq.mp same).symm, original, known⟩

private theorem fastReachableIndices_eq (graph : IndexedGraph) (seeds : List Nat) :
    fastReachableIndices graph seeds =
      grow (fun u => (graph.getD u []).map PProd.fst) (List.range graph.size) seeds := by
  unfold fastReachableIndices
  apply growFrontier_eq_grow
  · exact List.length_range
  · exact List.pairwise_lt_range
  · intro u; simp
  · intro u; simp [mem_extendFrontier]

-- A lone seed high in the index can entail many scans of unrelated rows.
private def useOrderedFrontier (size : Nat) : List Nat → Bool
  | [seed] => decide (128 ≤ size ∧ size / 2 ≤ seed)
  | _ => false

/-- Expand each discovered row once. Merge duplicate seeds and endpoints. -/
def reachableIndices (graph : IndexedGraph) (seeds : List Nat) : List Nat :=
  if useOrderedFrontier graph.size seeds then
    fastReachableIndices graph seeds
  else
    grow (fun i => (graph.getD i []).map PProd.fst) (List.range graph.size) seeds

private theorem reachableIndices_eq_grow (graph : IndexedGraph) (seeds : List Nat) :
    reachableIndices graph seeds =
      grow (fun u => (graph.getD u []).map PProd.fst) (List.range graph.size) seeds := by
  unfold reachableIndices
  split
  · exact fastReachableIndices_eq graph seeds
  · rfl

private theorem reachableIndices_keeps_seeds (graph : IndexedGraph) (seeds : List Nat) :
    seeds ⊆ reachableIndices graph seeds := by
  rw [reachableIndices_eq_grow]
  exact grow_keeps_pending _ _ seeds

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
  simp only [reachableIndices_eq_grow]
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
