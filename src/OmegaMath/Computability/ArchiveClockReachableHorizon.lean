/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import OmegaMath.Computability.ArchiveClockIndexedLassoCompleteness
import all OmegaMath.Computability.ArchiveClockIndexedLassoCompleteness
import all OmegaMath.Computability.ArchiveClockShortestReplay
import all OmegaMath.Computability.ArchiveClockLabels
import all OmegaMath.Computability.ArchiveClockIndexedRadius
import all OmegaMath.Computability.ArchiveClockIndexedTables
import all OmegaMath.Computability.ArchiveClockSignedTables

import Init.Omega

/-! Omega original.

Check archive stability using only reachable off-diagonal pairs to set the horizon.
-/

public section
namespace Omega.Computability.ArchiveTables

universe u v w
variable {S : Type u} {A : Type v} {R : Type w}

/-- Growth beyond the number of reachable off-diagonal rows witnesses a nonzero
closed return reachable from the given starting pair. -/
theorem growingUpper_has_reachable_nonzero_return
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (located : ∀ p, vertices[index p]? = some p)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (actions : List A)
    (reflects : ∀ a b, sameReading a b = true ↔ a = b)
    (complete : ∀ a, ∃ i, archiveStartAt actions i = some a)
    (origin : PProd S S) (k : Nat) :
    let graph := archiveIndexedGraph vertices index step cost sameReading actions
    (reachableOffDiagonalRows vertices index graph origin).length ≤ k →
    0 < indexedUpperGrowth graph k (index origin) →
    ∃ atLoop, ArchiveReaches step cost origin atLoop ∧
      ∃ cycle charge, archiveWeightedWalk step cost cycle atLoop atLoop charge ∧
        indexedUpperGrowth graph k (index origin) ≤ charge := by
  let graph := archiveIndexedGraph vertices index step cost sameReading actions
  let pool := reachableOffDiagonalRows vertices index graph origin
  let weight := upperAt graph (k + 1) (index origin)
  dsimp only

  intro small positive
  have grew : upperAt graph k (index origin) < weight := by
    change 0 < weight - upperAt graph k (index origin) at positive
    omega
  obtain ⟨slots, _, within, paid, _⟩ := backtrackUpper_attains graph (k + 1) (index origin)
  obtain ⟨path, traced⟩ := traceRows_exists_of_weight graph (index origin) slots weight paid
  have length : slots.length = k + 1 := by
    have exceeded : k < slots.length := Nat.lt_of_not_ge (fun shorter =>
      (Int.not_le.mpr grew) (indexedChoiceWeight_le graph slots (index origin) k shorter weight paid))
    omega
  have covered : path.take (k + 1) ⊆ pool := by
    intro row fromTrace
    obtain ⟨n, h⟩ := List.mem_iff_getElem?.mp fromTrace
    have before : n < k + 1 :=
      Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp h).1 (List.length_take_le _ _)
    rw [List.getElem?_take_of_lt before] at h
    obtain ⟨p, hp, different⟩ := growingTrace_offDiagonal vertices index located step cost
      sameReading reflects actions origin slots path weight k paid traced grew n
      (Nat.le_of_lt_succ before) row h
    have following := ((traceRows_spec graph slots (index origin) path traced).2 n (by omega)).trans h
    have reached := followRows_archive_reaches vertices index located step cost sameReading
      reflects actions origin p (slots.take n) (hp.symm ▸ following)
    exact (reachableOffDiagonalRows_iff vertices index located step cost sameReading
      reflects actions complete origin row).mpr ⟨p, hp, different, reached⟩
  obtain ⟨i,j, firstRepeat, _, _⟩ :=
    firstReturn_before_exiting_pool graph (index origin) k slots path pool traced length small covered
  have firstReturn : firstRowsReturn graph (index origin) slots = some (i,j) := by
    simp only [firstRowsReturn, traced, Option.bind_some, firstRepeat]
  obtain ⟨row, charge, reached, closed, paidAt, paysGrowth⟩ :=
    firstRowsReturn_charge_ge_growth graph (index origin) slots i j firstReturn k within weight paid
  obtain ⟨prefixReplay, _, endpoint, reachedArchive⟩ :=
    labelled_end_of_indexed_follow vertices index located step cost sameReading reflects
      actions origin (slots.take i) row reached
  let cycleSlots := (slots.drop i).take (j - i)
  obtain ⟨cycleReplay, replayed, returns, closedArchive⟩ :=
    labelled_end_of_indexed_follow vertices index located step cost sameReading reflects
      actions prefixReplay.finalPair cycleSlots row (endpoint.symm ▸ closed)
  have samePair : cycleReplay.finalPair = prefixReplay.finalPair := Option.some.inj (by
    rw [← located cycleReplay.finalPair, returns, ← endpoint, located prefixReplay.finalPair])
  have sameCharge := replayRowChoices_indexed
    (archiveLabelledRows vertices step cost sameReading actions)
    index prefixReplay.finalPair cycleSlots
  rw [archiveLabelledRows_erase, endpoint, replayed, Option.map_some, paidAt] at sameCharge
  exact ⟨prefixReplay.finalPair, ⟨prefixReplay.archive, prefixReplay.gap, reachedArchive⟩,
    cycleReplay.archive, cycleReplay.gap, samePair ▸ closedArchive,
    (Option.some.inj sameCharge).symm ▸ paysGrowth⟩


private theorem archiveReachability_trans
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    {root mid target : PProd S S}
    (pre : ArchiveReaches step cost root mid) (post : ArchiveReaches step cost mid target) :
    ArchiveReaches step cost root target := by
  obtain ⟨record, gap, walk⟩ := post
  exact archiveReaches_follow step cost pre walk

theorem reachableOffDiagonalRows_length_le_of_reaches
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (located : ∀ p, vertices[index p]? = some p)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (actions : List A)
    (reflects : ∀ a b, sameReading a b = true ↔ a = b)
    (complete : ∀ a, ∃ i, archiveStartAt actions i = some a)
    (root origin : PProd S S) (reached : ArchiveReaches step cost root origin) :
    let graph := archiveIndexedGraph vertices index step cost sameReading actions
    (reachableOffDiagonalRows vertices index graph origin).length ≤
      (reachableOffDiagonalRows vertices index graph root).length := by
  let graph := archiveIndexedGraph vertices index step cost sameReading actions
  apply (reachableOffDiagonalRows_nodup vertices index graph origin).length_le_of_subset
  intro row included
  obtain ⟨p, address, unequal, onward⟩ :=
    (reachableOffDiagonalRows_iff vertices index located step cost sameReading
      reflects actions complete origin row).mp included
  exact (reachableOffDiagonalRows_iff vertices index located step cost sameReading
    reflects actions complete root row).mpr
    ⟨p, address, unequal, archiveReachability_trans step cost reached onward⟩

/-- A common horizon bounding the off-diagonal reachability count from every
allowed start pair is enough for the exact stability test. -/
theorem indexedStableOn_iff_of_reachable_horizon
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (located : ∀ p, vertices[index p]? = some p)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (actions : List A)
    (reflects : ∀ a b, sameReading a b = true ↔ a = b)
    (complete : ∀ a, ∃ i, archiveStartAt actions i = some a)
    (starts : List S) (k : Nat) :
    let graph := archiveIndexedGraph vertices index step cost sameReading actions
    let roots : List (PProd S S) := starts.flatMap fun x => starts.map fun y => ⟨x,y⟩
    (∀ root ∈ roots, (reachableOffDiagonalRows vertices index graph root).length ≤ k) →
    (indexedStableOn graph k (reachableIndices graph (roots.map index)) = true ↔
      ∀ root ∈ roots, ∀ p, ArchiveReaches step cost root p → ∀ segment gap,
        archiveWeightedWalk step cost segment p p gap → gap = 0) := by
  let graph := archiveIndexedGraph vertices index step cost sameReading actions
  let roots := orderedStarts starts
  dsimp only
  intro small
  change archiveIndexedStableForStarts vertices index step cost sameReading actions k starts = true ↔ _
  have visits := archiveReachableIndices_iff vertices index located step cost sameReading actions
    reflects complete roots
  constructor
  · intro stable root allowed p reached segment gap closed
    have whole := (indexedStableOn_iff graph k (reachableIndices graph (roots.map index))).mp stable
    let edges := archiveSynchronizedRow step cost sameReading actions
    have fixed q (arrived : ArchiveReaches step cost root q) :
        bounds edges k.succ q = bounds edges k q := by
      have present := (visits (index q)).mpr ⟨root, allowed, q, arrived, rfl⟩
      have equality := whole (index q) present
      dsimp only [graph] at equality
      rw [archiveIndexedBounds_eq vertices index located, archiveIndexedBounds_eq vertices index located] at equality
      exact equality
    obtain ⟨initial, offset, approach⟩ := reached
    let interval := bounds edges k root
    apply bounded_replays_force_closed_archive_zero step cost sameReading reflects approach closed
      (max interval.snd (-interval.fst))
    intro record a b ha hb
    obtain ⟨endPair, walk⟩ := matching_replays_form_weighted_walk step cost sameReading
      reflects record root.fst root.snd a b ha hb
    have lim := archive_reachable_fixed_bounds step cost sameReading actions reflects complete
      root k fixed (finish := endPair) walk
    change interval.fst ≤ a - b ∧ a - b ≤ interval.snd at lim
    have l : interval.snd ≤ max interval.snd (-interval.fst) := Int.le_max_left _ _
    have r : -interval.fst ≤ max interval.snd (-interval.fst) := Int.le_max_right _ _
    have low := lim.1
    have reversed : b - a ≤ -interval.fst := by omega
    exact ⟨Int.le_trans lim.2 l, Int.le_trans reversed r⟩
  · intro allZero
    cases test : archiveIndexedStableForStarts vertices index step cost sameReading actions k starts with
    | true => rfl
    | false =>
      obtain ⟨row, reachable, grew⟩ := unstable_starts_have_reachable_upper_growth vertices index located
        step cost sameReading actions reflects complete k starts test
      obtain ⟨root, allowed, p, approach, address⟩ := (visits row).mp reachable
      have count : (reachableOffDiagonalRows vertices index graph p).length ≤ k :=
        Nat.le_trans (reachableOffDiagonalRows_length_le_of_reaches vertices index located step cost
          sameReading actions reflects complete root p approach) (small root allowed)
      have growth : 0 < indexedUpperGrowth graph k (index p) := by
        change 0 < upperAt graph (k + 1) (index p) - upperAt graph k (index p)
        rw [address]
        exact Int.sub_pos_of_lt grew
      obtain ⟨entry, downstream, word, charge, closed, pays⟩ := growingUpper_has_reachable_nonzero_return
        vertices index located step cost sameReading actions reflects complete p k count growth
      have fromRoot := archiveReachability_trans step cost approach downstream
      have zero := allZero root allowed entry fromRoot word charge closed
      exact (Int.ne_of_gt (Int.lt_of_lt_of_le growth pays) zero).elim


/-- Compare consecutive signed bounds at the number of distinct reachable off-diagonal rows. -/
def indexedArchiveStableAtReachableHorizon
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (actions : List A) (starts : List S) : Bool :=
  let graph := archiveIndexedGraph vertices index step cost sameReading actions
  let rows := reachableIndices graph ((orderedStarts starts).map index)
  indexedStableOn graph (rows.filter (offDiagonalRow vertices index)).length rows

/-- The reachable-row cutoff detects every reachable closed walk of nonzero signed cost. -/
theorem indexedArchiveStableAtReachableHorizon_iff
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (located : ∀ p, vertices[index p]? = some p)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (actions : List A)
    (reflects : ∀ a b, sameReading a b = true ↔ a = b)
    (complete : ∀ a, ∃ i, archiveStartAt actions i = some a) (starts : List S) :
    indexedArchiveStableAtReachableHorizon vertices index step cost sameReading actions starts = true ↔
      ForArchiveStartPairs starts (fun x y =>
        ∀ p, ArchiveReaches step cost ⟨x,y⟩ p → ∀ segment gap,
          archiveWeightedWalk step cost segment p p gap → gap = 0) := by
  let graph := archiveIndexedGraph vertices index step cost sameReading actions
  let roots := orderedStarts starts
  let rows := reachableIndices graph (roots.map index)
  let k := (rows.filter (offDiagonalRow vertices index)).length
  have fits (root : PProd S S) (allowed : root ∈ roots) :
      (reachableOffDiagonalRows vertices index graph root).length ≤ k := by
    apply (reachableOffDiagonalRows_nodup vertices index graph root).length_le_of_subset
    intro row appears
    obtain ⟨inRoot, predicate⟩ := List.mem_filter.mp appears
    have inRows : row ∈ rows := by
      obtain ⟨root', rootMem, target, atTarget, indexed⟩ :=
        (archiveReachableIndices_iff vertices index located step cost sameReading actions
          reflects complete [root] row).mp inRoot
      have equality := List.mem_singleton.mp rootMem
      exact (archiveReachableIndices_iff vertices index located step cost sameReading actions
        reflects complete roots row).mpr ⟨root, allowed, target, equality ▸ atTarget, indexed⟩
    exact List.mem_filter.mpr ⟨inRows, predicate⟩
  change indexedStableOn graph k rows = true ↔ _
  refine (indexedStableOn_iff_of_reachable_horizon vertices index located step cost sameReading
    actions reflects complete starts k fits).trans ?_
  constructor
  · intro holds i j x y first second
    rw [archiveStartAt_get] at first second
    exact holds ⟨x,y⟩ ((mem_orderedStarts starts ⟨x,y⟩).mpr
      ⟨List.mem_of_getElem? first, List.mem_of_getElem? second⟩)
  · intro holds root allowed
    obtain ⟨left, right⟩ := (mem_orderedStarts starts root).mp allowed
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp left
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp right
    rw [← archiveStartAt_get] at hi hj
    exact holds i j root.fst root.snd hi hj


/-- The reachable horizon decides whether any finite uniform clock radius exists. -/
theorem indexedArchiveStableAtReachableHorizon_iff_has_decoder
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (located : ∀ p, vertices[index p]? = some p)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (actions : List A)
    (reflects : ∀ a b, sameReading a b = true ↔ a = b)
    (complete : ∀ a, ∃ i, archiveStartAt actions i = some a) (starts : List S) :
    indexedArchiveStableAtReachableHorizon vertices index step cost sameReading actions starts = true ↔
      ∃ r, HasUniformArchiveDecoder step cost sameReading starts r := by
  let states := vertices.toList.map PProd.fst
  have listed (x : S) : ∃ i, archiveStartAt states i = some x := by
    have observed := located ⟨x,x⟩
    refine ⟨index ⟨x,x⟩, ?_⟩
    rw [archiveStartAt_get]
    simp only [states, List.getElem?_map, Array.getElem?_toList, observed, Option.map_some]
  have compare (a b : S) : a = b ∨ a ≠ b := by
    by_cases address : index ⟨a,a⟩ = index ⟨b,b⟩
    · have same : (⟨a,a⟩ : PProd S S) = ⟨b,b⟩ := Option.some.inj (by
        rw [← located ⟨a,a⟩, address, located ⟨b,b⟩])
      exact Or.inl (congrArg PProd.fst same)
    · exact Or.inr (fun equal => address (by cases equal; rfl))
  rw [indexedArchiveStableAtReachableHorizon_iff vertices index located step cost sameReading
    actions reflects complete starts]
  constructor
  · intro noReturns
    cases starts with
    | nil =>
      refine ⟨0, ⟨fun _ => 0, ?_⟩⟩
      intro record value h
      obtain ⟨i, x, found, _⟩ := h
      rw [archiveStartAt_get] at found
      simp at found
    | cons head tail =>
      let k := states.length.mul states.length.pred
      obtain ⟨result, _, first, second, short, walked, largest⟩ :=
        recoverStartPairReplay_correct vertices index located step cost sameReading reflects
          actions complete k head tail
      obtain ⟨_, _, _, _, _, least⟩ := onStableStarts_leastRadius step cost sameReading
        reflects states listed compare (head :: tail) noReturns result first second short walked largest
      exact ⟨_, (least _).mpr (Nat.le_refl _)⟩
  · intro ⟨r, decoder⟩ i j x y hi hj atPair reaches cycle gap walked
    have bound := (archive_uniform_radius_iff step cost sameReading starts states r
      reflects compare listed).mp decoder
    obtain ⟨initial, offset, reached⟩ := reaches
    exact (bound i j x y hi hj).1 reached walked

end Omega.Computability.ArchiveTables
