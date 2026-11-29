/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import OmegaMath.Computability.ArchiveClockReachableHorizon
import all OmegaMath.Computability.ArchiveClockReachableHorizon
import all OmegaMath.Computability.ArchiveClockRankedPotential
import all OmegaMath.Computability.ArchiveClockIndexedLassoCompleteness

import all OmegaMath.Computability.ArchiveClockIndexedRadius
import all OmegaMath.Computability.ArchiveClockIndexedTables
import all OmegaMath.Computability.ArchiveClockSignedTables
import all OmegaMath.Computability.ArchiveClockUniformRadius
import Init.Omega

/-! Omega original.

Compute the exact uniform radius at the reachable signed-table horizon.
-/

public section
namespace Omega.Computability.ArchiveTables

universe u v w
variable {S : Type u} {A : Type v} {R : Type w}

private theorem stableUpper_caps_all_replays
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (located : ∀ p, vertices[index p]? = some p)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (actions : List A)
    (reflects : ∀ a b, sameReading a b = true ↔ a = b)
    (complete : ∀ a, ∃ i, archiveStartAt actions i = some a)
    (starts : List S) (horizon : Nat)
    (stable : archiveIndexedStableForStarts vertices index step cost sameReading actions horizon starts = true)
    (result : StartPairReplay S A R)
    (largest : ForArchiveStartPairs starts (fun x y =>
      ∀ gap, ShortGap step cost horizon ⟨x,y⟩ gap → gap ≤ result.replay.gap)) :
    ForArchiveStartPairs starts (fun x y => ∀ record a b,
      replayArchiveClock step cost sameReading record x = some a →
      replayArchiveClock step cost sameReading record y = some b →
      a - b ≤ result.replay.gap) := by
  let graph := archiveIndexedGraph vertices index step cost sameReading actions
  let roots := orderedStarts starts
  let edges := archiveSynchronizedRow step cost sameReading actions
  have table := (indexedStableOn_iff graph horizon (reachableIndices graph (roots.map index))).mp stable
  have listed := archiveReachableIndices_iff vertices index located step cost sameReading actions
    reflects complete roots
  intro i j x y hx hy record a b ha hb
  let root : PProd S S := ⟨x,y⟩
  have allowed : root ∈ roots := by
    rw [archiveStartAt_get] at hx hy
    exact (mem_orderedStarts starts root).mpr
      ⟨List.mem_of_getElem? hx, List.mem_of_getElem? hy⟩
  have fixed p (reach : ArchiveReaches step cost root p) :
      bounds edges horizon.succ p = bounds edges horizon p := by
    have present := (listed (index p)).mpr ⟨root, allowed, p, reach, rfl⟩
    have equality := table (index p) present
    dsimp only [graph] at equality
    rw [archiveIndexedBounds_eq vertices index located, archiveIndexedBounds_eq vertices index located] at equality
    exact equality
  obtain ⟨finish, walk⟩ := matching_replays_form_weighted_walk step cost sameReading reflects
    record x y a b ha hb
  have endpoints := archive_reachable_fixed_bounds step cost sameReading actions reflects complete
    root horizon fixed (finish := finish) walk
  have attained := (archive_table_tight step cost sameReading actions reflects complete horizon root).2.1
  exact Int.le_trans endpoints.2 (largest i j x y hx hy _ attained)

private theorem onStableReachableHorizon_leastRadius
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (located : ∀ p, vertices[index p]? = some p)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (actions : List A)
    (reflects : ∀ a b, sameReading a b = true ↔ a = b)
    (complete : ∀ a, ∃ i, archiveStartAt actions i = some a)
    (starts : List S) (k : Nat)
    (stable : archiveIndexedStableForStarts vertices index step cost sameReading actions k starts = true)
    (result : StartPairReplay S A R)
    (first : archiveStartAt starts result.positions.fst = some result.origin.fst)
    (second : archiveStartAt starts result.positions.snd = some result.origin.snd)
    (walked : archiveWeightedWalk step cost result.replay.archive
      result.origin result.replay.finalPair result.replay.gap)
    (largest : ForArchiveStartPairs starts (fun x y =>
      ∀ gap, ShortGap step cost k ⟨x,y⟩ gap → gap ≤ result.replay.gap)) :
    0 ≤ result.replay.gap ∧ ∃ a b,
      replayArchiveClock step cost sameReading result.replay.archive result.origin.fst = some a ∧
      replayArchiveClock step cost sameReading result.replay.archive result.origin.snd = some b ∧
      a - b = result.replay.gap ∧
      ∀ r, HasUniformArchiveDecoder step cost sameReading starts r ↔
        archiveRoundedHalf result.replay.gap.toNat ≤ r := by
  have empty : ShortGap step cost k result.origin 0 :=
    ⟨[], result.origin, Nat.zero_le _, empty_weighted step cost result.origin⟩
  have nonneg := largest result.positions.fst result.positions.snd
    result.origin.fst result.origin.snd first second 0 empty
  have signedCap := stableUpper_caps_all_replays vertices index located step cost sameReading actions
    reflects complete starts k stable result largest
  obtain ⟨a, b, ha, hb, actual⟩ := weighted_walk_has_matching_replays step cost sameReading reflects walked
  refine ⟨nonneg, a, b, ha, hb, actual, ?_⟩
  intro r
  refine (decoder_iff_all_pair_gaps step cost sameReading starts r).trans ?_
  have half := archiveRoundedHalf_le_iff result.replay.gap.toNat r
  have cast : Int.ofNat result.replay.gap.toNat = result.replay.gap := Int.toNat_of_nonneg nonneg
  constructor
  · intro pairs
    have specific := (pairs result.positions.fst result.positions.snd
      result.origin.fst result.origin.snd first second result.replay.archive a b ha hb).1
    change a - b ≤ Int.ofNat (r + r) at specific
    change a - b = result.replay.gap at actual
    rw [actual, ← cast] at specific
    exact half.mpr (Int.ofNat_le.mp specific)
  · intro enough i j x y hi hj archive p q hp hq
    have enoughCost : result.replay.gap ≤ Int.ofNat (r + r) := by
      rw [← cast]
      exact Int.ofNat_le.mpr (half.mp enough)
    exact ⟨Int.le_trans (signedCap i j x y hi hj archive p q hp hq) enoughCost,
      Int.le_trans (signedCap j i y x hj hi archive q p hq hp) enoughCost⟩


/-- Compute the least uniform clock radius and a sharpness witness at the reachable horizon. -/
def indexedUniformArchiveRadiusAtReachableHorizon
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (actions : List A) (starts : List S) :
    Option (PProd Nat (Option (UniformArchiveWitness S A R))) :=
  match starts with
  | [] => some ⟨0, none⟩
  | head :: tail =>
    let graph := archiveIndexedGraph vertices index step cost sameReading actions
    let reachable := reachableIndices graph ((orderedStarts starts).map index)
    let horizon := (reachable.filter (offDiagonalRow vertices index)).length
    if indexedStableWithPotentials graph reachable (offDiagonalRow vertices index) then
      recoverUniformArchiveRadius vertices index step cost sameReading actions horizon head tail
    else none

theorem indexedUniformArchiveRadiusAtReachableHorizon_correct
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (located : ∀ p, vertices[index p]? = some p)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (actions : List A)
    (reflects : ∀ a b, sameReading a b = true ↔ a = b)
    (complete : ∀ a, ∃ i, archiveStartAt actions i = some a) (starts : List S) :
    let graph := archiveIndexedGraph vertices index step cost sameReading actions
    let roots : List (PProd S S) := starts.flatMap fun x => starts.map fun y => ⟨x,y⟩
    let reachable := reachableIndices graph (roots.map index)
    let cutoff := (reachable.filter (fun row =>
      match vertices[row]? with
      | none => false
      | some p => index ⟨p.fst,p.fst⟩ != row)).length
    match indexedUniformArchiveRadiusAtReachableHorizon vertices index step cost sameReading actions starts with
    | none => ∀ r, ¬ HasUniformArchiveDecoder step cost sameReading starts r
    | some result =>
      (∀ r, HasUniformArchiveDecoder step cost sameReading starts r ↔ result.fst ≤ r) ∧
      match result.snd with
      | none => starts = [] ∧ result.fst = 0
      | some w =>
        archiveStartAt starts w.positions.fst = some w.origin.fst ∧
        archiveStartAt starts w.positions.snd = some w.origin.snd ∧
        w.archive.length ≤ cutoff ∧
        replayArchiveClock step cost sameReading w.archive w.origin.fst = some w.leftCost ∧
        replayArchiveClock step cost sameReading w.archive w.origin.snd = some w.rightCost ∧
        0 ≤ w.leftCost - w.rightCost ∧
        result.fst = archiveRoundedHalf (w.leftCost - w.rightCost).toNat := by
  dsimp only
  cases starts with
  | nil =>
    simp only [indexedUniformArchiveRadiusAtReachableHorizon]
    exact ⟨fun r => ⟨fun _ => Nat.zero_le r, fun _ => ⟨fun _ => 0, by
      intro word value comesFrom
      obtain ⟨i, state, found, _⟩ := comesFrom
      change archiveStartAt ([] : List S) i = some state at found
      rw [archiveStartAt_get] at found
      simp at found⟩⟩, trivial, trivial⟩
  | cons head tail =>
    let starts := head :: tail
    let graph := archiveIndexedGraph vertices index step cost sameReading actions
    let reachable := reachableIndices graph ((orderedStarts starts).map index)
    let horizon := (reachable.filter (offDiagonalRow vertices index)).length
    let stable := indexedStableOn graph horizon reachable
    have completeDecision : stable = true ↔ ∃ r, HasUniformArchiveDecoder step cost sameReading starts r := by
      simpa only [indexedArchiveStableAtReachableHorizon, indexedStableWithPotentials_eq] using
        (indexedArchiveStableAtReachableHorizon_iff_has_decoder vertices index located step cost
          sameReading actions reflects complete starts)
    cases test : stable with
    | false =>
      have checked := test
      dsimp only [stable, horizon, reachable, graph, starts] at checked
      simp only [indexedUniformArchiveRadiusAtReachableHorizon, indexedStableWithPotentials_eq, checked,
        Bool.false_eq_true, ite_false]
      intro r decoder
      have yes := completeDecision.mpr ⟨r, decoder⟩
      rw [test] at yes
      cases yes
    | true =>
      obtain ⟨result, selected, first, second, short, walked, largest⟩ :=
        recoverStartPairReplay_correct vertices index located step cost sameReading reflects
          actions complete horizon head tail
      obtain ⟨nonneg, a, b, leftRun, rightRun, gap, least⟩ :=
        onStableReachableHorizon_leastRadius vertices index located step cost sameReading actions
          reflects complete starts horizon test result first second walked largest
      have checked := test
      dsimp only [stable, horizon, reachable, graph, starts] at checked
      dsimp only [horizon, reachable, graph, starts] at selected
      simp only [indexedUniformArchiveRadiusAtReachableHorizon, indexedStableWithPotentials_eq, checked, ite_true,
        recoverUniformArchiveRadius, selected, nativeReplayCost_eq,
        leftRun, rightRun, nativeRoundedHalf_eq]
      exact ⟨least, first, second, short, trivial, trivial, gap.symm ▸ nonneg,
        congrArg (fun n : Int => archiveRoundedHalf n.toNat) gap.symm⟩

end Omega.Computability.ArchiveTables
