/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OmegaMath.Computability.ArchiveClockLabels
import all OmegaMath.Computability.ArchiveClockLabels
import all OmegaMath.Computability.ArchiveClockIndexedTables

/-! Omega original.

Recover the shortest labelled replay attaining a signed archive gap.
-/

public section

namespace Omega.Computability.ArchiveTables

universe u v w
variable {S : Type u} {A : Type v} {R : Type w}

private def upperAt (graph : IndexedGraph) (k v : Nat) : Int :=
  ((indexedBounds graph k).getD v ⟨0, 0⟩).snd

private def layerUpper (layer : Array Bounds) (i : Nat) : Int :=
  (layer.getD i ⟨0, 0⟩).snd

private def indexedHistory (graph : IndexedGraph) : Nat → List (Array Bounds)
  | 0 => [indexedBounds graph 0]
  | k + 1 =>
    let previous := indexedHistory graph k
    advance graph (previous.headD #[]) :: previous

private theorem indexedHistory_head (graph : IndexedGraph) (k : Nat) :
    (indexedHistory graph k).headD #[] = indexedBounds graph k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change advance graph ((indexedHistory graph k).headD #[]) = indexedBounds graph k.succ
    rw [ih, indexedBounds_succ]

private def backtrackUpper (graph : IndexedGraph) : List (Array Bounds) → Nat → Option (List Nat)
  | current :: previous :: earlier, origin =>
    let row := graph.getD origin []
    let goal := layerUpper current origin
    if goal = 0 then some []
    else if goal = layerUpper previous origin then
      backtrackUpper graph (previous :: earlier) origin
    else
      match row.findIdx? (fun edge => edge.snd + layerUpper previous edge.fst == goal) with
      | none => none
      | some pos =>
        match row[pos]? with
        | none => none
        | some edge => (backtrackUpper graph (previous :: earlier) edge.fst).map (pos :: ·)
  | [_], _ => some []
  | [], _ => none

private theorem nativeUpper_winner (previous : Array Bounds) (edges : List (PProd Nat Int)) :
    let goal := (nativeRow (fun i => previous.getD i ⟨0, 0⟩) edges).snd
    goal = 0 ∨ ∃ edge ∈ edges, edge.snd + layerUpper previous edge.fst = goal := by
  induction edges with
  | nil => exact Or.inl rfl
  | cons edge rest ih =>
    let value := edge.snd + layerUpper previous edge.fst
    let tail := (nativeRow (fun i => previous.getD i ⟨0, 0⟩) rest).snd
    change max value tail = 0 ∨
      ∃ e ∈ edge :: rest, e.snd + layerUpper previous e.fst = max value tail
    rcases Int.le_total tail value with take | skip
    · rw [Int.max_eq_left take]
      exact Or.inr ⟨edge, List.mem_cons_self, rfl⟩
    · rw [Int.max_eq_right skip]
      rcases ih with empty | ⟨other, member, eq⟩
      · exact Or.inl empty
      · exact Or.inr ⟨other, List.mem_cons_of_mem _ member, eq⟩

private theorem upperAt_zero (graph : IndexedGraph) (origin : Nat) :
    upperAt graph 0 origin = 0 :=
  congrArg PProd.snd (getD_map (fun _ : List (PProd Nat Int) => (⟨0, 0⟩ : Bounds)) graph origin [])

private theorem upperAt_succ (graph : IndexedGraph) (k origin : Nat) :
    upperAt graph k.succ origin =
      (nativeRow (fun i => (indexedBounds graph k).getD i ⟨0, 0⟩) (graph.getD origin [])).snd := by
  unfold upperAt
  rw [indexedBounds_succ]
  unfold advance
  exact congrArg PProd.snd (getD_map _ graph origin [])

private theorem upperAt_winner (graph : IndexedGraph) (k origin : Nat) :
    upperAt graph k.succ origin = 0 ∨
      ∃ edge ∈ graph.getD origin [], edge.snd + upperAt graph k edge.fst =
        upperAt graph k.succ origin := by
  rw [upperAt_succ]
  exact nativeUpper_winner (indexedBounds graph k) (graph.getD origin [])

private theorem upperAt_monotone
    (graph : IndexedGraph) (smaller larger : Nat) (ordered : smaller ≤ larger) (origin : Nat) :
    upperAt graph smaller origin ≤ upperAt graph larger origin := by
  have next (k : Nat) : ∀ p, upperAt graph k p ≤ upperAt graph k.succ p := by
    induction k with
    | zero =>
      intro p
      rw [upperAt_zero, upperAt_succ]
      generalize graph.getD p [] = row
      induction row with
      | nil => exact Int.le_refl _
      | cons edge tail ih =>
        exact Int.le_trans ih (Int.le_max_right _ _)
    | succ k ih =>
      intro p
      rw [upperAt_succ graph k, upperAt_succ graph k.succ]
      generalize graph.getD p [] = row
      induction row with
      | nil => exact Int.le_refl _
      | cons edge tail tailLe =>
        exact Int.max_le.mpr ⟨
          Int.le_trans (Int.add_le_add_left (ih edge.fst) edge.snd) (Int.le_max_left _ _),
          Int.le_trans tailLe (Int.le_max_right _ _)⟩
  induction ordered with
  | refl => exact Int.le_refl _
  | step _ ih => exact Int.le_trans ih (next _ _)

private def indexedChoicesGap (graph : IndexedGraph) (origin : Nat) : List Nat → Option Int
  | [] => some 0
  | pos :: rest =>
    match (graph.getD origin [])[pos]? with
    | none => none
    | some edge => (indexedChoicesGap graph edge.fst rest).map (edge.snd + ·)

private theorem indexedHistory_cons (graph : IndexedGraph) (k : Nat) :
    indexedHistory graph k = indexedBounds graph k :: (indexedHistory graph k).tail := by
  cases k with
  | zero => rfl
  | succ k =>
    show advance graph ((indexedHistory graph k).headD #[]) :: indexedHistory graph k = _
    rw [indexedHistory_head, ← indexedBounds_succ]
    rfl

private theorem backtrackUpper_attains (graph : IndexedGraph) (k origin : Nat) :
    ∃ slots, backtrackUpper graph (indexedHistory graph k) origin = some slots ∧
      slots.length ≤ k ∧ indexedChoicesGap graph origin slots = some (upperAt graph k origin) ∧
      ∀ j < slots.length, upperAt graph j origin < upperAt graph k origin := by
  induction k generalizing origin with
  | zero =>
    exact ⟨[], rfl, Nat.le_refl 0, by simp [indexedChoicesGap, upperAt_zero],
      fun j impossible => (Nat.not_lt_zero j impossible).elim⟩
  | succ k ih =>
    have layers : indexedHistory graph k.succ =
        indexedBounds graph k.succ :: indexedHistory graph k := by
      change advance graph ((indexedHistory graph k).headD #[]) :: indexedHistory graph k = _
      rw [indexedHistory_head, ← indexedBounds_succ]
    have back :
        backtrackUpper graph (indexedHistory graph k.succ) origin =
          (if upperAt graph k.succ origin = 0 then some []
          else if upperAt graph k.succ origin = upperAt graph k origin then
            backtrackUpper graph (indexedHistory graph k) origin
          else
            match (graph.getD origin []).findIdx?
                (fun edge => edge.snd + upperAt graph k edge.fst == upperAt graph k.succ origin) with
            | none => none
            | some pos =>
              match (graph.getD origin [])[pos]? with
              | none => none
              | some edge => (backtrackUpper graph (indexedHistory graph k) edge.fst).map (pos :: ·)) := by
      rw [layers, indexedHistory_cons graph k]
      rfl
    by_cases zero : upperAt graph k.succ origin = 0
    · exact ⟨[], by rw [back, ite_eq_left zero], Nat.zero_le _, by simp [indexedChoicesGap, zero],
        fun j impossible => (Nat.not_lt_zero j impossible).elim⟩
    by_cases same : upperAt graph k.succ origin = upperAt graph k origin
    · obtain ⟨slots, found, length, gap, shortest⟩ := ih origin
      exact ⟨slots, by rw [back, ite_eq_right zero, ite_eq_left same, found],
        Nat.le_trans length (Nat.le_succ _), same ▸ gap, same ▸ shortest⟩
    let row := graph.getD origin []
    let fits := fun (edge : PProd Nat Int) => edge.snd + upperAt graph k edge.fst == upperAt graph k.succ origin
    have existsEdge := (upperAt_winner graph k origin).resolve_left zero
    cases picked : row.findIdx? fits with
    | none =>
      obtain ⟨edge, member, works⟩ := existsEdge
      have rejected := List.findIdx?_eq_none_iff.mp picked edge member
      simp [fits, works] at rejected
    | some pos =>
      obtain ⟨inside, works, _⟩ := List.findIdx?_eq_some_iff_getElem.mp picked
      let edge := row[pos]
      have seen : row[pos]? = some edge := List.getElem?_eq_getElem inside
      have attains : edge.snd + upperAt graph k edge.fst = upperAt graph k.succ origin :=
        beq_iff_eq.mp works
      obtain ⟨slots, found, length, gap, _⟩ := ih edge.fst
      dsimp only [row, fits] at picked seen
      refine ⟨pos :: slots, ?_, Nat.succ_le_succ length, ?_, ?_⟩
      · rw [back, ite_eq_right zero, ite_eq_right same]
        simp only [picked, seen, found, Option.map_some]
      · simp only [indexedChoicesGap, seen, gap, Option.map_some, attains]
      · intro j shorter
        have prior := upperAt_monotone graph j k
          (Nat.le_trans (Nat.le_of_lt_succ shorter) length) origin
        have grew := upperAt_monotone graph k k.succ (Nat.le_succ k) origin
        have strict := Int.not_le.mp (fun reverse => same (Int.le_antisymm reverse grew))
        exact Int.lt_of_le_of_lt prior strict

private theorem replayRowChoices_indexed
    (rows : Array (List (LabelledEdge (PProd S S) A R))) (index : PProd S S → Nat)
    (origin : PProd S S) (slots : List Nat) :
    (replayRowChoices rows index origin slots).map LabelledReplay.gap =
      indexedChoicesGap (rows.map (List.map fun edge => ⟨index edge.target, edge.weight⟩))
        (index origin) slots := by
  induction slots generalizing origin with
  | nil => rfl
  | cons pos slots ih =>
    let encode := fun edge : LabelledEdge (PProd S S) A R => (⟨index edge.target, edge.weight⟩ : PProd Nat Int)
    have mapped : (rows.map (List.map encode)).getD (index origin) [] =
        (rows.getD (index origin) []).map encode := getD_map (List.map encode) rows (index origin) []
    rw [replayRowChoices, indexedChoicesGap]
    change _ = (match ((rows.map (List.map encode)).getD (index origin) [])[pos]? with
      | none => none
      | some edge =>
        (indexedChoicesGap (rows.map (List.map encode)) edge.fst slots).map (edge.snd + ·))
    rw [mapped, List.getElem?_map]
    cases (rows.getD (index origin) [])[pos]? with
    | none => rfl
    | some edge =>
      simp only [Option.map_some]
      change _ = (indexedChoicesGap (rows.map (List.map encode)) (index edge.target) slots).map
        (edge.weight + ·)
      rw [← ih edge.target, Option.map_map, Option.map_map]
      rfl

/-- Compute a shortest archive attaining the upper gap within the given horizon.
    The computation keeps the table layers needed to reconstruct the archive. -/
def shortestUpperReplay (rows : Array (List (LabelledEdge (PProd S S) A R)))
    (index : PProd S S → Nat) (horizon : Nat) (origin : PProd S S) :
    Option (LabelledReplay S A R) :=
  let graph := rows.map (List.map fun edge => ⟨index edge.target, edge.weight⟩)
  match backtrackUpper graph (indexedHistory graph horizon) (index origin) with
  | none => none
  | some slots => replayRowChoices rows index origin slots

/-- Complete, consistently indexed rows return an attaining archive. Every shorter
    legal archive has strictly smaller signed gap. -/
theorem shortestUpperReplay_correct
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (located : ∀ p, vertices[index p]? = some p)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (reflects : ∀ a b, sameReading a b = true ↔ a = b)
    (actions : List A) (complete : ∀ a, ∃ i, archiveStartAt actions i = some a)
    (horizon : Nat) (origin : PProd S S) :
    ∃ result, shortestUpperReplay (archiveLabelledRows vertices step cost sameReading actions)
        index horizon origin = some result ∧
      result.archive.length ≤ horizon ∧
      archiveWeightedWalk step cost result.archive origin result.finalPair result.gap ∧
      (∀ gap, ShortGap step cost horizon origin gap → gap ≤ result.gap) ∧
      ∀ k < result.archive.length, ∀ gap, ShortGap step cost k origin gap → gap < result.gap := by
  let rows := archiveLabelledRows vertices step cost sameReading actions
  let graph := archiveIndexedGraph vertices index step cost sameReading actions
  obtain ⟨slots, found, length, gap, shortest⟩ :=
    backtrackUpper_attains graph horizon (index origin)
  have difference := replayRowChoices_indexed rows index origin slots
  dsimp only [rows] at difference
  rw [archiveLabelledRows_erase, gap] at difference
  generalize ran : replayRowChoices rows index origin slots = replay
  cases replay with
  | none =>
    change (replayRowChoices rows index origin slots).map LabelledReplay.gap = _ at difference
    simp [ran] at difference
  | some result =>
    change (replayRowChoices rows index origin slots).map LabelledReplay.gap = _ at difference
    have attained : result.gap = upperAt graph horizon (index origin) :=
      Option.some.inj (by simpa only [ran, Option.map_some] using difference)
    obtain ⟨lengthEq, walked⟩ := replayRowChoices_sound vertices index located step cost
      sameReading reflects actions origin slots result ran
    have bound (k : Nat) (z : Int) (present : ShortGap step cost k origin z) :
        z ≤ upperAt graph k (index origin) :=
      ((archiveIndexedBounds_tight vertices index located step cost sameReading actions
        reflects complete k origin).2.2 z present).2
    refine ⟨result, ?_, lengthEq ▸ length, walked, ?_, ?_⟩
    · unfold shortestUpperReplay
      rw [archiveLabelledRows_erase]
      change (match backtrackUpper graph (indexedHistory graph horizon) (index origin) with
        | none => none
        | some slots => replayRowChoices rows index origin slots) = some result
      simpa only [found] using ran
    · intro z present
      rw [attained]
      exact bound horizon z present
    · intro k small z present
      rw [attained]
      exact Int.lt_of_le_of_lt (bound k z present) (shortest k (lengthEq ▸ small))

end Omega.Computability.ArchiveTables
