/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OmegaMath.Computability.ArchiveClockIndexedRadius
import all OmegaMath.Computability.ArchiveClockIndexedRadius
import all OmegaMath.Computability.ArchiveClockIndexedTables
import all OmegaMath.Computability.ArchiveClockShortestReplay

/-! Omega original.

Extract and validate a nonzero closed return from indexed archive tables.
-/

public section

namespace Omega.Computability.ArchiveTables

universe u v w
variable {S : Type u} {A : Type v} {R : Type w}

private def scanFirstReturn (seen : List Nat) : List Nat → Option (Nat × Nat)
  | [] => none
  | v :: rest =>
    match seen.findIdx? (· == v) with
    | some earlier => some (earlier, seen.length)
    | none => scanFirstReturn (seen ++ [v]) rest

private def traceRows (graph : IndexedGraph) (origin : Nat) : List Nat → Option (List Nat)
  | [] => some [origin]
  | slot :: rest =>
    match (graph.getD origin [])[slot]? with
    | none => none
    | some edge => (traceRows graph edge.fst rest).map (origin :: ·)

private structure RowDiscovery where
  vertex : Nat
  seed : Nat × Nat
  reversedSlots : List Nat

private structure RowSearch where
  seen : Array Bool
  queue : Array RowDiscovery

private def RowSearch.enqueue (state : RowSearch) (discovery : RowDiscovery) : RowSearch :=
  if state.seen.getD discovery.vertex true then state
  else ⟨state.seen.setIfInBounds discovery.vertex true, state.queue.push discovery⟩

private def RowSearch.extend (parent : RowDiscovery) (row : List (PProd Nat Int)) (search : RowSearch) :
    RowSearch :=
  row.zipIdx.foldl (fun state (edge, slot) =>
    state.enqueue ⟨edge.fst, parent.seed, slot :: parent.reversedSlots⟩) search

private def RowSearch.explore (graph : IndexedGraph) : Nat → Nat → RowSearch → RowSearch
  | 0, _, search => search
  | fuel + 1, next, search =>
    match search.queue[next]? with
    | none => search
    | some parent =>
      RowSearch.explore graph fuel next.succ (search.extend parent (graph.getD parent.vertex []))

private def discoverRows {S : Type u} (graph : IndexedGraph) (index : PProd S S → Nat) (starts : List S) :
    Array RowDiscovery :=
  let positions := starts.zipIdx
  let seeds := positions.foldl (fun search (left, i) =>
    positions.foldl (fun state (right, j) => state.enqueue ⟨index ⟨left, right⟩, (i, j), []⟩) search)
    {seen := Array.replicate graph.size false, queue := #[]}
  (RowSearch.explore graph graph.size 0 seeds).queue

private structure IndexedLassoCandidate where
  seed : Nat × Nat
  initial : List Nat
  cycle : List Nat

private def extractRowLasso (graph : IndexedGraph) (starts : List S)
    (discovery : Unit → Array RowDiscovery) (horizon : Nat) : Option IndexedLassoCandidate := do
  guard (!starts.isEmpty)
  let reachable := discovery ()
  let previous := indexedBounds graph horizon
  let current := advance graph previous
  let growing ← reachable.find? (fun p =>
    layerUpper previous p.vertex < layerUpper current p.vertex)
  let history := indexedHistory graph (horizon + 1)
  let slots ← backtrackUpper graph history growing.vertex
  let vertices ← traceRows graph growing.vertex slots
  let (earlier, later) ← scanFirstReturn [] vertices
  let count := later - earlier
  let cycleVertices := (vertices.drop earlier).take count
  let cycleSlots := (slots.drop earlier).take count
  let entry ← reachable.find? (fun p => cycleVertices.contains p.vertex)
  let offset ← cycleVertices.findIdx? (· == entry.vertex)
  some ⟨entry.seed, entry.reversedSlots.reverse, cycleSlots.drop offset ++ cycleSlots.take offset⟩

structure IndexedArchiveLasso (S : Type u) (A : Type v) (R : Type w) where
  leftStart : Nat
  rightStart : Nat
  initial : LabelledReplay S A R
  cycle : LabelledReplay S A R

private def extractIndexedArchiveLassoFrom
    (graph : IndexedGraph) (discovery : Unit → Array RowDiscovery)
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (actions : List A) (horizon : Nat) (starts : List S) :
    Option (IndexedArchiveLasso S A R) :=
  match extractRowLasso graph starts discovery horizon with
  | none => none
  | some candidate =>
    if candidate.initial.length + candidate.cycle.length ≤ horizon then
      match starts[candidate.seed.1]?, starts[candidate.seed.2]? with
      | some x, some y =>
        (checkRowLasso (archiveLabelledRows vertices step cost sameReading actions)
          index ⟨x, y⟩ candidate.initial candidate.cycle).map fun replays =>
            ⟨candidate.seed.1, candidate.seed.2, replays.fst, replays.snd⟩
      | _, _ => none
    else none

private def extractIndexedArchiveLassoAt
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (actions : List A) (horizon : Nat) (starts : List S) :
    Option (IndexedArchiveLasso S A R) :=
  let graph := archiveIndexedGraph vertices index step cost sameReading actions
  extractIndexedArchiveLassoFrom graph (fun _ => discoverRows graph index starts)
    vertices index step cost sameReading actions horizon starts

private theorem extractIndexedArchiveLassoAt_sound
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (located : ∀ p, vertices[index p]? = some p)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (reflects : ∀ a b, sameReading a b = true ↔ a = b)
    (actions : List A) (horizon : Nat) (starts : List S) (w : IndexedArchiveLasso S A R)
    (found : extractIndexedArchiveLassoAt vertices index step cost sameReading actions horizon starts = some w) :
    w.initial.archive.length + w.cycle.archive.length ≤ horizon ∧
    ∃ x y, archiveStartAt starts w.leftStart = some x ∧
      archiveStartAt starts w.rightStart = some y ∧
      archiveWeightedWalk step cost w.initial.archive ⟨x,y⟩ w.initial.finalPair w.initial.gap ∧
      archiveWeightedWalk step cost w.cycle.archive w.initial.finalPair w.initial.finalPair w.cycle.gap ∧
      w.cycle.gap ≠ 0 ∧
      ∀ r, ¬ HasUniformArchiveDecoder step cost sameReading starts r := by
  unfold extractIndexedArchiveLassoAt extractIndexedArchiveLassoFrom at found
  generalize search : extractRowLasso (archiveIndexedGraph vertices index step cost sameReading actions)
    starts (fun _ => discoverRows (archiveIndexedGraph vertices index step cost sameReading actions) index starts)
    horizon = candidate
  cases candidate with
  | none => simp only [search, reduceCtorEq] at found
  | some c =>
    simp only [search] at found
    split at found
    next short =>
      cases left : starts[c.seed.1]? with
      | none => simp only [left, reduceCtorEq] at found
      | some x =>
        cases right : starts[c.seed.2]? with
        | none => simp only [left, right, reduceCtorEq] at found
        | some y =>
          simp only [left, right] at found
          let rows := archiveLabelledRows vertices step cost sameReading actions
          let origin : PProd S S := ⟨x, y⟩
          change (checkRowLasso rows index origin c.initial c.cycle).map
            (fun (pair : PProd (LabelledReplay S A R) (LabelledReplay S A R)) =>
              IndexedArchiveLasso.mk c.seed.1 c.seed.2 pair.fst pair.snd) = some w at found
          generalize check : checkRowLasso rows index origin c.initial c.cycle = outcome
          cases outcome with
          | none => simp only [check, Option.map_none, reduceCtorEq] at found
          | some replays =>
            have same : IndexedArchiveLasso.mk c.seed.1 c.seed.2 replays.fst replays.snd = w :=
              Option.some.inj (by simpa only [check, Option.map_some] using found)
            subst w
            have hl : archiveStartAt starts c.seed.1 = some x := by
              rwa [archiveStartAt_get]
            have hr : archiveStartAt starts c.seed.2 = some y := by
              rwa [archiveStartAt_get]
            cases replays with
            | mk first loop =>
              obtain ⟨length, before, around, nonzero⟩ := checkRowLasso_sound vertices index located
                step cost sameReading reflects actions origin c.initial c.cycle first loop check
              have noDecoder := checkRowLasso_refutesUniformDecoder vertices index located
                step cost sameReading reflects actions starts origin c.seed.1 c.seed.2 hl hr
                c.initial c.cycle first loop check
              exact ⟨length ▸ short, x, y, hl, hr, before, around, nonzero, noDecoder⟩
    next => contradiction

/-- Seek a bounded, nonzero closed return and validate its labelled replay.
    Use `indexedUniformArchiveRadius` to decide boundedness for complete inputs. -/
def extractIndexedArchiveLasso
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (actions : List A) (states starts : List S) :
    Option (IndexedArchiveLasso S A R) :=
  extractIndexedArchiveLassoAt vertices index step cost sameReading actions
    (states.length.mul states.length.pred) starts

theorem extractIndexedArchiveLasso_sound
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (located : ∀ p, vertices[index p]? = some p)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (reflects : ∀ a b, sameReading a b = true ↔ a = b)
    (actions : List A) (states starts : List S) (w : IndexedArchiveLasso S A R)
    (found : extractIndexedArchiveLasso vertices index step cost sameReading actions states starts = some w) :
    w.initial.archive.length + w.cycle.archive.length ≤ states.length.mul states.length.pred ∧
    ∃ x y, archiveStartAt starts w.leftStart = some x ∧
      archiveStartAt starts w.rightStart = some y ∧
      archiveWeightedWalk step cost w.initial.archive ⟨x,y⟩ w.initial.finalPair w.initial.gap ∧
      archiveWeightedWalk step cost w.cycle.archive w.initial.finalPair w.initial.finalPair w.cycle.gap ∧
      w.cycle.gap ≠ 0 ∧
      ∀ r, ¬ HasUniformArchiveDecoder step cost sameReading starts r :=
  extractIndexedArchiveLassoAt_sound vertices index located step cost sameReading reflects actions
    (states.length.mul states.length.pred) starts w found

end Omega.Computability.ArchiveTables
