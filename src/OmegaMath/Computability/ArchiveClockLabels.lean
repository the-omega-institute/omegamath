/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OmegaMath.Computability.ArchiveClockIndexedTables
public import OmegaMath.Computability.ArchiveClockUniformRadius
import all OmegaMath.Computability.ArchiveClockIndexedTables
import all OmegaMath.Computability.ArchiveClockUniformRadius
import Init.Data.Array.Lemmas

/-! Omega original.

Retain action and reading labels when materializing synchronized rows.
-/

public section

namespace Omega.Computability.ArchiveTables

universe u v w
variable {S : Type u} {A : Type v} {R : Type w}

structure LabelledEdge (V : Type u) (A : Type v) (R : Type w) where
  target : V
  weight : Int
  entry : PProd A R

private def labelledEdge (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (origin : PProd S S) (action : A) :
    Option (LabelledEdge (PProd S S) A R) :=
  match step origin.fst action with
  | none => none
  | some left =>
    match step origin.snd action with
    | none => none
    | some right =>
      if sameReading left.snd right.snd then
        some ⟨⟨left.fst, right.fst⟩, (cost origin.fst action).sub (cost origin.snd action),
          ⟨action, left.snd⟩⟩
      else none

private def withoutLabel (edge : LabelledEdge V A R) : PProd V Int := ⟨edge.target, edge.weight⟩

private theorem labelledEdge_erase (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (origin : PProd S S) (action : A) :
    (labelledEdge step cost sameReading origin action).map withoutLabel =
      nativeEdge step cost sameReading origin action := by
  unfold labelledEdge nativeEdge
  cases step origin.fst action <;> simp
  rename_i left
  cases step origin.snd action <;> simp
  rename_i right
  split <;> rfl

private theorem labelledEdge_sound (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (reflects : ∀ a b, sameReading a b = true ↔ a = b)
    (origin : PProd S S) (action : A) (edge : LabelledEdge (PProd S S) A R)
    (found : labelledEdge step cost sameReading origin action = some edge) :
    edge.entry.fst = action ∧ archiveWeightedWalk step cost [edge.entry] origin edge.target edge.weight := by
  unfold labelledEdge at found
  cases hleft : step origin.fst action with
  | none => simp [hleft] at found
  | some left =>
    cases hright : step origin.snd action with
    | none => simp [hleft, hright] at found
    | some right =>
      by_cases matchesReading : sameReading left.snd right.snd = true
      · simp only [hleft, hright, matchesReading, ite_true, Option.some.injEq] at found
        subst edge
        have agrees := (reflects left.snd right.snd).mp matchesReading
        have rightStep : step origin.snd action = some ⟨right.fst, left.snd⟩ := by
          cases right
          cases agrees
          exact hright
        exact ⟨rfl, cost origin.fst action, cost origin.snd action,
          archiveEnds_single step cost _ _ _ _ hleft, archiveEnds_single step cost _ _ _ _ rightStep, rfl⟩
      · simp [hleft, hright, matchesReading] at found

/-- Materialize all legal synchronized transitions along with the exact entry
    needed to replay each one. -/
def archiveLabelledRows (vertices : Array (PProd S S))
    (step : S → A → Option (PProd S R)) (cost : S → A → Int) (sameReading : R → R → Bool)
    (actions : List A) : Array (List (LabelledEdge (PProd S S) A R)) :=
  vertices.map fun p => actions.filterMap (labelledEdge step cost sameReading p)

/-- Erasing labels and encoding targets yields the existing signed-table graph. -/
theorem archiveLabelledRows_erase (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int) (sameReading : R → R → Bool)
    (actions : List A) :
    (archiveLabelledRows vertices step cost sameReading actions).map
      (List.map fun edge => ⟨index edge.target, edge.weight⟩) =
        archiveIndexedGraph vertices index step cost sameReading actions := by
  unfold archiveLabelledRows archiveIndexedGraph encodeRows nativeEdges
  rw [Array.map_map]
  congr 1
  funext origin
  simp only [Function.comp_apply, List.map_filterMap]
  congr 1
  funext action
  rw [← labelledEdge_erase step cost sameReading origin action, Option.map_map]
  rfl

/-- Every retained label replays the exact transition it describes. -/
theorem archiveLabelledRow_sound (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int) (sameReading : R → R → Bool)
    (reflects : ∀ a b, sameReading a b = true ↔ a = b) (actions : List A)
    (origin : PProd S S) (located : vertices[index origin]? = some origin)
    (edge : LabelledEdge (PProd S S) A R)
    (member : edge ∈ (archiveLabelledRows vertices step cost sameReading actions).getD (index origin) []) :
    edge.entry.fst ∈ actions ∧ archiveWeightedWalk step cost [edge.entry] origin edge.target edge.weight := by
  unfold archiveLabelledRows at member
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, located, Option.map_some, Option.getD_some]
    at member
  obtain ⟨action, allowed, found⟩ := List.mem_filterMap.mp member
  obtain ⟨recorded, replay⟩ := labelledEdge_sound step cost sameReading reflects origin action edge found
  exact ⟨recorded.symm ▸ allowed, replay⟩

structure LabelledReplay (S : Type u) (A : Type v) (R : Type w) where
  finalPair : PProd S S
  gap : Int
  archive : List (PProd A R)

/-- Decode outgoing row positions into a replayable archive and its signed charge. -/
def replayRowChoices (rows : Array (List (LabelledEdge (PProd S S) A R)))
    (index : PProd S S → Nat) (origin : PProd S S) : List Nat → Option (LabelledReplay S A R)
  | [] => some ⟨origin, 0, []⟩
  | i :: choices =>
    match (rows.getD (index origin) [])[i]? with
    | none => none
    | some edge =>
      (replayRowChoices rows index edge.target choices).map fun tail =>
        ⟨tail.finalPair, edge.weight.add tail.gap, edge.entry :: tail.archive⟩

/-- A successfully decoded sequence of row positions yields a legal,
    synchronized replay with one archive entry per choice. -/
theorem replayRowChoices_sound (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (located : ∀ p, vertices[index p]? = some p)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (reflects : ∀ a b, sameReading a b = true ↔ a = b)
    (actions : List A) (origin : PProd S S) (choices : List Nat) (result : LabelledReplay S A R)
    (found : replayRowChoices (archiveLabelledRows vertices step cost sameReading actions)
      index origin choices = some result) :
    result.archive.length = choices.length ∧
      archiveWeightedWalk step cost result.archive origin result.finalPair result.gap := by
  let rows := archiveLabelledRows vertices step cost sameReading actions
  change replayRowChoices rows index origin choices = some result at found
  induction choices generalizing origin result with
  | nil =>
    have exactResult : (⟨origin, 0, []⟩ : LabelledReplay S A R) = result := Option.some.inj found
    subst result
    exact ⟨rfl, empty_weighted step cost origin⟩
  | cons i rest ih =>
    rw [replayRowChoices] at found
    cases chosen : (rows.getD (index origin) [])[i]? with
    | none => simp only [chosen, reduceCtorEq] at found
    | some edge =>
      cases suffix : replayRowChoices rows index edge.target rest with
      | none => simp only [chosen, suffix, Option.map_none, reduceCtorEq] at found
      | some tail =>
        simp only [chosen, suffix, Option.map_some, Option.some.injEq] at found
        subst result
        have edgeProof := (archiveLabelledRow_sound vertices index step cost sameReading reflects
          actions origin (located origin) edge (List.mem_of_getElem? chosen)).2
        obtain ⟨length, tailProof⟩ := ih edge.target tail suffix
        exact ⟨congrArg Nat.succ length, append_weighted_archive_walk step cost edgeProof tailProof⟩

/-- Check a prefix and a proposed closed return supplied as row positions. -/
def checkRowLasso (rows : Array (List (LabelledEdge (PProd S S) A R)))
    (index : PProd S S → Nat) (origin : PProd S S) (initial cycle : List Nat) :
    Option (PProd (LabelledReplay S A R) (LabelledReplay S A R)) :=
  match replayRowChoices rows index origin initial with
  | none => none
  | some prefixReplay =>
    match replayRowChoices rows index prefixReplay.finalPair cycle with
    | none => none
    | some cycleReplay =>
      if index cycleReplay.finalPair = index prefixReplay.finalPair ∧ cycleReplay.gap ≠ 0
      then some ⟨prefixReplay, cycleReplay⟩
      else none

/-- An accepted lasso carries two legal replays, returns to the same
    ordered pair, and has a nonzero signed charge. -/
theorem checkRowLasso_sound (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (located : ∀ p, vertices[index p]? = some p)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (reflects : ∀ a b, sameReading a b = true ↔ a = b)
    (actions : List A) (origin : PProd S S) (initial cycle : List Nat)
    (prefixReplay cycleReplay : LabelledReplay S A R)
    (accepted : checkRowLasso (archiveLabelledRows vertices step cost sameReading actions)
      index origin initial cycle = some ⟨prefixReplay, cycleReplay⟩) :
    prefixReplay.archive.length + cycleReplay.archive.length = initial.length + cycle.length ∧
      archiveWeightedWalk step cost prefixReplay.archive origin prefixReplay.finalPair prefixReplay.gap ∧
      archiveWeightedWalk step cost cycleReplay.archive prefixReplay.finalPair prefixReplay.finalPair cycleReplay.gap ∧
      cycleReplay.gap ≠ 0 := by
  let rows := archiveLabelledRows vertices step cost sameReading actions
  change checkRowLasso rows index origin initial cycle = some ⟨prefixReplay, cycleReplay⟩ at accepted
  unfold checkRowLasso at accepted
  cases first : replayRowChoices rows index origin initial with
  | none => simp only [first, reduceCtorEq] at accepted
  | some pre =>
    cases second : replayRowChoices rows index pre.finalPair cycle with
    | none => simp only [first, second, reduceCtorEq] at accepted
    | some loop =>
      simp only [first, second] at accepted
      by_cases checked : index loop.finalPair = index pre.finalPair ∧ loop.gap ≠ 0
      · rw [ite_eq_left checked] at accepted
        have replays := Option.some.inj accepted
        have prefixResult : pre = prefixReplay := congrArg PProd.fst replays
        have cycleResult : loop = cycleReplay := congrArg PProd.snd replays
        subst prefixReplay cycleReplay
        have samePair : loop.finalPair = pre.finalPair := by
          apply Option.some.inj
          rw [← located loop.finalPair, checked.1, located pre.finalPair]
        obtain ⟨leftLength, leftReplay⟩ := replayRowChoices_sound vertices index located step cost
          sameReading reflects actions origin initial pre first
        obtain ⟨rightLength, rightReplay⟩ := replayRowChoices_sound vertices index located step cost
          sameReading reflects actions pre.finalPair cycle loop second
        exact ⟨by rw [leftLength, rightLength], leftReplay, by simpa only [samePair] using rightReplay, checked.2⟩
      · rw [ite_eq_right checked] at accepted
        contradiction

/-- An accepted lasso reached from two indexed starts rules out every
    uniform integer error radius. -/
theorem checkRowLasso_refutesUniformDecoder
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (located : ∀ p, vertices[index p]? = some p)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (reflects : ∀ a b, sameReading a b = true ↔ a = b)
    (actions : List A) (starts : List S) (origin : PProd S S)
    (i j : Nat) (first : archiveStartAt starts i = some origin.fst)
    (second : archiveStartAt starts j = some origin.snd)
    (initial cycle : List Nat) (prefixReplay cycleReplay : LabelledReplay S A R)
    (accepted : checkRowLasso (archiveLabelledRows vertices step cost sameReading actions)
      index origin initial cycle = some ⟨prefixReplay, cycleReplay⟩) :
    ∀ radius, ¬ HasUniformArchiveDecoder step cost sameReading starts radius := by
  obtain ⟨_, prefixOK, cycleOK, nonzero⟩ := checkRowLasso_sound vertices index located step cost
    sameReading reflects actions origin initial cycle prefixReplay cycleReplay accepted
  intro radius decoder
  have fits := (decoder_iff_all_pair_gaps step cost sameReading starts radius).mp decoder
    i j origin.fst origin.snd first second
  exact nonzero (bounded_replays_force_closed_archive_zero step cost sameReading reflects
    prefixOK cycleOK (Int.ofNat (radius.add radius)) fits)

end Omega.Computability.ArchiveTables
