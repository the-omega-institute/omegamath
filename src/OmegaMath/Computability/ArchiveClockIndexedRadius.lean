/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OmegaMath.Computability.ArchiveClockShortestReplay
public import OmegaMath.Computability.ArchiveClockReachability
import all OmegaMath.Computability.ArchiveClockShortestReplay
import all OmegaMath.Computability.ArchiveClockReachability
import all OmegaMath.Computability.ArchiveClockIndexedTables
import all OmegaMath.Computability.ArchiveClockUniformRadius
import all OmegaMath.Computability.ArchiveClockFiniteWalk
import all OmegaMath.Computability.ArchiveClockApproximation
import Init.Omega

/-! Omega original.

Compute and certify the least uniform radius for finite archive starts.
-/

public section

namespace Omega.Computability.ArchiveTables
universe u v w
variable {S : Type u} {A : Type v} {R : Type w}

/-- Return the first position of an element with maximal score in a nonempty list. -/
private def bestStart (score : S → Int) (head : S) : List S → PProd Nat S
  | [] => ⟨0, head⟩
  | next :: later =>
    let best := bestStart score next later
    if score best.snd ≤ score head then ⟨0, head⟩ else ⟨best.fst.succ, best.snd⟩

private theorem bestStart_spec (score : S → Int) (head : S) (tail : List S) :
    let best := bestStart score head tail
    (head :: tail)[best.fst]? = some best.snd ∧
      ∀ i state, (head :: tail)[i]? = some state →
        score state ≤ score best.snd ∧ (score state = score best.snd → best.fst ≤ i) := by
  induction tail generalizing head with
  | nil =>
    change (head :: [])[0]? = some head ∧ ∀ i state, (head :: [])[i]? = some state →
      score state ≤ score head ∧ (score state = score head → 0 ≤ i)
    refine ⟨rfl, ?_⟩
    intro i state found
    cases i with
    | zero =>
      have id : head = state := Option.some.inj found
      exact ⟨id ▸ Int.le_refl _, fun _ => Nat.zero_le _⟩
    | succ i => simp at found
  | cons next later ih =>
    let best := bestStart score next later
    obtain ⟨located, maximal⟩ := ih next
    unfold bestStart
    change (let winner : PProd Nat S :=
      if score best.snd ≤ score head then ⟨0, head⟩ else ⟨best.fst.succ, best.snd⟩
      (head :: next :: later)[winner.fst]? = some winner.snd ∧
        ∀ i state, (head :: next :: later)[i]? = some state →
          score state ≤ score winner.snd ∧ (score state = score winner.snd → winner.fst ≤ i))
    split
    next earlier =>
      refine ⟨rfl, ?_⟩
      intro i state found
      refine ⟨?_, fun _ => Nat.zero_le _⟩
      cases i with
      | zero =>
        have id : head = state := Option.some.inj found
        exact id ▸ Int.le_refl _
      | succ i => exact Int.le_trans (maximal i state found).1 earlier
    next laterBetter =>
      refine ⟨located, ?_⟩
      intro i state found
      cases i with
      | zero =>
        have id : head = state := Option.some.inj found
        have strict : score state < score best.snd := id ▸ Int.not_le.mp laterBetter
        exact ⟨Int.le_of_lt strict, fun same => (Int.lt_irrefl _ (same ▸ strict)).elim⟩
      | succ i =>
        obtain ⟨below, earliest⟩ := maximal i state found
        exact ⟨below, fun same => Nat.succ_le_succ (earliest same)⟩

private def bestStartPair (score : PProd S S → Int) (head : S) (tail : List S) :
    PProd (PProd Nat Nat) (PProd S S) :=
  let bestRight x := bestStart (fun y => score ⟨x, y⟩) head tail
  let left := bestStart (fun x => score ⟨x, (bestRight x).snd⟩) head tail
  let right := bestRight left.snd
  ⟨⟨left.fst, right.fst⟩, ⟨left.snd, right.snd⟩⟩

private theorem bestStartPair_spec (score : PProd S S → Int) (head : S) (tail : List S) :
    let best := bestStartPair score head tail
    (head :: tail)[best.fst.fst]? = some best.snd.fst ∧
    (head :: tail)[best.fst.snd]? = some best.snd.snd ∧
    ∀ i j x y, (head :: tail)[i]? = some x → (head :: tail)[j]? = some y →
      score ⟨x, y⟩ ≤ score best.snd ∧
      (score ⟨x, y⟩ = score best.snd →
        best.fst.fst < i ∨ (best.fst.fst = i ∧ best.fst.snd ≤ j)) := by
  let bestRight x := bestStart (fun y => score ⟨x, y⟩) head tail
  let left := bestStart (fun x => score ⟨x, (bestRight x).snd⟩) head tail
  let right := bestRight left.snd
  have rightSpec x := bestStart_spec (fun y => score ⟨x, y⟩) head tail
  have leftSpec := bestStart_spec (fun x => score ⟨x, (bestRight x).snd⟩) head tail
  refine ⟨leftSpec.1, (rightSpec left.snd).1, ?_⟩
  intro i j x y hx hy
  change score ⟨x, y⟩ ≤ score ⟨left.snd, right.snd⟩ ∧
    (score ⟨x, y⟩ = score ⟨left.snd, right.snd⟩ →
      left.fst < i ∨ (left.fst = i ∧ right.fst ≤ j))
  have localBest := ((rightSpec x).2 j y hy).1
  obtain ⟨globalBest, leftTie⟩ := leftSpec.2 i x hx
  change score ⟨x, (bestRight x).snd⟩ ≤ score ⟨left.snd, right.snd⟩ at globalBest
  refine ⟨Int.le_trans localBest globalBest, ?_⟩
  intro tie
  have middleEqual : score ⟨x, (bestRight x).snd⟩ = score ⟨left.snd, right.snd⟩ :=
    Int.le_antisymm globalBest (tie ▸ localBest)
  rcases Nat.lt_or_eq_of_le (leftTie middleEqual) with before | same
  · exact Or.inl before
  · have leftState : left.snd = x := Option.some.inj (leftSpec.1.symm.trans (same.symm ▸ hx))
    have rowTie : score ⟨left.snd, y⟩ = score ⟨left.snd, right.snd⟩ := by
      simpa only [leftState] using tie
    exact Or.inr ⟨same, ((rightSpec left.snd).2 j y hy).2 rowTie⟩

private theorem archiveStartAt_get (starts : List S) (i : Nat) :
    archiveStartAt starts i = starts[i]? := by
  induction starts generalizing i with
  | nil => rfl
  | cons _ _ ih => cases i with
    | zero => rfl
    | succ i => exact ih i

private def orderedStarts (starts : List S) : List (PProd S S) :=
  starts.flatMap fun x => starts.map fun y => ⟨x, y⟩

private theorem mem_orderedStarts (starts : List S) (p : PProd S S) :
    p ∈ orderedStarts starts ↔ p.fst ∈ starts ∧ p.snd ∈ starts := by
  unfold orderedStarts
  rcases p with ⟨x, y⟩
  constructor
  · intro included
    obtain ⟨left, hl, includesRight⟩ := List.mem_flatMap.mp included
    obtain ⟨right, hr, same⟩ := List.mem_map.mp includesRight
    cases same
    exact ⟨hl, hr⟩
  · intro included
    exact List.mem_flatMap.mpr ⟨x, included.1, List.mem_map.mpr ⟨y, included.2, rfl⟩⟩

private def archiveIndexedStableForStarts
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (actions : List A) (horizon : Nat) (starts : List S) : Bool :=
  let graph := archiveIndexedGraph vertices index step cost sameReading actions
  indexedStableOn graph horizon (reachableIndices graph ((orderedStarts starts).map index))

private theorem archiveIndexedStableForStarts_iff
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (located : ∀ p, vertices[index p]? = some p)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (actions : List A)
    (reflects : ∀ a b, sameReading a b = true ↔ a = b)
    (complete : ∀ a, ∃ i, archiveStartAt actions i = some a)
    (states : List S) (listsStates : ∀ a, ∃ i, archiveStartAt states i = some a)
    (compare : ∀ a b : S, a = b ∨ a ≠ b) (starts : List S) :
    archiveIndexedStableForStarts vertices index step cost sameReading actions
      (states.length.mul states.length.pred) starts = true ↔
    ForArchiveStartPairs starts (fun x y =>
      ∀ p, ArchiveReaches step cost ⟨x,y⟩ p → ∀ segment gap,
        archiveWeightedWalk step cost segment p p gap → gap = 0) := by
  let graph := archiveIndexedGraph vertices index step cost sameReading actions
  let horizon := states.length.mul states.length.pred
  let roots := orderedStarts starts
  have known (roots : List (PProd S S)) :=
    archiveReachableIndices_iff vertices index located step cost sameReading actions reflects complete roots
  have each (root : PProd S S) := archiveIndexedStableFrom_iff vertices index located step cost
    sameReading actions reflects complete states listsStates compare root
  change indexedStableOn graph horizon (reachableIndices graph (roots.map index)) = true ↔ _
  rw [indexedStableOn_iff]
  constructor
  · intro stable i j x y hx hy
    change archiveStartAt starts i = some x at hx
    change archiveStartAt starts j = some y at hy
    rw [archiveStartAt_get] at hx hy
    let root : PProd S S := ⟨x, y⟩
    have seed : root ∈ roots := (mem_orderedStarts starts root).mpr
      ⟨List.mem_of_getElem? hx, List.mem_of_getElem? hy⟩
    apply (each root).mp
    unfold archiveIndexedStableFrom
    rw [indexedStableOn_iff]
    intro n reached
    obtain ⟨_, fixed, p, path, rfl⟩ := (known [root] n).mp reached
    simp only [List.mem_singleton] at fixed
    exact stable (index p) ((known roots (index p)).mpr ⟨root, seed, p, fixed ▸ path, rfl⟩)
  · intro perStart n reached
    obtain ⟨root, seed, p, path, rfl⟩ := (known roots n).mp reached
    obtain ⟨left, right⟩ := (mem_orderedStarts starts root).mp seed
    obtain ⟨i, hx⟩ := List.mem_iff_getElem?.mp left
    obtain ⟨j, hy⟩ := List.mem_iff_getElem?.mp right
    have closed := perStart i j root.fst root.snd
      (by rwa [archiveStartAt_get]) (by rwa [archiveStartAt_get])
    have stable := (each root).mpr closed
    unfold archiveIndexedStableFrom at stable
    rw [indexedStableOn_iff] at stable
    exact stable (index p) ((known [root] (index p)).mpr ⟨root, by simp, p, path, rfl⟩)

private structure StartPairReplay (S : Type u) (A : Type v) (R : Type w) where
  positions : PProd Nat Nat
  origin : PProd S S
  replay : LabelledReplay S A R

private def recoverStartPairReplay (rows : Array (List (LabelledEdge (PProd S S) A R)))
    (index : PProd S S → Nat) (horizon : Nat) (head : S) (tail : List S) :
    Option (StartPairReplay S A R) :=
  let graph := rows.map (List.map fun edge => ⟨index edge.target, edge.weight⟩)
  let history := indexedHistory graph horizon
  let best := bestStartPair (fun p => layerUpper (history.headD #[]) (index p)) head tail
  match backtrackUpper graph history (index best.snd) with
  | none => none
  | some slots => (replayRowChoices rows index best.snd slots).map fun replay =>
      ⟨best.fst, best.snd, replay⟩

private theorem recoverStartPairReplay_correct
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (located : ∀ p, vertices[index p]? = some p)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (reflects : ∀ a b, sameReading a b = true ↔ a = b)
    (actions : List A) (complete : ∀ a, ∃ i, archiveStartAt actions i = some a)
    (horizon : Nat) (head : S) (tail : List S) :
    ∃ result, recoverStartPairReplay (archiveLabelledRows vertices step cost sameReading actions)
        index horizon head tail = some result ∧
      archiveStartAt (head :: tail) result.positions.fst = some result.origin.fst ∧
      archiveStartAt (head :: tail) result.positions.snd = some result.origin.snd ∧
      result.replay.archive.length ≤ horizon ∧
      archiveWeightedWalk step cost result.replay.archive result.origin result.replay.finalPair result.replay.gap ∧
      ForArchiveStartPairs (head :: tail)
        (fun x y => ∀ gap, ShortGap step cost horizon ⟨x, y⟩ gap → gap ≤ result.replay.gap) := by
  let graph := archiveIndexedGraph vertices index step cost sameReading actions
  let score := fun p : PProd S S => upperAt graph horizon (index p)
  let best := bestStartPair score head tail
  have selection := bestStartPair_spec score head tail
  obtain ⟨replay, computed, length, walked, _, _⟩ := shortestUpperReplay_correct
    vertices index located step cost sameReading reflects actions complete horizon best.snd
  obtain ⟨slots, found, _, value, _⟩ := backtrackUpper_attains graph horizon (index best.snd)
  have ran : replayRowChoices (archiveLabelledRows vertices step cost sameReading actions)
      index best.snd slots = some replay := by
    unfold shortestUpperReplay at computed
    simp only [archiveLabelledRows_erase] at computed
    change (match backtrackUpper graph (indexedHistory graph horizon) (index best.snd) with
      | none => none
      | some choices => replayRowChoices (archiveLabelledRows vertices step cost sameReading actions)
          index best.snd choices) = some replay at computed
    simpa only [found] using computed
  have gap : replay.gap = score best.snd := by
    have decoded := replayRowChoices_indexed
      (archiveLabelledRows vertices step cost sameReading actions) index best.snd slots
    rw [archiveLabelledRows_erase, ran, value] at decoded
    exact Option.some.inj decoded
  refine ⟨⟨best.fst, best.snd, replay⟩, ?_, ?_, ?_, length, walked, ?_⟩
  · unfold recoverStartPairReplay
    simp only [archiveLabelledRows_erase, indexedHistory_head]
    change (match backtrackUpper graph (indexedHistory graph horizon) (index best.snd) with
      | none => none
      | some choices => (replayRowChoices (archiveLabelledRows vertices step cost sameReading actions)
          index best.snd choices).map (fun r => StartPairReplay.mk best.fst best.snd r)) = _
    simp only [found, ran, Option.map_some]
  · rw [archiveStartAt_get]
    exact selection.1
  · rw [archiveStartAt_get]
    exact selection.2.1
  · intro i j x y hx hy z existsReplay
    change archiveStartAt (head :: tail) i = some x at hx
    change archiveStartAt (head :: tail) j = some y at hy
    rw [archiveStartAt_get] at hx hy
    have pointwise := (archiveIndexedBounds_tight vertices index located step cost sameReading actions
      reflects complete horizon ⟨x, y⟩).2.2 z existsReplay
    change z ≤ replay.gap
    rw [gap]
    exact Int.le_trans pointwise.2 ((selection.2.2 i j x y hx hy).1)

private theorem onStableStarts_leastRadius
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (reflects : ∀ a b, sameReading a b = true ↔ a = b)
    (states : List S) (listsStates : ∀ x, ∃ i, archiveStartAt states i = some x)
    (compare : ∀ a b : S, a = b ∨ a ≠ b) (starts : List S)
    (closed : ForArchiveStartPairs starts (fun x y =>
      ∀ p, ArchiveReaches step cost ⟨x,y⟩ p → ∀ segment gap,
        archiveWeightedWalk step cost segment p p gap → gap = 0))
    (result : StartPairReplay S A R)
    (first : archiveStartAt starts result.positions.fst = some result.origin.fst)
    (second : archiveStartAt starts result.positions.snd = some result.origin.snd)
    (short : result.replay.archive.length ≤ states.length.mul states.length.pred)
    (walked : archiveWeightedWalk step cost result.replay.archive result.origin result.replay.finalPair result.replay.gap)
    (largest : ForArchiveStartPairs starts (fun x y =>
      ∀ gap, ShortGap step cost (states.length.mul states.length.pred) ⟨x, y⟩ gap →
        gap ≤ result.replay.gap)) :
    ∃ leftCost rightCost,
      replayArchiveClock step cost sameReading result.replay.archive result.origin.fst = some leftCost ∧
      replayArchiveClock step cost sameReading result.replay.archive result.origin.snd = some rightCost ∧
      leftCost - rightCost = result.replay.gap ∧
      ∀ r, HasUniformArchiveDecoder step cost sameReading starts r ↔
        archiveRoundedHalf result.replay.gap.toNat ≤ r := by
  let horizon := states.length.mul states.length.pred
  have empty : ShortGap step cost horizon result.origin 0 :=
    ⟨[], result.origin, Nat.zero_le _, empty_weighted step cost result.origin⟩
  have nonneg := largest result.positions.fst result.positions.snd result.origin.fst result.origin.snd
    first second 0 empty
  let spread := result.replay.gap.toNat
  have gapNat : Int.ofNat spread = result.replay.gap := Int.toNat_of_nonneg nonneg
  have bound (i j : Nat) (x y : S)
      (hi : archiveStartAt starts i = some x) (hj : archiveStartAt starts j = some y)
      (word : List (PProd A R)) (n : word.length ≤ horizon) (a b : Int)
      (ha : replayArchiveClock step cost sameReading word x = some a)
      (hb : replayArchiveClock step cost sameReading word y = some b) : a - b ≤ Int.ofNat spread := by
    obtain ⟨finish, path⟩ := matching_replays_form_weighted_walk step cost sameReading reflects word x y a b ha hb
    rw [gapNat]
    exact largest i j x y hi hj _ ⟨word, finish, n, path⟩
  have certificate : ArchiveRadiusCertificate step cost sameReading starts states spread := by
    intro i j x y hi hj
    constructor
    · intro initial cycle atPair a b before around
      exact closed i j x y hi hj atPair ⟨initial, a, before⟩ cycle b around
    · intro word n a b ha hb
      exact ⟨bound i j x y hi hj word n a b ha hb, bound j i y x hj hi word n b a hb ha⟩
  obtain ⟨a, b, ha, hb, realizeGap⟩ :=
    weighted_walk_has_matching_replays step cost sameReading reflects walked
  refine ⟨a, b, ha, hb, realizeGap, ?_⟩
  intro radius
  exact archive_least_uniform_radius_iff step cost sameReading starts states spread radius
    reflects compare listsStates certificate result.positions.fst result.positions.snd
    result.origin.fst result.origin.snd first second result.replay.archive short a b ha hb
    (realizeGap.trans gapNat.symm)

structure UniformArchiveWitness (S : Type u) (A : Type v) (R : Type w) where
  positions : PProd Nat Nat
  origin : PProd S S
  archive : List (PProd A R)
  leftCost : Int
  rightCost : Int

private def nativeReplayCost
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) : List (PProd A R) → S → Option Int
  | [], _ => some 0
  | entry :: rest, state =>
    match step state entry.fst with
    | none => none
    | some next =>
      if sameReading next.snd entry.snd then
        (nativeReplayCost step cost sameReading rest next.fst).map (cost state entry.fst + ·)
      else none

private theorem nativeReplayCost_eq (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (archive : List (PProd A R)) (origin : S) :
    nativeReplayCost step cost sameReading archive origin = replayArchiveClock step cost sameReading archive origin := by
  induction archive generalizing origin with
  | nil => rfl
  | cons entry rest ih =>
    unfold nativeReplayCost
    cases legal : step origin entry.fst with
    | none => simp [replayArchiveClock, legal]
    | some next =>
      cases reading : sameReading next.snd entry.snd <;> simp [ih, replayArchiveClock, legal, reading]
      rfl

private theorem nativeRoundedHalf_eq (spread : Nat) :
    (spread + 1) / 2 = archiveRoundedHalf spread := by
  have char := archiveRoundedHalf_le_iff spread
  apply Nat.le_antisymm
  · have twice := (char (archiveRoundedHalf spread)).mp (Nat.le_refl _)
    change spread ≤ archiveRoundedHalf spread + archiveRoundedHalf spread at twice
    omega
  · apply (char ((spread + 1) / 2)).mpr
    change spread ≤ (spread + 1) / 2 + (spread + 1) / 2
    omega

private def recoverUniformArchiveRadius
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (actions : List A) (horizon : Nat) (head : S) (tail : List S) :
    Option (PProd Nat (Option (UniformArchiveWitness S A R))) :=
  let rows := archiveLabelledRows vertices step cost sameReading actions
  match recoverStartPairReplay rows index horizon head tail with
  | none => none
  | some result =>
    let run := nativeReplayCost step cost sameReading result.replay.archive
    match run result.origin.fst, run result.origin.snd with
    | some left, some right =>
      some ⟨(result.replay.gap.toNat + 1) / 2,
        some ⟨result.positions, result.origin, result.replay.archive, left, right⟩⟩
    | _, _ => none

/-- Return the least uniform radius and the paired archive proving its sharpness.
    The empty start list has radius zero. Growing discrepancies return none. -/
def indexedUniformArchiveRadius
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (actions : List A) (states starts : List S) :
    Option (PProd Nat (Option (UniformArchiveWitness S A R))) :=
  match starts with
  | [] => some ⟨0, none⟩
  | head :: tail =>
    let horizon := states.length.mul states.length.pred
    if archiveIndexedStableForStarts vertices index step cost sameReading actions horizon starts then
      recoverUniformArchiveRadius vertices index step cost sameReading actions horizon head tail
    else none

theorem indexedUniformArchiveRadius_correct
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (located : ∀ p, vertices[index p]? = some p)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (actions : List A)
    (reflects : ∀ a b, sameReading a b = true ↔ a = b)
    (complete : ∀ a, ∃ i, archiveStartAt actions i = some a)
    (states : List S) (listsStates : ∀ x, ∃ i, archiveStartAt states i = some x)
    (compare : ∀ a b : S, a = b ∨ a ≠ b) (starts : List S) :
    match indexedUniformArchiveRadius vertices index step cost sameReading actions states starts with
    | none => ∀ r, ¬ HasUniformArchiveDecoder step cost sameReading starts r
    | some result =>
      (∀ r, HasUniformArchiveDecoder step cost sameReading starts r ↔ result.fst ≤ r) ∧
      match result.snd with
      | none => starts = [] ∧ result.fst = 0
      | some w =>
        archiveStartAt starts w.positions.fst = some w.origin.fst ∧
        archiveStartAt starts w.positions.snd = some w.origin.snd ∧
        w.archive.length ≤ states.length.mul states.length.pred ∧
        replayArchiveClock step cost sameReading w.archive w.origin.fst = some w.leftCost ∧
        replayArchiveClock step cost sameReading w.archive w.origin.snd = some w.rightCost ∧
        0 ≤ w.leftCost - w.rightCost ∧
        result.fst = archiveRoundedHalf (w.leftCost - w.rightCost).toNat := by
  cases starts with
  | nil =>
    simp only [indexedUniformArchiveRadius]
    exact ⟨fun r => ⟨fun _ => Nat.zero_le r, fun _ => ⟨fun _ => 0, by
      intro word value comesFrom
      obtain ⟨i, state, h, _⟩ := comesFrom
      change archiveStartAt ([] : List S) i = some state at h
      rw [archiveStartAt_get] at h
      simp at h⟩⟩, trivial, trivial⟩
  | cons head tail =>
    let horizon := states.length.mul states.length.pred
    let starts := head :: tail
    let stable := archiveIndexedStableForStarts vertices index step cost sameReading actions horizon starts
    let known := archiveIndexedStableForStarts_iff vertices index located step cost sameReading
      actions reflects complete states listsStates compare starts
    have casesStable : stable = true ↔ _ := known
    cases check : stable with
    | false =>
      have test := check
      dsimp only [stable, starts, horizon] at test
      simp only [indexedUniformArchiveRadius, test, Bool.false_eq_true, ite_false]
      intro r decoder
      have cert := (archive_uniform_radius_iff step cost sameReading starts states r
        reflects compare listsStates).mp decoder
      have yes := casesStable.mpr (by
        intro i j x y hi hj atPair reaches cycle gap walked
        obtain ⟨initial, weight, path⟩ := reaches
        exact (cert i j x y hi hj).1 path walked)
      rw [check] at yes
      cases yes
    | true =>
      obtain ⟨result, selected, first, second, short, walked, largest⟩ :=
        recoverStartPairReplay_correct vertices index located step cost sameReading reflects
          actions complete horizon head tail
      obtain ⟨a, b, leftRun, rightRun, gap, least⟩ :=
        onStableStarts_leastRadius step cost sameReading reflects states listsStates compare
          starts (casesStable.mp check) result first second short walked largest
      have test := check
      dsimp only [stable, starts, horizon] at test
      have selection := selected
      dsimp only [horizon] at selection
      simp only [indexedUniformArchiveRadius, test, ite_true, recoverUniformArchiveRadius, selection, nativeReplayCost_eq, nativeRoundedHalf_eq,
        leftRun, rightRun]
      have empty : ShortGap step cost horizon result.origin 0 :=
        ⟨[], result.origin, Nat.zero_le _, empty_weighted step cost result.origin⟩
      have nonneg := largest result.positions.fst result.positions.snd result.origin.fst
        result.origin.snd first second 0 empty
      exact ⟨least, first, second, short, trivial, trivial, gap.symm ▸ nonneg,
        congrArg (fun n : Int => archiveRoundedHalf n.toNat) gap.symm⟩

end Omega.Computability.ArchiveTables
