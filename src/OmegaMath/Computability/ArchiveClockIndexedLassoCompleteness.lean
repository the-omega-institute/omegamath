/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OmegaMath.Computability.ArchiveClockIndexedLasso
import all OmegaMath.Computability.ArchiveClockIndexedLasso
import all OmegaMath.Computability.ArchiveClockIndexedRadius
import all OmegaMath.Computability.ArchiveClockIndexedTables
import all OmegaMath.Computability.ArchiveClockShortestReplay
import all OmegaMath.Computability.ArchiveClockLabels
import all OmegaMath.Computability.ArchiveClockSearch
import all OmegaMath.Computability.ArchiveClockSignedTables
import all OmegaMath.Computability.ArchiveClockFiniteWalk
import all OmegaMath.Computability.ArchiveClockReachability
import Init.Omega

/-! Omega original.

Prove that the indexed lasso extractor is complete for finite archive clocks.
-/

public section

namespace Omega.Computability.ArchiveTables

universe u v w
variable {S : Type u} {A : Type v} {R : Type w}

private theorem scanFirstReturn_correct {seen : List Nat} (fresh : seen.Nodup) (rest : List Nat) :
    let path := seen ++ rest
    match scanFirstReturn seen rest with
    | none => path.Nodup
    | some (earlier, later) =>
      earlier < later ∧ later < path.length ∧ path[earlier]? = path[later]? ∧ (path.take later).Nodup := by
  induction rest generalizing seen with
  | nil => simpa [scanFirstReturn] using fresh
  | cons v rest ih =>
    simp only [scanFirstReturn]
    cases found : seen.findIdx? (· == v) with
    | none =>
      have absent : v ∉ seen := by
        intro hv
        have wrong := List.findIdx?_eq_none_iff.mp found v hv
        simp at wrong
      have newFresh : (seen ++ [v]).Nodup := by
        rw [List.nodup_append]
        refine ⟨fresh, by simp, ?_⟩
        intro a ha b hb e
        have same : b = v := List.mem_singleton.mp hb
        exact absent (e.trans same ▸ ha)
      simpa only [List.append_assoc, List.singleton_append] using (ih newFresh)
    | some position =>
      obtain ⟨within, equal, _⟩ := List.findIdx?_eq_some_iff_getElem.mp found
      have hv : seen[position] = v := beq_iff_eq.mp equal
      have earlier := List.getElem?_append_left (l₂ := v :: rest) within
      have later := List.getElem?_append_right (l₂ := v :: rest)
        (i := seen.length) (Nat.le_refl seen.length)
      refine ⟨within, by simp, ?_, ?_⟩
      · rw [earlier, later, List.getElem?_eq_getElem within, hv]
        simp
      · rwa [List.take_append_of_le_length (Nat.le_refl seen.length), List.take_length]

private def followRows (graph : IndexedGraph) (origin : Nat) : List Nat → Option Nat
  | [] => some origin
  | slot :: rest =>
    match (graph.getD origin [])[slot]? with
    | none => none
    | some edge => followRows graph edge.fst rest

private theorem traceRows_spec (graph : IndexedGraph) (slots : List Nat) (origin : Nat)
    (path : List Nat) (found : traceRows graph origin slots = some path) :
    path.length = slots.length + 1 ∧
      ∀ i ≤ slots.length, followRows graph origin (slots.take i) = path[i]? := by
  induction slots generalizing origin path with
  | nil =>
    have exactPath : path = [origin] := (Option.some.inj found).symm
    subst path
    refine ⟨rfl, ?_⟩
    intro i h
    cases Nat.eq_zero_of_le_zero h
    rfl
  | cons slot rest ih =>
    rw [traceRows] at found
    cases visited : (graph.getD origin [])[slot]? with
    | none => simp only [visited, reduceCtorEq] at found
    | some edge =>
      cases suffix : traceRows graph edge.fst rest with
      | none => simp only [visited, suffix, Option.map_none, reduceCtorEq] at found
      | some tail =>
        have exactPath : origin :: tail = path :=
          Option.some.inj (by simpa only [visited, suffix, Option.map_some] using found)
        subst path
        obtain ⟨length, prefixSpec⟩ := ih edge.fst tail suffix
        refine ⟨congrArg Nat.succ length, ?_⟩
        intro i h
        cases i with
        | zero => rfl
        | succ i =>
          simp only [List.take_succ_cons, followRows, visited, List.getElem?_cons_succ]
          exact prefixSpec i (Nat.le_of_succ_le_succ h)

private theorem followRows_append (graph : IndexedGraph) (first second : List Nat) (origin : Nat) :
    followRows graph origin (first ++ second) =
      (followRows graph origin first).bind (fun mid => followRows graph mid second) := by
  induction first generalizing origin with
  | nil => rfl
  | cons slot rest ih =>
    simp only [List.cons_append, followRows]
    cases (graph.getD origin [])[slot]? with
    | none => rfl
    | some edge => exact ih edge.fst

private def firstRowsReturn (graph : IndexedGraph) (origin : Nat) (slots : List Nat) :
    Option (Nat × Nat) :=
  (traceRows graph origin slots).bind (scanFirstReturn [])

private theorem firstRowsReturn_sound (graph : IndexedGraph) (origin : Nat) (slots : List Nat)
    (i j : Nat) (found : firstRowsReturn graph origin slots = some (i, j)) :
    i < j ∧ j ≤ slots.length ∧ ∃ atLoop,
      followRows graph origin (slots.take i) = some atLoop ∧
      followRows graph atLoop ((slots.drop i).take (j - i)) = some atLoop := by
  unfold firstRowsReturn at found
  cases traced : traceRows graph origin slots with
  | none => simp [traced] at found
  | some path =>
    simp only [traced, Option.bind_some] at found
    have returned := scanFirstReturn_correct List.nodup_nil path
    simp only [found, List.nil_append] at returned
    obtain ⟨lt, jPath, same, _⟩ := returned
    obtain ⟨length, follows⟩ := traceRows_spec graph slots origin path traced
    have jSlots : j ≤ slots.length := by omega
    have iSlots : i ≤ slots.length := by omega
    have pick := List.getElem?_eq_getElem jPath
    have followedI := follows i iSlots
    have followedJ := follows j jSlots
    rw [same, pick] at followedI
    rw [pick] at followedJ
    have split : slots.take j = slots.take i ++ (slots.drop i).take (j - i) := by
      have cut := (List.take_append_drop i (slots.take j)).symm
      simpa only [List.take_take, Nat.min_eq_left (Nat.le_of_lt lt), List.drop_take] using cut
    rw [split, followRows_append, followedI] at followedJ
    exact ⟨lt, jSlots, path[j], followedI, followedJ⟩

private theorem indexedChoiceWeight_exists (graph : IndexedGraph) (origin terminal : Nat)
    (slots : List Nat) (followed : followRows graph origin slots = some terminal) :
    ∃ weight, indexedChoicesGap graph origin slots = some weight := by
  induction slots generalizing origin with
  | nil => exact ⟨0, rfl⟩
  | cons slot rest ih =>
    rw [followRows] at followed
    cases used : (graph.getD origin [])[slot]? with
    | none => simp only [used, reduceCtorEq] at followed
    | some edge =>
      obtain ⟨tail, has⟩ := ih edge.fst (by simpa only [used] using followed)
      exact ⟨edge.snd + tail, by simp only [indexedChoicesGap, used, has, Option.map_some]⟩

private theorem indexedChoiceWeight_append (graph : IndexedGraph) (origin terminal : Nat)
    (first second : List Nat) (followed : followRows graph origin first = some terminal)
    (front back : Int) (frontWeight : indexedChoicesGap graph origin first = some front)
    (backWeight : indexedChoicesGap graph terminal second = some back) :
    indexedChoicesGap graph origin (first ++ second) = some (front + back) := by
  induction first generalizing origin front with
  | nil =>
    cases Option.some.inj followed
    cases Option.some.inj frontWeight
    simpa only [List.nil_append, Int.zero_add] using backWeight
  | cons slot rest ih =>
    rw [followRows] at followed
    rw [indexedChoicesGap] at frontWeight
    cases used : (graph.getD origin [])[slot]? with
    | none => simp only [used, reduceCtorEq] at followed
    | some edge =>
      cases remaining : indexedChoicesGap graph edge.fst rest with
      | none => simp only [used, remaining, Option.map_none, reduceCtorEq] at frontWeight
      | some amount =>
        have cost := Option.some.inj (by simpa only [used, remaining, Option.map_some] using frontWeight)
        have joined := ih edge.fst (by simpa only [used] using followed) amount remaining
        simp only [List.cons_append, indexedChoicesGap, used, joined, Option.map_some, ← cost, Int.add_assoc]

private theorem indexedEdgeWeight_le (previous : Array Bounds)
    (edges : List (PProd Nat Int)) (edge : PProd Nat Int) (isEdge : edge ∈ edges) :
    edge.snd + layerUpper previous edge.fst ≤
      (nativeRow (fun i => previous.getD i ⟨0, 0⟩) edges).snd := by
  induction edges with
  | nil => exact (List.not_mem_nil isEdge).elim
  | cons next rest ih =>
    rcases List.mem_cons.mp isEdge with rfl | inTail
    · exact Int.le_max_left _ _
    · exact Int.le_trans (ih inTail) (Int.le_max_right _ _)

private theorem indexedChoiceWeight_le (graph : IndexedGraph) (slots : List Nat)
    (origin horizon : Nat) (within : slots.length ≤ horizon) (weight : Int)
    (paid : indexedChoicesGap graph origin slots = some weight) : weight ≤ upperAt graph horizon origin := by
  induction slots generalizing origin horizon weight with
  | nil =>
    have zero : 0 = weight := Option.some.inj paid
    rw [← zero, ← upperAt_zero graph origin]
    exact upperAt_monotone graph 0 horizon (Nat.zero_le _) origin
  | cons slot rest ih =>
    cases horizon with
    | zero => simp at within
    | succ k =>
      rw [indexedChoicesGap] at paid
      cases chosen : (graph.getD origin [])[slot]? with
      | none => simp only [chosen, reduceCtorEq] at paid
      | some edge =>
        cases suffix : indexedChoicesGap graph edge.fst rest with
        | none => simp only [chosen, suffix, Option.map_none, reduceCtorEq] at paid
        | some tail =>
          have exactGap : edge.snd + tail = weight := Option.some.inj
            (by simpa only [chosen, suffix, Option.map_some] using paid)
          have tailBound := ih edge.fst k (Nat.le_of_succ_le_succ within) tail suffix
          have edgeBound := indexedEdgeWeight_le (indexedBounds graph k) (graph.getD origin [])
            edge (List.mem_of_getElem? chosen)
          rw [← exactGap, upperAt_succ]
          exact Int.le_trans (Int.add_le_add_left tailBound edge.snd) edgeBound

private theorem indexedChoiceWeight_split (graph : IndexedGraph) (origin : Nat)
    (first second : List Nat) (charge : Int)
    (paid : indexedChoicesGap graph origin (first ++ second) = some charge) :
    ∃ mid front back, followRows graph origin first = some mid ∧
      indexedChoicesGap graph origin first = some front ∧
      indexedChoicesGap graph mid second = some back ∧ front + back = charge := by
  induction first generalizing origin charge with
  | nil => exact ⟨origin, 0, charge, rfl, rfl, paid, Int.zero_add _⟩
  | cons slot rest ih =>
    simp only [List.cons_append, indexedChoicesGap] at paid
    cases chosen : (graph.getD origin [])[slot]? with
    | none => simp only [chosen, reduceCtorEq] at paid
    | some edge =>
      cases suffix : indexedChoicesGap graph edge.fst (rest ++ second) with
      | none => simp only [chosen, suffix, Option.map_none, reduceCtorEq] at paid
      | some tail =>
        have cost : edge.snd + tail = charge := Option.some.inj
          (by simpa only [chosen, suffix, Option.map_some] using paid)
        obtain ⟨mid, front, back, followed, frontWeight, backWeight, sum⟩ :=
          ih edge.fst tail suffix
        refine ⟨mid, edge.snd + front, back, ?_, ?_, backWeight, ?_⟩
        · simp only [followRows, chosen, followed]
        · simp only [indexedChoicesGap, chosen, frontWeight, Option.map_some]
        · rwa [Int.add_assoc, sum]

private theorem firstRowsReturn_charge_ge_growth (graph : IndexedGraph) (origin : Nat)
    (slots : List Nat) (i j : Nat) (returned : firstRowsReturn graph origin slots = some (i, j))
    (k : Nat) (within : slots.length ≤ k + 1) (weight : Int)
    (paid : indexedChoicesGap graph origin slots = some weight) :
    ∃ atLoop loopWeight,
      followRows graph origin (slots.take i) = some atLoop ∧
      followRows graph atLoop ((slots.drop i).take (j - i)) = some atLoop ∧
      indexedChoicesGap graph atLoop ((slots.drop i).take (j - i)) = some loopWeight ∧
      weight - upperAt graph k origin ≤ loopWeight := by
  obtain ⟨earlier, inPath, atLoop, before, closes⟩ := firstRowsReturn_sound graph origin slots i j returned
  let initial := slots.take i
  let cycle := (slots.drop i).take (j - i)
  let remainder := (slots.drop i).drop (j - i)
  have assembled : initial ++ (cycle ++ remainder) = slots := by
    simp only [initial, cycle, remainder, List.take_append_drop]
  have splitWeight : indexedChoicesGap graph origin (initial ++ (cycle ++ remainder)) = some weight :=
    assembled ▸ paid
  obtain ⟨mid, a, b, before', initialWeight, restWeight, total⟩ :=
    indexedChoiceWeight_split graph origin initial (cycle ++ remainder) weight splitWeight
  have midEq : mid = atLoop := Option.some.inj (before'.symm.trans before)
  subst mid
  obtain ⟨after, c, d, closes', cycleWeight, remainderWeight, suffix⟩ :=
    indexedChoiceWeight_split graph atLoop cycle remainder b restWeight
  have afterEq : after = atLoop := Option.some.inj (closes'.symm.trans closes)
  subst after
  refine ⟨atLoop, c, before, closes, cycleWeight, ?_⟩
  have removed := indexedChoiceWeight_append graph origin atLoop initial remainder before a d
    initialWeight remainderWeight
  have shorter : (initial ++ remainder).length ≤ k := by
    simp only [initial, remainder, List.length_append, List.length_take, List.length_drop]
    omega
  have capped := indexedChoiceWeight_le graph (initial ++ remainder) origin k shorter (a + d) removed
  omega

private theorem traceRows_exists_of_weight (graph : IndexedGraph) (origin : Nat) (slots : List Nat)
    (gap : Int) (witness : indexedChoicesGap graph origin slots = some gap) :
    ∃ path, traceRows graph origin slots = some path := by
  induction slots generalizing origin gap with
  | nil => exact ⟨[origin], rfl⟩
  | cons slot rest ih =>
    rw [indexedChoicesGap] at witness
    cases picked : (graph.getD origin [])[slot]? with
    | none => simp only [picked, reduceCtorEq] at witness
    | some edge =>
      cases paid : indexedChoicesGap graph edge.fst rest with
      | none => simp only [picked, paid, Option.map_none, reduceCtorEq] at witness
      | some charge =>
        obtain ⟨tail, found⟩ := ih edge.fst charge paid
        exact ⟨origin :: tail, by simp only [traceRows, picked, found, Option.map_some]⟩

private theorem firstReturn_before_exiting_pool (graph : IndexedGraph) (origin k : Nat)
    (slots path pool : List Nat) (found : traceRows graph origin slots = some path)
    (length : slots.length = k + 1) (small : pool.length ≤ k)
    (covered : path.take (k + 1) ⊆ pool) :
    ∃ i j, scanFirstReturn [] path = some (i, j) ∧ i < j ∧ j ≤ k := by
  have pathLength := (traceRows_spec graph slots origin path found).1
  have firstLength : (path.take (k + 1)).length = k + 1 := by
    rw [List.length_take, Nat.min_eq_left (by omega)]
  cases result : scanFirstReturn [] path with
  | none =>
    have allDistinct := scanFirstReturn_correct List.nodup_nil path
    simp only [result, List.nil_append] at allDistinct
    have many := ((List.take_sublist (k + 1) path).nodup allDistinct).length_le_of_subset covered
    omega
  | some pair =>
    cases pair with
    | mk i j =>
      have returned := scanFirstReturn_correct List.nodup_nil path
      simp only [result, List.nil_append] at returned
      obtain ⟨before, _, _, distinct⟩ := returned
      have endsSoon : j ≤ k := by
        apply Nat.le_of_not_gt
        intro late
        have sub : (path.take (k + 1)).Sublist (path.take j) := by
          simpa only [List.take_take, Nat.min_eq_left (by omega : k + 1 ≤ j)] using
            (List.take_sublist (k + 1) (path.take j))
        have many := (sub.nodup distinct).length_le_of_subset covered
        omega
      exact ⟨i, j, rfl, before, endsSoon⟩

private theorem replayRowChoices_endpoint
    (rows : Array (List (LabelledEdge (PProd S S) A R))) (index : PProd S S → Nat)
    (origin : PProd S S) (slots : List Nat) :
    (replayRowChoices rows index origin slots).map (fun r => index r.finalPair) =
      followRows (rows.map (List.map fun edge => ⟨index edge.target, edge.weight⟩)) (index origin) slots := by
  induction slots generalizing origin with
  | nil => rfl
  | cons pos slots ih =>
    let encode := fun edge : LabelledEdge (PProd S S) A R => (⟨index edge.target, edge.weight⟩ : PProd Nat Int)
    have mapped : (rows.map (List.map encode)).getD (index origin) [] =
        (rows.getD (index origin) []).map encode := getD_map (List.map encode) rows (index origin) []
    rw [replayRowChoices, followRows]
    change _ = (match ((rows.map (List.map encode)).getD (index origin) [])[pos]? with
      | none => none
      | some edge => followRows (rows.map (List.map encode)) edge.fst slots)
    rw [mapped, List.getElem?_map]
    cases (rows.getD (index origin) [])[pos]? with
    | none => rfl
    | some edge =>
      simp only [Option.map_some, Option.map_map]
      exact ih edge.target

private theorem labelled_end_of_indexed_follow
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (located : ∀ p, vertices[index p]? = some p)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (reflects : ∀ a b, sameReading a b = true ↔ a = b)
    (actions : List A) (origin : PProd S S) (slots : List Nat) (last : Nat)
    (followed : followRows (archiveIndexedGraph vertices index step cost sameReading actions)
      (index origin) slots = some last) :
    ∃ replay, replayRowChoices (archiveLabelledRows vertices step cost sameReading actions)
        index origin slots = some replay ∧
      index replay.finalPair = last ∧
      archiveWeightedWalk step cost replay.archive origin replay.finalPair replay.gap := by
  have endpoint := replayRowChoices_endpoint (archiveLabelledRows vertices step cost sameReading actions)
    index origin slots
  rw [archiveLabelledRows_erase, followed] at endpoint
  obtain ⟨replay, decoded, reached⟩ := Option.map_eq_some_iff.mp endpoint
  exact ⟨replay, decoded, reached, (replayRowChoices_sound vertices index located step cost
    sameReading reflects actions origin slots replay decoded).2⟩

private theorem followRows_archive_reaches
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (located : ∀ p, vertices[index p]? = some p)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (reflects : ∀ a b, sameReading a b = true ↔ a = b)
    (actions : List A) (origin target : PProd S S) (slots : List Nat)
    (goes : followRows (archiveIndexedGraph vertices index step cost sameReading actions)
      (index origin) slots = some (index target)) : ArchiveReaches step cost origin target := by
  obtain ⟨replay, _, arrives, walked⟩ := labelled_end_of_indexed_follow vertices index located
    step cost sameReading reflects actions origin slots (index target) goes
  have identifies : replay.finalPair = target := Option.some.inj (by
    rw [← located replay.finalPair, arrives, located target])
  exact ⟨replay.archive, replay.gap, identifies ▸ walked⟩


private theorem growingTrace_offDiagonal
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (located : ∀ p, vertices[index p]? = some p)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (reflects : ∀ a b, sameReading a b = true ↔ a = b)
    (actions : List A) (origin : PProd S S) (slots path : List Nat) (weight : Int) (k : Nat)
    (paid : indexedChoicesGap (archiveIndexedGraph vertices index step cost sameReading actions)
      (index origin) slots = some weight)
    (traced : traceRows (archiveIndexedGraph vertices index step cost sameReading actions)
      (index origin) slots = some path)
    (growth : upperAt (archiveIndexedGraph vertices index step cost sameReading actions)
      k (index origin) < weight) :
    ∀ i ≤ k, ∀ j, path[i]? = some j → ∃ p, index p = j ∧ p.fst ≠ p.snd := by
  let graph := archiveIndexedGraph vertices index step cost sameReading actions
  let rows := archiveLabelledRows vertices step cost sameReading actions
  intro i bound j present
  have length : k < slots.length := by
    apply Nat.lt_of_not_ge
    intro short
    exact (Int.not_le.mpr growth) (indexedChoiceWeight_le graph slots (index origin) k short weight paid)
  have before := ((traceRows_spec graph slots (index origin) path traced).2 i
    (Nat.le_trans bound (Nat.le_of_lt length))).trans present
  have decomposition : indexedChoicesGap graph (index origin) (slots.take i ++ slots.drop i) = some weight := by
    simpa only [List.take_append_drop] using paid
  obtain ⟨mid, front, back, firstEnds, frontWeight, backWeight, sum⟩ :=
    indexedChoiceWeight_split graph (index origin) (slots.take i) (slots.drop i) weight decomposition
  have midEq : mid = j := Option.some.inj (firstEnds.symm.trans before)
  subst mid
  have endpoint := replayRowChoices_endpoint rows index origin (slots.take i)
  dsimp only [rows] at endpoint
  rw [archiveLabelledRows_erase, before] at endpoint
  change (replayRowChoices rows index origin (slots.take i)).map _ = some j at endpoint
  cases used : replayRowChoices rows index origin (slots.take i) with
  | none => simp only [used, Option.map_none, reduceCtorEq] at endpoint
  | some first =>
    have indexEq : index first.finalPair = j :=
      Option.some.inj (by simpa only [used, Option.map_some] using endpoint)
    refine ⟨first.finalPair, indexEq, ?_⟩
    intro diagonal
    have decoded := replayRowChoices_indexed rows index first.finalPair (slots.drop i)
    dsimp only [rows] at decoded
    rw [archiveLabelledRows_erase, indexEq, backWeight] at decoded
    change (replayRowChoices rows index first.finalPair (slots.drop i)).map LabelledReplay.gap =
      some back at decoded
    cases rest : replayRowChoices rows index first.finalPair (slots.drop i) with
    | none => simp only [rest, Option.map_none, reduceCtorEq] at decoded
    | some continued =>
      have backEq : continued.gap = back := Option.some.inj
        (by simpa only [rest, Option.map_some] using decoded)
      have replay := (replayRowChoices_sound vertices index located step cost sameReading reflects
        actions first.finalPair (slots.drop i) continued rest).2
      have zero := (archive_weighted_walk_from_same_state step cost diagonal replay).2
      have backZero : back = 0 := backEq.symm.trans zero
      have frontEq : front = weight := by simpa only [backZero, Int.add_zero] using sum
      rw [frontEq] at frontWeight
      have short : (slots.take i).length ≤ k := by
        rw [List.length_take]
        exact Nat.le_trans (Nat.min_le_left _ _) bound
      exact (Int.not_le.mpr growth)
        (indexedChoiceWeight_le graph (slots.take i) (index origin) k short weight frontWeight)

private def offDiagonalRow (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (row : Nat) : Bool :=
  match vertices[row]? with
  | none => false
  | some pair => index ⟨pair.fst, pair.fst⟩ != row

/-- The reachable indexed pairs at which the two replays have distinct states. -/
def reachableOffDiagonalRows (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (graph : IndexedGraph) (origin : PProd S S) : List Nat :=
  (reachableIndices graph [index origin]).filter (offDiagonalRow vertices index)

private theorem reachableOffDiagonalRows_mem
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (located : ∀ p, vertices[index p]? = some p)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (reflects : ∀ a b, sameReading a b = true ↔ a = b)
    (actions : List A) (complete : ∀ a, ∃ i, archiveStartAt actions i = some a)
    (origin target : PProd S S) (reached : ArchiveReaches step cost origin target)
    (different : target.fst ≠ target.snd) :
    index target ∈ reachableOffDiagonalRows vertices index
      (archiveIndexedGraph vertices index step cost sameReading actions) origin := by
  have persisted := (archiveReachableIndices_iff vertices index located step cost
    sameReading actions reflects complete [origin] (index target)).mpr
    ⟨origin, by simp, target, reached, rfl⟩
  refine List.mem_filter.mpr ⟨persisted, ?_⟩
  change offDiagonalRow vertices index (index target) = true
  unfold offDiagonalRow
  rw [located target]
  apply bne_iff_ne.mpr
  intro same
  have equal : (⟨target.fst, target.fst⟩ : PProd S S) = target := Option.some.inj (by
    rw [← located _, same, located target])
  exact different (congrArg PProd.snd equal)

private theorem eraseRowDuplicates_nodup (rows : List Nat) : rows.eraseDups.Nodup := by
  have loop (pending done : List Nat) (unique : done.Nodup) :
      (List.eraseDupsBy.loop (fun a b : Nat => a == b) pending done).Nodup := by
    induction pending generalizing done with
    | nil =>
      change done.reverse.Nodup
      simpa only [List.Nodup, List.pairwise_reverse, ne_comm] using unique
    | cons row pending ih =>
      rw [List.eraseDupsBy.loop]
      cases already : done.any (fun b => row == b) with
      | true => exact ih done unique
      | false =>
        refine ih (row :: done) (List.nodup_cons.mpr ⟨?_, unique⟩)
        intro present
        have found : done.any (fun b => row == b) = true :=
          List.any_eq_true.mpr ⟨row, present, beq_iff_eq.mpr rfl⟩
        rw [already] at found
        cases found
  exact loop rows [] List.nodup_nil

private theorem grow_nodup (next : Nat → List Nat) (pool pending : List Nat) :
    (grow next pool pending).Nodup := by
  fun_induction grow next pool pending with
  | case1 pool pending none => exact eraseRowDuplicates_nodup _
  | case2 pool pending v some ih => exact ih

private theorem reachableIndices_nodup (graph : IndexedGraph) (seeds : List Nat) :
    (reachableIndices graph seeds).Nodup := by
  rw [reachableIndices_eq_grow]
  exact grow_nodup _ _ _

theorem reachableOffDiagonalRows_nodup (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (graph : IndexedGraph) (origin : PProd S S) :
    (reachableOffDiagonalRows vertices index graph origin).Nodup :=
  List.filter_sublist.nodup (reachableIndices_nodup graph [index origin])

theorem reachableOffDiagonalRows_iff
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (located : ∀ p, vertices[index p]? = some p)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (reflects : ∀ a b, sameReading a b = true ↔ a = b)
    (actions : List A) (complete : ∀ a, ∃ i, archiveStartAt actions i = some a)
    (origin : PProd S S) (row : Nat) :
    row ∈ reachableOffDiagonalRows vertices index
      (archiveIndexedGraph vertices index step cost sameReading actions) origin ↔
      ∃ target, index target = row ∧ target.fst ≠ target.snd ∧ ArchiveReaches step cost origin target := by
  constructor
  · intro appears
    obtain ⟨present, separate⟩ := List.mem_filter.mp appears
    obtain ⟨root, seed, target, walk, address⟩ :=
      (archiveReachableIndices_iff vertices index located step cost sameReading actions
        reflects complete [origin] row).mp present
    have sameRoot : root = origin := List.mem_singleton.mp seed
    refine ⟨target, address, ?_, sameRoot ▸ walk⟩
    intro diagonal
    have id : (⟨target.fst, target.fst⟩ : PProd S S) = target := by
      rcases target with ⟨x,y⟩
      cases diagonal
      rfl
    have sameAddress : index ⟨target.fst, target.fst⟩ = index target := congrArg index id
    change offDiagonalRow vertices index row = true at separate
    unfold offDiagonalRow at separate
    rw [← address, located target] at separate
    change (index ⟨target.fst, target.fst⟩ != index target) = true at separate
    simp only [sameAddress, bne_self_eq_false, reduceCtorEq] at separate
  · intro ⟨target, address, different, walked⟩
    exact address ▸ reachableOffDiagonalRows_mem vertices index located step cost sameReading
      reflects actions complete origin target walked different


private theorem archiveReachable_trans
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    {root mid target : PProd S S}
    (first : ArchiveReaches step cost root mid) (second : ArchiveReaches step cost mid target) :
    ArchiveReaches step cost root target := by
  obtain ⟨record, gap, walk⟩ := second
  exact archiveReaches_follow step cost first walk

private theorem offDiagonalFromStart_in_pool
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (located : ∀ p, vertices[index p]? = some p)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (actions : List A)
    (reflects : ∀ a b, sameReading a b = true ↔ a = b)
    (complete : ∀ a, ∃ i, archiveStartAt actions i = some a)
    (starts : List S) (root : PProd S S) (member : root ∈ orderedStarts starts)
    (target : PProd S S) (reach : ArchiveReaches step cost root target)
    (offDiagonal : target.fst ≠ target.snd) :
    let graph := archiveIndexedGraph vertices index step cost sameReading actions
    let reachable := reachableIndices graph ((orderedStarts starts).map index)
    index target ∈ reachable.filter (offDiagonalRow vertices index) := by
  dsimp only
  have present := (archiveReachableIndices_iff vertices index located step cost sameReading actions
    reflects complete (orderedStarts starts) (index target)).mpr ⟨root, member, target, reach, rfl⟩
  have localRow := reachableOffDiagonalRows_mem vertices index located step cost sameReading
    reflects actions complete root target reach offDiagonal
  exact List.mem_filter.mpr ⟨present, (List.mem_filter.mp localRow).2⟩

private theorem offDiagonalSeed_count_le_pool
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (located : ∀ p, vertices[index p]? = some p)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (actions : List A)
    (reflects : ∀ a b, sameReading a b = true ↔ a = b)
    (complete : ∀ a, ∃ i, archiveStartAt actions i = some a)
    (starts : List S) (root : PProd S S) (member : root ∈ orderedStarts starts) :
    let graph := archiveIndexedGraph vertices index step cost sameReading actions
    let reachable := reachableIndices graph ((orderedStarts starts).map index)
    (reachableOffDiagonalRows vertices index graph root).length ≤
      (reachable.filter (offDiagonalRow vertices index)).length := by
  dsimp only
  apply (reachableOffDiagonalRows_nodup ..).length_le_of_subset
  intro row included
  obtain ⟨target, address, different, arrived⟩ :=
    (reachableOffDiagonalRows_iff vertices index located step cost sameReading
      reflects actions complete root row).mp included
  exact address ▸ offDiagonalFromStart_in_pool vertices index located step cost sameReading
    actions reflects complete starts root member target arrived different

private theorem growingTrace_has_nonzero_return
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (located : ∀ p, vertices[index p]? = some p)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (reflects : ∀ a b, sameReading a b = true ↔ a = b)
    (actions : List A) (origin : PProd S S) (k : Nat) (pool : List Nat)
    (small : pool.length ≤ k)
    (covers : ∀ p, ArchiveReaches step cost origin p → p.fst ≠ p.snd → index p ∈ pool) :
    let graph := archiveIndexedGraph vertices index step cost sameReading actions
    upperAt graph k (index origin) < upperAt graph (k + 1) (index origin) →
    ∃ slots i j atLoop loopWeight,
      backtrackUpper graph (indexedHistory graph (k + 1)) (index origin) = some slots ∧
      firstRowsReturn graph (index origin) slots = some (i, j) ∧ j ≤ k ∧
      followRows graph (index origin) (slots.take i) = some atLoop ∧
      followRows graph atLoop ((slots.drop i).take (j - i)) = some atLoop ∧
      indexedChoicesGap graph atLoop ((slots.drop i).take (j - i)) = some loopWeight ∧
      upperAt graph (k + 1) (index origin) - upperAt graph k (index origin) ≤ loopWeight := by
  let graph := archiveIndexedGraph vertices index step cost sameReading actions
  let weight := upperAt graph (k + 1) (index origin)
  dsimp only
  intro grew
  obtain ⟨slots, recovered, within, paid, _⟩ := backtrackUpper_attains graph (k + 1) (index origin)
  obtain ⟨path, traced⟩ := traceRows_exists_of_weight graph (index origin) slots weight paid
  have length : slots.length = k + 1 := by
    have exceeded : k < slots.length := Nat.lt_of_not_ge (fun smaller =>
      (Int.not_le.mpr grew) (indexedChoiceWeight_le graph slots (index origin) k smaller weight paid))
    omega
  have covered : path.take (k + 1) ⊆ pool := by
    intro row fromTrace
    obtain ⟨n, h⟩ := List.mem_iff_getElem?.mp fromTrace
    have withinTrace : n < k + 1 := by
      by_cases short : n < k + 1
      · exact short
      · simp only [List.getElem?_take, short, ite_false, reduceCtorEq] at h
    rw [List.getElem?_take_of_lt withinTrace] at h
    obtain ⟨p, hp, different⟩ := growingTrace_offDiagonal vertices index located step cost sameReading
      reflects actions origin slots path weight k paid traced grew n (Nat.le_of_lt_succ withinTrace) row h
    have following := ((traceRows_spec graph slots (index origin) path traced).2 n (by omega)).trans h
    have reached := followRows_archive_reaches vertices index located step cost sameReading
      reflects actions origin p (slots.take n) (hp.symm ▸ following)
    exact hp ▸ covers p reached different
  obtain ⟨i, j, repeatAt, _, soon⟩ :=
    firstReturn_before_exiting_pool graph (index origin) k slots path pool traced length small covered
  have returned : firstRowsReturn graph (index origin) slots = some (i, j) := by
    simp only [firstRowsReturn, traced, Option.bind_some, repeatAt]
  obtain ⟨atLoop, loopWeight, before, around, loopPaid, nonzero⟩ :=
    firstRowsReturn_charge_ge_growth graph (index origin) slots i j returned k within weight paid
  exact ⟨slots, i, j, atLoop, loopWeight, recovered, returned, soon, before, around, loopPaid, nonzero⟩

private theorem rotate_closed_rows (graph : IndexedGraph) (cycle : List Nat)
    (origin entry offset : Nat) (weight : Int)
    (atEntry : followRows graph origin (cycle.take offset) = some entry)
    (closed : followRows graph origin cycle = some origin)
    (paid : indexedChoicesGap graph origin cycle = some weight) :
    followRows graph entry (cycle.drop offset ++ cycle.take offset) = some entry ∧
    indexedChoicesGap graph entry (cycle.drop offset ++ cycle.take offset) = some weight := by
  let first := cycle.take offset
  let later := cycle.drop offset
  have aligned : first ++ later = cycle := List.take_append_drop _ _
  have cost : indexedChoicesGap graph origin (first ++ later) = some weight :=
    aligned ▸ paid
  obtain ⟨mid, a, b, before, left, right, sum⟩ :=
    indexedChoiceWeight_split graph origin first later weight cost
  have eq : mid = entry := Option.some.inj (before.symm.trans atEntry)
  subst mid
  have back : followRows graph entry later = some origin := by
    have joined : followRows graph origin (first ++ later) = some origin := aligned ▸ closed
    rw [followRows_append, before] at joined
    exact joined
  constructor
  · rw [followRows_append, back]
    exact atEntry
  · have charge := indexedChoiceWeight_append graph entry origin later first back b a right left
    simpa only [Int.add_comm b a, sum] using charge

private theorem enqueue_valid (valid : RowDiscovery → Prop) (search : RowSearch)
    (discovery : RowDiscovery) (haveQueue : ∀ p ∈ search.queue, valid p) (haveNew : valid discovery) :
    ∀ p ∈ (search.enqueue discovery).queue, valid p := by
  intro p contains
  unfold RowSearch.enqueue at contains
  split at contains
  · exact haveQueue p contains
  · exact (Array.mem_push.mp contains).elim (haveQueue p) (fun same => same.symm ▸ haveNew)

private theorem fold_valid {T : Type u} (step : RowSearch → T → RowSearch)
    (valid : RowDiscovery → Prop) (entries : List T) (before : RowSearch)
    (h : ∀ i ∈ entries, ∀ search : RowSearch, (∀ p ∈ search.queue, valid p) →
      ∀ p ∈ (step search i).queue, valid p)
    (known : ∀ p ∈ before.queue, valid p) :
    ∀ p ∈ (entries.foldl step before).queue, valid p := by
  induction entries generalizing before with
  | nil => exact known
  | cons item rest ih =>
    exact ih (step before item) (fun i seen => h i (List.mem_cons_of_mem item seen))
      (h item List.mem_cons_self before known)

private def RowDiscovery.Valid {S : Type u} (graph : IndexedGraph) (index : PProd S S → Nat)
    (starts : List S) (p : RowDiscovery) : Prop :=
  ∃ x y, starts[p.seed.1]? = some x ∧ starts[p.seed.2]? = some y ∧
    followRows graph (index ⟨x,y⟩) p.reversedSlots.reverse = some p.vertex

private theorem extend_valid {S : Type u} (graph : IndexedGraph) (index : PProd S S → Nat)
    (starts : List S) (search : RowSearch) (parent : RowDiscovery)
    (parentValid : parent.Valid graph index starts)
    (known : ∀ p ∈ search.queue, p.Valid graph index starts) :
    ∀ p ∈ (search.extend parent (graph.getD parent.vertex [])).queue, p.Valid graph index starts := by
  apply fold_valid _ _ _ _ _ known
  rintro ⟨edge, slot⟩ belongs earlier discover
  obtain ⟨x, y, hx, hy, arrived⟩ := parentValid
  obtain ⟨_, within, found⟩ := List.mem_zipIdx belongs
  simp only [Nat.zero_add, Nat.sub_zero] at within found
  have selected : (graph.getD parent.vertex [])[slot]? = some edge :=
    (List.getElem?_eq_getElem within).trans (congrArg some found.symm)
  apply enqueue_valid _ _ _ discover
  refine ⟨x, y, hx, hy, ?_⟩
  change followRows graph (index ⟨x, y⟩) (slot :: parent.reversedSlots).reverse = some edge.fst
  simp only [List.reverse_cons, followRows_append, arrived, Option.bind_some, followRows, selected]

private theorem explore_valid {S : Type u} (graph : IndexedGraph) (index : PProd S S → Nat)
    (starts : List S) (fuel next : Nat) (search : RowSearch)
    (known : ∀ p ∈ search.queue, p.Valid graph index starts) :
    ∀ p ∈ (RowSearch.explore graph fuel next search).queue, p.Valid graph index starts := by
  induction fuel generalizing next search with
  | zero => exact known
  | succ n ih =>
    unfold RowSearch.explore
    cases there : search.queue[next]? with
    | none => exact known
    | some parent =>
      exact ih _ _ (extend_valid graph index starts search parent
        (known parent (Array.mem_of_getElem? there)) known)

private theorem discoverRows_valid {S : Type u} (graph : IndexedGraph)
    (index : PProd S S → Nat) (starts : List S) :
    ∀ p ∈ discoverRows graph index starts, p.Valid graph index starts := by
  unfold discoverRows
  apply explore_valid
  refine fold_valid _ (RowDiscovery.Valid graph index starts) _ _ ?_ (by simp)
  rintro ⟨left, i⟩ leftListed current havePaths
  refine fold_valid _ (RowDiscovery.Valid graph index starts) _ _ ?_ havePaths
  rintro ⟨right, j⟩ rightListed next known
  apply enqueue_valid _ _ _ known
  obtain ⟨_, iFits, hi⟩ := List.mem_zipIdx leftListed
  obtain ⟨_, jFits, hj⟩ := List.mem_zipIdx rightListed
  simp only [Nat.zero_add, Nat.sub_zero] at iFits jFits hi hj
  exact ⟨left, right, (List.getElem?_eq_getElem iFits).trans (congrArg some hi.symm),
    (List.getElem?_eq_getElem jFits).trans (congrArg some hj.symm), rfl⟩

private def RowSearch.queued (search : RowSearch) : List Nat :=
  search.queue.toList.map RowDiscovery.vertex

private def RowSearch.consistent (search : RowSearch) : Prop :=
  search.queued.Nodup ∧
    ∀ vertex, search.seen[vertex]? = some true ↔ vertex ∈ search.queued

private theorem enqueue_preserves_queue (search : RowSearch) (p : RowDiscovery) :
    search.queued.Sublist (search.enqueue p).queued := by
  unfold RowSearch.enqueue
  split
  · exact List.Sublist.refl _
  · change search.queued.Sublist ((search.queue.push p).toList.map RowDiscovery.vertex)
    rw [Array.toList_push, List.map_append]
    exact List.sublist_append_left _ _

private theorem enqueue_consistent (search : RowSearch) (p : RowDiscovery)
    (good : search.consistent) : (search.enqueue p).consistent := by
  unfold RowSearch.enqueue
  split
  · exact good
  next unseen =>
    have missing : search.seen[p.vertex]? = some false := by
      rw [Array.getD_eq_getD_getElem?] at unseen
      cases value : search.seen[p.vertex]? with
      | none => simp only [value, Option.getD_none, not_true_eq_false] at unseen
      | some b =>
        cases b with
        | false => rfl
        | true => simp only [value, Option.getD_some, not_true_eq_false] at unseen
    have within : p.vertex < search.seen.size := (Array.getElem?_eq_some_iff.mp missing).1
    have newVertex : p.vertex ∉ search.queued := by
      intro listed
      have marked := (good.2 p.vertex).mpr listed
      rw [missing] at marked
      contradiction
    unfold RowSearch.consistent RowSearch.queued
    simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil]
    constructor
    · rw [List.nodup_append]
      refine ⟨good.1, by simp, ?_⟩
      intro a hp b hb same
      exact newVertex ((same.trans (List.mem_singleton.mp hb)) ▸ hp)
    · intro v
      rw [Array.getElem?_setIfInBounds]
      by_cases h : p.vertex = v
      · subst v
        simp [within]
      · simp only [h, ite_false, List.mem_append, List.mem_singleton, Ne.symm h, or_false]
        exact good.2 v

private theorem enqueue_size (search : RowSearch) (p : RowDiscovery) :
    (search.enqueue p).seen.size = search.seen.size := by
  unfold RowSearch.enqueue
  split
  · rfl
  · exact Array.size_setIfInBounds

private theorem enqueue_contains (search : RowSearch) (p : RowDiscovery)
    (good : search.consistent) (fits : p.vertex < search.seen.size) :
    p.vertex ∈ (search.enqueue p).queued := by
  unfold RowSearch.enqueue
  by_cases present : search.seen.getD p.vertex true = true
  · rw [ite_eq_left present]
    apply (good.2 p.vertex).mp
    obtain ⟨bit, picked⟩ : ∃ bit, search.seen[p.vertex]? = some bit :=
      ⟨search.seen[p.vertex], Array.getElem?_eq_some_iff.mpr ⟨fits, rfl⟩⟩
    rw [Array.getD_eq_getD_getElem?, picked, Option.getD_some] at present
    cases bit
    · contradiction
    · exact picked
  · rw [ite_eq_right present]
    unfold RowSearch.queued
    simp

private def RowSearch.expanded (graph : IndexedGraph) (search : RowSearch) (front : Nat) : Prop :=
    ∀ position < front, ∀ p, search.queue[position]? = some p →
      ∀ e ∈ graph.getD p.vertex [], e.fst < search.seen.size → e.fst ∈ search.queued

private def RowSearch.Extends (old next : RowSearch) : Prop :=
  next.seen.size = old.seen.size ∧
  old.queued ⊆ next.queued ∧
  ∀ (i : Nat) (p : RowDiscovery), old.queue[i]? = some p → next.queue[i]? = some p

private theorem RowSearch.Extends.refl (search : RowSearch) : search.Extends search :=
  ⟨rfl, fun _ h => h, fun _ _ h => h⟩

private theorem RowSearch.Extends.trans {a b c : RowSearch} (ab : a.Extends b) (bc : b.Extends c) :
    a.Extends c :=
  ⟨bc.1.trans ab.1, fun _ h => bc.2.1 (ab.2.1 h), fun i p h => bc.2.2 i p (ab.2.2 i p h)⟩

private theorem enqueue_extends (search : RowSearch) (p : RowDiscovery) :
    search.Extends (search.enqueue p) := by
  refine ⟨enqueue_size search p, (enqueue_preserves_queue search p).subset, ?_⟩
  intro i v found
  unfold RowSearch.enqueue
  split
  · exact found
  · change (search.queue.push p)[i]? = some v
    have within : i < search.queue.size := (Array.getElem?_eq_some_iff.mp found).1
    rw [Array.getElem?_push, ite_eq_right (Nat.ne_of_lt within), found]

private theorem fold_enqueue_spec {T : Type u} (build : T → RowDiscovery)
    (entries : List T) (initial : RowSearch) (consistent : initial.consistent) :
    let final := entries.foldl (fun s e => s.enqueue (build e)) initial
    initial.Extends final ∧ final.consistent ∧
      ∀ e ∈ entries, (build e).vertex < initial.seen.size → (build e).vertex ∈ final.queued := by
  induction entries generalizing initial with
  | nil => exact ⟨RowSearch.Extends.refl initial, consistent, fun _ h => (List.not_mem_nil h).elim⟩
  | cons head rest ih =>
    let after := initial.enqueue (build head)
    have first := enqueue_extends initial (build head)
    obtain ⟨more, good, added⟩ := ih after (enqueue_consistent initial (build head) consistent)
    refine ⟨first.trans more, good, ?_⟩
    intro e member fits
    rcases List.mem_cons.mp member with same | rest
    · subst e
      exact more.2.1 (enqueue_contains initial (build head) consistent fits)
    · exact added e rest (first.1.symm ▸ fits)

private theorem search_queue_size_le (search : RowSearch) (good : search.consistent) :
    search.queue.size ≤ search.seen.size := by
  have fits : search.queued ⊆ List.range search.seen.size := by
    intro i present
    exact List.mem_range.mpr (Array.getElem?_eq_some_iff.mp ((good.2 i).mpr present)).1
  simpa [RowSearch.queued] using (good.1.length_le_of_subset fits)

private theorem extend_spec (search : RowSearch) (parent : RowDiscovery)
    (row : List (PProd Nat Int)) (good : search.consistent) :
    let after := search.extend parent row
    search.Extends after ∧ after.consistent ∧
      ∀ e ∈ row, e.fst < search.seen.size → e.fst ∈ after.queued := by
  let build := fun (entry : PProd Nat Int × Nat) =>
    RowDiscovery.mk entry.1.fst parent.seed (entry.2 :: parent.reversedSlots)
  obtain ⟨kept, consistent, added⟩ := fold_enqueue_spec build row.zipIdx search good
  refine ⟨kept, consistent, ?_⟩
  intro e included fits
  obtain ⟨slot, found⟩ := List.mem_iff_getElem?.mp included
  have zipped : row.zipIdx[slot]? = some (e, slot) := by
    simp only [List.getElem?_zipIdx, found, Option.map_some, Nat.zero_add]
  exact added _ (List.mem_of_getElem? zipped) fits

private theorem expanded_succ (graph : IndexedGraph) (search : RowSearch) (front : Nat)
    (parent : RowDiscovery) (chosen : search.queue[front]? = some parent)
    (expanded : search.expanded graph front) (good : search.consistent) :
    (search.extend parent (graph.getD parent.vertex [])).expanded graph (front + 1) := by
  obtain ⟨kept, _, added⟩ := extend_spec search parent (graph.getD parent.vertex []) good
  have frontFits : front < search.queue.size := (Array.getElem?_eq_some_iff.mp chosen).1
  intro i earlier p found e isEdge fits
  by_cases same : i = front
  · subst i
    have eq := Option.some.inj ((kept.2.2 front parent chosen).symm.trans found)
    subst p
    exact added e isEdge (kept.1 ▸ fits)
  · have earlierFront : i < front := by omega
    have within : i < search.queue.size := Nat.lt_trans earlierFront frontFits
    have old : search.queue[i]? = some search.queue[i] := Array.getElem?_eq_getElem within
    have eq := Option.some.inj ((kept.2.2 i _ old).symm.trans found)
    subst p
    exact kept.2.1 (expanded i earlierFront _ old e isEdge (kept.1 ▸ fits))

private theorem explore_complete (graph : IndexedGraph) (fuel front : Nat) (search : RowSearch)
    (good : search.consistent) (earlier : search.expanded graph front)
    (bounded : search.seen.size ≤ front + fuel) :
    let final := RowSearch.explore graph fuel front search
    search.Extends final ∧ final.consistent ∧ final.expanded graph final.queue.size := by
  induction fuel generalizing front search with
  | zero =>
    change search.Extends search ∧ search.consistent ∧ search.expanded graph search.queue.size
    refine ⟨RowSearch.Extends.refl _, good, ?_⟩
    intro i listed
    have fits := search_queue_size_le search good
    exact earlier i (by omega)
  | succ rest ih =>
    unfold RowSearch.explore
    cases picked : search.queue[front]? with
    | none =>
      have exhausted := Array.getElem?_eq_none_iff.mp picked
      refine ⟨RowSearch.Extends.refl _, good, ?_⟩
      intro i listed
      exact earlier i (Nat.lt_of_lt_of_le listed exhausted)
    | some parent =>
      let next := search.extend parent (graph.getD parent.vertex [])
      have advanced := expanded_succ graph search front parent picked earlier good
      obtain ⟨kept, consistent, _⟩ := extend_spec search parent (graph.getD parent.vertex []) good
      have sized : next.seen.size = search.seen.size := kept.1
      have nextBound : next.seen.size ≤ front.succ + rest := by
        omega
      obtain ⟨finish, valid, expanded⟩ := ih front.succ next consistent advanced nextBound
      exact ⟨kept.trans finish, valid, expanded⟩

private theorem seed_fold_spec {S : Type u} (index : PProd S S → Nat) (positions outer : List (S × Nat))
    (search : RowSearch) (good : search.consistent) :
    let final := outer.foldl (fun state (x, i) => positions.foldl (fun before (y, j) =>
      before.enqueue ⟨index ⟨x, y⟩, (i, j), []⟩) state) search
    search.Extends final ∧ final.consistent ∧
      ∀ x ∈ outer, ∀ y ∈ positions, index ⟨x.1, y.1⟩ < search.seen.size →
        index ⟨x.1, y.1⟩ ∈ final.queued := by
  induction outer generalizing search with
  | nil =>
    exact ⟨RowSearch.Extends.refl _, good, fun _ missing => (List.not_mem_nil missing).elim⟩
  | cons first rest ih =>
    let build := fun (y : S × Nat) => RowDiscovery.mk (index ⟨first.1, y.1⟩) (first.2, y.2) []
    let after := positions.foldl (fun s y => s.enqueue (build y)) search
    obtain ⟨old, consistent, added⟩ := fold_enqueue_spec build positions search good
    obtain ⟨later, finalGood, tailAdded⟩ := ih after consistent
    rcases first with ⟨x, i⟩
    refine ⟨old.trans later, finalGood, ?_⟩
    intro l inOuter r inRight fits
    rcases List.mem_cons.mp inOuter with same | others
    · subst l
      exact later.2.1 (added r inRight fits)
    · exact tailAdded l others r inRight (old.1.symm ▸ fits)

private theorem discoverRows_bounded {S : Type u} (graph : IndexedGraph)
    (index : PProd S S → Nat) (starts : List S) :
    let queue := discoverRows graph index starts
    (queue.toList.map RowDiscovery.vertex).Nodup ∧
    (∀ row ∈ queue.toList.map RowDiscovery.vertex, row < graph.size) ∧
    (∀ x ∈ starts, ∀ y ∈ starts, index ⟨x,y⟩ < graph.size →
      index ⟨x,y⟩ ∈ queue.toList.map RowDiscovery.vertex) ∧
    ∀ p ∈ queue, ∀ e ∈ graph.getD p.vertex [], e.fst < graph.size →
      e.fst ∈ queue.toList.map RowDiscovery.vertex := by
  let initial : RowSearch := ⟨Array.replicate graph.size false, #[]⟩
  have startGood : initial.consistent := by
    unfold RowSearch.consistent RowSearch.queued
    refine ⟨List.nodup_nil, ?_⟩
    intro v
    simp only [initial, List.map_nil, List.not_mem_nil, iff_false]
    intro found
    obtain ⟨fits, bit⟩ := Array.getElem?_eq_some_iff.mp found
    simp at bit
  let positions := starts.zipIdx
  let seeds := positions.foldl (fun search (left, i) =>
    positions.foldl (fun state (right, j) => state.enqueue ⟨index ⟨left, right⟩, (i, j), []⟩) search)
    initial
  obtain ⟨kept, good, seedInQueue⟩ := seed_fold_spec index positions positions initial startGood
  have sizes : seeds.seen.size = graph.size := by simpa [initial] using kept.1
  have fits : seeds.seen.size ≤ 0 + graph.size := by simp [sizes]
  obtain ⟨extended, unique, all⟩ := explore_complete graph graph.size 0 seeds good
    (fun i tiny => (Nat.not_lt_zero i tiny).elim) fits
  have finalSize := extended.1.trans sizes
  refine ⟨unique.1, ?_, ?_, ?_⟩
  · intro row member
    rw [← finalSize]
    exact (Array.getElem?_eq_some_iff.mp ((unique.2 row).mpr member)).1
  · intro x left y right indexed
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp left
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp right
    have posI : positions[i]? = some (x, i) := by simp [positions, List.getElem?_zipIdx, hi]
    have posJ : positions[j]? = some (y, j) := by simp [positions, List.getElem?_zipIdx, hj]
    exact extended.2.1 (seedInQueue (x,i) (List.mem_of_getElem? posI)
      (y,j) (List.mem_of_getElem? posJ) (by simpa [initial] using indexed))
  · intro parent inQueue e member withinGraph
    obtain ⟨i, within, selected⟩ := Array.mem_iff_getElem.mp inQueue
    exact all i within parent ((Array.getElem?_eq_getElem within).trans (congrArg some selected)) e member
      (finalSize.symm ▸ withinGraph)

private theorem discoverRows_complete {S : Type u} (graph : IndexedGraph)
    (index : PProd S S → Nat) (starts : List S)
    (indexed : ∀ p, index p < graph.size)
    (wellFormed : ∀ v e, e ∈ graph.getD v [] → e.fst < graph.size) :
    let queue := discoverRows graph index starts
    (queue.toList.map RowDiscovery.vertex).Nodup ∧
    (∀ x ∈ starts, ∀ y ∈ starts, index ⟨x,y⟩ ∈ queue.toList.map RowDiscovery.vertex) ∧
    ∀ p ∈ queue, ∀ e ∈ graph.getD p.vertex [], e.fst ∈ queue.toList.map RowDiscovery.vertex := by
  obtain ⟨unique, _, seeded, closed⟩ := discoverRows_bounded graph index starts
  exact ⟨unique, fun x hx y hy => seeded x hx y hy (indexed ⟨x,y⟩),
    fun p hp e he => closed p hp e he (wellFormed p.vertex e he)⟩

private theorem archiveGraph_targets_bounded
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (located : ∀ p, vertices[index p]? = some p)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (actions : List A) :
    let graph := archiveIndexedGraph vertices index step cost sameReading actions
    (∀ p, index p < graph.size) ∧
    ∀ i e, e ∈ graph.getD i [] → e.fst < graph.size := by
  let graph := archiveIndexedGraph vertices index step cost sameReading actions
  have size : graph.size = vertices.size := by simp [graph, archiveIndexedGraph, encodeRows]
  have indexed (p : PProd S S) : index p < graph.size := by
    rw [size]
    exact (Array.getElem?_eq_some_iff.mp (located p)).1
  refine ⟨indexed, ?_⟩
  intro i e appears
  dsimp only [graph, archiveIndexedGraph, encodeRows] at appears
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map] at appears
  cases chosen : vertices[i]? with
  | none => simp only [chosen, Option.map_none, Option.getD_none, List.not_mem_nil] at appears
  | some p =>
    simp only [chosen, Option.map_some, Option.getD_some] at appears
    obtain ⟨edge, _, rfl⟩ := List.mem_map.mp appears
    exact indexed edge.fst

private theorem discovery_covers_archives
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (located : ∀ p, vertices[index p]? = some p)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (reflects : ∀ a b, sameReading a b = true ↔ a = b)
    (actions : List A) (complete : ∀ a, ∃ i, archiveStartAt actions i = some a)
    (starts : List S) :
    let graph := archiveIndexedGraph vertices index step cost sameReading actions
    let queue := discoverRows graph index starts
    ∀ x ∈ starts, ∀ y ∈ starts, ∀ reached,
      ArchiveReaches step cost ⟨x,y⟩ reached → ∃ node ∈ queue, node.vertex = index reached := by
  let graph := archiveIndexedGraph vertices index step cost sameReading actions
  let queue := discoverRows graph index starts
  let seen := queue.toList.map RowDiscovery.vertex
  obtain ⟨indexes, targets⟩ := archiveGraph_targets_bounded vertices index located step cost sameReading actions
  obtain ⟨_, initial, closed⟩ := discoverRows_complete graph index starts indexes targets
  have walkClosed (record : List (PProd A R)) (p q : PProd S S) (gap : Int)
      (began : index p ∈ seen) (walk : archiveWeightedWalk step cost record p q gap) :
      index q ∈ seen := by
    induction record generalizing p gap with
    | nil =>
      rw [← (empty_endpoints step cost walk).1]
      exact began
    | cons entry rest ih =>
      obtain ⟨next, firstGap, restGap, edge, tail, _⟩ :=
        split_weighted_archive_walk step cost (front := [entry]) (back := rest) walk
      obtain ⟨address, addressed⟩ :=
        (archiveSynchronizedRow_correct_iff step cost sameReading reflects actions p next firstGap).mpr
          ⟨entry.fst, complete entry.fst, entry.snd, edge⟩
      rw [archiveStartAt_get] at addressed
      have row : (graph.getD (index p) []) =
          (archiveSynchronizedRow step cost sameReading actions p).map
            (fun e => ⟨index e.fst, e.snd⟩) := by
        dsimp only [graph, archiveIndexedGraph]
        rw [encodeRows_at vertices index _ p (located p), nativeEdges_eq]
      have there : (⟨index next, firstGap⟩ : PProd Nat Int) ∈ graph.getD (index p) [] := by
        rw [row]
        exact List.mem_map.mpr ⟨⟨next, firstGap⟩, List.mem_of_getElem? addressed, rfl⟩
      obtain ⟨node, inQueue, same⟩ := List.mem_map.mp began
      have : (⟨index next, firstGap⟩ : PProd Nat Int) ∈ graph.getD node.vertex [] := by
        rw [same]
        exact there
      exact ih next restGap (closed node (by simpa using inQueue) _ this) tail
  dsimp only
  intro x left y right reached reachable
  obtain ⟨record, gap, walk⟩ := reachable
  obtain ⟨node, inQueue, same⟩ := List.mem_map.mp
    (walkClosed record ⟨x,y⟩ reached gap (initial x left y right) walk)
  exact ⟨node, by simpa using inQueue, same⟩

private def swapPair (p : PProd S S) : PProd S S := ⟨p.snd, p.fst⟩

private theorem weightedWalk_swap
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    {word : List (PProd A R)} {p q : PProd S S} {gap : Int}
    (walk : archiveWeightedWalk step cost word p q gap) :
    archiveWeightedWalk step cost word (swapPair p) (swapPair q) (-gap) := by
  obtain ⟨left, right, hl, hr, eq⟩ := walk
  refine ⟨right, left, hr, hl, ?_⟩
  rw [← eq]
  exact (Int.neg_sub left right).symm

private theorem shortGap_swap
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    {p : PProd S S} {k : Nat} {gap : Int}
    (has : ShortGap step cost k p gap) :
    ShortGap step cost k (swapPair p) (-gap) := by
  obtain ⟨word, q, length, walk⟩ := has
  exact ⟨word, swapPair q, length, weightedWalk_swap step cost walk⟩

private theorem archiveIndexedBounds_swap
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (located : ∀ p, vertices[index p]? = some p)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (actions : List A)
    (reflects : ∀ a b, sameReading a b = true ↔ a = b)
    (complete : ∀ a, ∃ i, archiveStartAt actions i = some a)
    (k : Nat) (p : PProd S S) :
    ((indexedBounds (archiveIndexedGraph vertices index step cost sameReading actions) k).getD
      (index p) ⟨0, 0⟩).fst =
      -upperAt (archiveIndexedGraph vertices index step cost sameReading actions) k (index (swapPair p)) := by
  let graph := archiveIndexedGraph vertices index step cost sameReading actions
  let get := fun origin => (indexedBounds graph k).getD (index origin) ⟨0, 0⟩
  have tight origin := archiveIndexedBounds_tight vertices index located step cost sameReading actions
    reflects complete k origin
  change (get p).fst = -(get (swapPair p)).snd
  have toRight := shortGap_swap step cost (tight p).1
  have toLeft := shortGap_swap step cost (tight (swapPair p)).2.1
  have one : -(get p).fst ≤ (get (swapPair p)).snd := ((tight (swapPair p)).2.2 _ toRight).2
  have two : (get p).fst ≤ -(get (swapPair p)).snd := ((tight p).2.2 _ toLeft).1
  exact Int.le_antisymm two (by omega)

private theorem archiveReachable_swap
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (located : ∀ p, vertices[index p]? = some p)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (actions : List A)
    (reflects : ∀ a b, sameReading a b = true ↔ a = b)
    (complete : ∀ a, ∃ i, archiveStartAt actions i = some a)
    (starts : List S) (p : PProd S S)
    (seen : index p ∈ reachableIndices (archiveIndexedGraph vertices index step cost sameReading actions)
      ((orderedStarts starts).map index)) :
    index (swapPair p) ∈ reachableIndices (archiveIndexedGraph vertices index step cost sameReading actions)
      ((orderedStarts starts).map index) := by
  let roots := orderedStarts starts
  have know := archiveReachableIndices_iff vertices index located step cost sameReading actions
    reflects complete roots
  obtain ⟨seed, fromStarts, endPair, canReach, indexed⟩ := (know (index p)).mp seen
  have same : endPair = p := Option.some.inj (by rw [← located endPair, indexed, located p])
  subst endPair
  obtain ⟨record, gap, walked⟩ := canReach
  have both := (mem_orderedStarts starts seed).mp fromStarts
  exact (know (index (swapPair p))).mpr
    ⟨swapPair seed, (mem_orderedStarts starts (swapPair seed)).mpr ⟨both.2, both.1⟩,
      swapPair p, ⟨record, -gap, weightedWalk_swap step cost walked⟩, rfl⟩

private def indexedUpperStableOn (graph : IndexedGraph) (k : Nat) (reachable : List Nat) : Bool :=
  let previous := indexedBounds graph k
  let next := advance graph previous
  reachable.all (fun i => layerUpper previous i == layerUpper next i)

private theorem archiveIndexedUpperStableForStarts_iff
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (located : ∀ p, vertices[index p]? = some p)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (actions : List A)
    (reflects : ∀ a b, sameReading a b = true ↔ a = b)
    (complete : ∀ a, ∃ i, archiveStartAt actions i = some a)
    (k : Nat) (starts : List S) :
    let graph := archiveIndexedGraph vertices index step cost sameReading actions
    indexedUpperStableOn graph k (reachableIndices graph ((orderedStarts starts).map index)) = true ↔
      archiveIndexedStableForStarts vertices index step cost sameReading actions k starts = true := by
  let graph := archiveIndexedGraph vertices index step cost sameReading actions
  let roots := orderedStarts starts
  let reachable := reachableIndices graph (roots.map index)
  have compare : indexedUpperStableOn graph k reachable = true ↔
      ∀ i ∈ reachable, upperAt graph k i = upperAt graph k.succ i := by
    change (reachable.all fun i => layerUpper (indexedBounds graph k) i ==
      layerUpper (advance graph (indexedBounds graph k)) i) = true ↔ _
    rw [← indexedBounds_succ, List.all_eq_true]
    simp only [beq_iff_eq, layerUpper, upperAt]
  change indexedUpperStableOn graph k reachable = true ↔ indexedStableOn graph k reachable = true
  rw [compare, indexedStableOn_iff]
  have reach := archiveReachableIndices_iff vertices index located step cost sameReading actions reflects complete roots
  constructor
  · intro stable i hi
    obtain ⟨_, _, p, _, hp⟩ := (reach i).mp hi
    subst i
    have high := (stable (index p) hi).symm
    have swapped := archiveReachable_swap vertices index located step cost sameReading actions
      reflects complete starts p hi
    have low := congrArg Neg.neg (stable (index (swapPair p)) swapped).symm
    rw [← archiveIndexedBounds_swap vertices index located step cost sameReading actions reflects complete k.succ p,
        ← archiveIndexedBounds_swap vertices index located step cost sameReading actions reflects complete k p] at low
    exact PProd.ext low high
  · intro both i hi
    exact (congrArg PProd.snd (both i hi)).symm

private theorem unstable_starts_have_reachable_upper_growth
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (located : ∀ p, vertices[index p]? = some p)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (actions : List A)
    (reflects : ∀ a b, sameReading a b = true ↔ a = b)
    (complete : ∀ a, ∃ i, archiveStartAt actions i = some a)
    (k : Nat) (starts : List S)
    (unstable : archiveIndexedStableForStarts vertices index step cost sameReading actions k starts = false) :
    let graph := archiveIndexedGraph vertices index step cost sameReading actions
    ∃ i ∈ reachableIndices graph ((orderedStarts starts).map index),
      upperAt graph k i < upperAt graph k.succ i := by
  let graph := archiveIndexedGraph vertices index step cost sameReading actions
  let reachable := reachableIndices graph ((orderedStarts starts).map index)
  let grows := fun i => decide (upperAt graph k i < upperAt graph k.succ i)
  change ∃ i ∈ reachable, upperAt graph k i < upperAt graph k.succ i
  cases found : reachable.find? grows with
  | some i =>
    have yes : grows i = true := List.find?_some found
    change decide (upperAt graph k i < upperAt graph k.succ i) = true at yes
    exact ⟨i, List.mem_of_find?_eq_some found, of_decide_eq_true yes⟩
  | none =>
    have caught := List.find?_eq_none.mp found
    have same i (hi : i ∈ reachable) :
        upperAt graph k i = upperAt graph k.succ i := by
      apply Int.le_antisymm (upperAt_monotone graph k k.succ (Nat.le_succ k) i)
      exact Int.not_lt.mp (fun lt => caught i hi (decide_eq_true lt))
    have upperStable : indexedUpperStableOn graph k reachable = true := by
      change (reachable.all fun i => layerUpper (indexedBounds graph k) i ==
        layerUpper (advance graph (indexedBounds graph k)) i) = true
      rw [← indexedBounds_succ, List.all_eq_true]
      exact fun i hi => beq_iff_eq.mpr (same i hi)
    have stable := (archiveIndexedUpperStableForStarts_iff vertices index located step cost
      sameReading actions reflects complete k starts).mp upperStable
    rw [unstable] at stable
    contradiction

private theorem discovered_growth
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (located : ∀ p, vertices[index p]? = some p)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (actions : List A)
    (reflects : ∀ a b, sameReading a b = true ↔ a = b)
    (complete : ∀ a, ∃ i, archiveStartAt actions i = some a)
    (k : Nat) (starts : List S)
    (unstable : archiveIndexedStableForStarts vertices index step cost sameReading actions k starts = false) :
    let graph := archiveIndexedGraph vertices index step cost sameReading actions
    let queue := discoverRows graph index starts
    let grows := fun p : RowDiscovery => decide (upperAt graph k p.vertex < upperAt graph k.succ p.vertex)
    ∃ p, queue.find? grows = some p ∧ upperAt graph k p.vertex < upperAt graph k.succ p.vertex := by
  let graph := archiveIndexedGraph vertices index step cost sameReading actions
  let queue := discoverRows graph index starts
  let grows := fun p : RowDiscovery => decide (upperAt graph k p.vertex < upperAt graph k.succ p.vertex)
  change ∃ p, queue.find? grows = some p ∧ _
  obtain ⟨i, present, grew⟩ := unstable_starts_have_reachable_upper_growth vertices index located
    step cost sameReading actions reflects complete k starts unstable
  obtain ⟨seed, inStarts, p, path, indexEq⟩ :=
    (archiveReachableIndices_iff vertices index located step cost sameReading actions reflects
      complete (orderedStarts starts) i).mp present
  have both := (mem_orderedStarts starts seed).mp inStarts
  obtain ⟨node, inQueue, reached⟩ := discovery_covers_archives vertices index located step cost
    sameReading reflects actions complete starts seed.fst both.1 seed.snd both.2 p path
  cases found : queue.find? grows with
  | none =>
    have noGrowth := Array.find?_eq_none.mp found node inQueue
    have hasGrowth : grows node = true := by
      dsimp only [grows]
      rw [reached, indexEq]
      exact decide_eq_true grew
    exact (noGrowth hasGrowth).elim
  | some chosen =>
    have hasGrowth : grows chosen = true := Array.find?_some found
    exact ⟨chosen, rfl, of_decide_eq_true hasGrowth⟩

private def Prior (q : Array RowDiscovery) (i : Nat) (p : RowDiscovery) : Prop :=
  ∀ k < p.reversedSlots.length, ∃ j < i, ∃ a, q[j]? = some a ∧
    a.seed = p.seed ∧ a.reversedSlots = p.reversedSlots.drop (k+1)

private def Ordered (q : Array RowDiscovery) : Prop :=
  ∀ (i : Nat) (p : RowDiscovery), q[i]? = some p → Prior q i p

private theorem orderedEnqueue {s : RowSearch} {d : RowDiscovery}
    (ok : Ordered s.queue) (newRow : Prior s.queue s.queue.size d) :
    Ordered (s.enqueue d).queue := by
  unfold RowSearch.enqueue
  split
  · exact ok
  · intro i p hp k hk
    change (s.queue.push d)[i]? = some p at hp
    rw [Array.getElem?_push] at hp
    have prior : Prior s.queue i p := by
      split at hp
      next isLast =>
        subst i
        cases Option.some.inj hp
        exact newRow
      next _ => exact ok i p hp
    obtain ⟨j, lt, a, ha, hs, hw⟩ := prior k hk
    have inside := (Array.getElem?_eq_some_iff.mp ha).1
    exact ⟨j, lt, a, by simpa [Array.getElem?_push, Nat.ne_of_lt inside] using ha, hs, hw⟩

private theorem orderedExtend {s : RowSearch} {i : Nat} {p : RowDiscovery}
    (ok : Ordered s.queue) (atP : s.queue[i]? = some p) (row : List (PProd Nat Int)) :
    Ordered (s.extend p row).queue := by
  apply And.left (b := (s.extend p row).queue[i]? = some p)
  apply List.foldlRecOn (motive := fun st : RowSearch => Ordered st.queue ∧ st.queue[i]? = some p)
  · exact ⟨ok, atP⟩
  · rintro st ⟨old, par⟩ ⟨e, slot⟩ _
    refine ⟨orderedEnqueue old ?_, (enqueue_extends st _).2.2 i p par⟩
    intro k bound
    have within := (Array.getElem?_eq_some_iff.mp par).1
    cases k with
    | zero => exact ⟨i, within, p, par, rfl, rfl⟩
    | succ n =>
      have h : n < p.reversedSlots.length := Nat.lt_of_succ_lt_succ bound
      obtain ⟨j, lt, a, ha, hs, hw⟩ := old i p par n h
      exact ⟨j, Nat.lt_trans lt within, a, ha, hs, hw⟩

private theorem orderedExplore (g : IndexedGraph) (fuel i : Nat) (s : RowSearch)
    (ok : Ordered s.queue) : Ordered (s.explore g fuel i).queue := by
  induction fuel generalizing i s with
  | zero => exact ok
  | succ n ih =>
    unfold RowSearch.explore
    split
    next => exact ok
    next _ hp => exact ih _ _ (orderedExtend ok hp _)

private theorem orderedDiscover (g : IndexedGraph) (idx : PProd S S → Nat) (starts : List S) :
    Ordered (discoverRows g idx starts) := by
  unfold discoverRows
  apply orderedExplore
  apply List.foldlRecOn (motive := fun st : RowSearch => Ordered st.queue)
  · intro i p h
    simp at h
  · intro st ok left _
    apply List.foldlRecOn (motive := fun st : RowSearch => Ordered st.queue) _ _ ok
    intro st old right _
    exact orderedEnqueue old (by intro k hk; exact (Nat.not_lt_zero k hk).elim)

private theorem tracedCut (g : IndexedGraph) (word path : List Nat) (o i n t b v : Nat)
    (tr : traceRows g o word = some path) (start : followRows g o (word.take i) = some b)
    (hit : ((path.drop i).take n).findIdx? (· == v) = some t) (bound : i+n ≤ word.length) :
    followRows g b (((word.drop i).take n).take t) = some v := by
  obtain ⟨ht, hv, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hit
  have lt : t < n := Nat.lt_of_lt_of_le ht (List.length_take_le _ _)
  have pos := List.getElem?_eq_some_iff.mpr ⟨ht, beq_iff_eq.mp hv⟩
  rw [List.getElem?_take_of_lt lt, List.getElem?_drop] at pos
  have h := ((traceRows_spec g word o path tr).2 (i+t) (by omega)).trans pos
  rw [List.take_add, followRows_append, start, Option.bind_some] at h
  simpa only [List.take_take, Nat.min_eq_left (Nat.le_of_lt lt)] using h

private theorem proper_prefix_queue_position
    (g : IndexedGraph) (idx : PProd S S → Nat) (starts : List S) (q : Array RowDiscovery)
    (ordered : Ordered q) (valid : ∀ p ∈ q, p.Valid g idx starts)
    (entry : RowDiscovery) (position : Nat) (atEntry : q[position]? = some entry)
    (x y : S) (left : starts[entry.seed.1]? = some x) (right : starts[entry.seed.2]? = some y)
    (depth : Nat) (proper : depth < entry.reversedSlots.length) :
    ∃ i < position, ∃ p, q[i]? = some p ∧ p.reversedSlots.length = depth ∧
      followRows g (idx ⟨x,y⟩) (entry.reversedSlots.reverse.take depth) = some p.vertex := by
  let dropSize := entry.reversedSlots.length - depth - 1
  have validDrop : dropSize < entry.reversedSlots.length := by omega
  obtain ⟨i, early, p, found, sameSeed, reversed⟩ := ordered position entry atEntry dropSize validDrop
  obtain ⟨a, b, ha, hb, followed⟩ := valid p (Array.mem_of_getElem? found)
  rw [sameSeed, left] at ha
  rw [sameSeed, right] at hb
  cases Option.some.inj ha
  cases Option.some.inj hb
  have depthEq : entry.reversedSlots.length - (dropSize + 1) = depth := by omega
  refine ⟨i, early, p, found, ?_, ?_⟩
  · rw [reversed, List.length_drop, depthEq]
  · rw [reversed, List.reverse_drop, depthEq] at followed
    exact followed

private theorem queue_vertex_inj (q : Array RowDiscovery) (distinct : (q.toList.map RowDiscovery.vertex).Nodup)
    (i j : Nat) (a b : RowDiscovery) (left : q[i]? = some a) (right : q[j]? = some b)
    (sameVertex : a.vertex = b.vertex) : a = b := by
  have ai := (Array.getElem?_eq_some_iff.mp left).1
  have bj := (Array.getElem?_eq_some_iff.mp right).1
  have first : (q.toList.map RowDiscovery.vertex)[i]? = some a.vertex := by
    rw [List.getElem?_map, Array.getElem?_toList, left, Option.map_some]
  have second : (q.toList.map RowDiscovery.vertex)[j]? = some b.vertex := by
    rw [List.getElem?_map, Array.getElem?_toList, right, Option.map_some]
  obtain ⟨iIn, aValue⟩ := List.getElem?_eq_some_iff.mp first
  obtain ⟨jIn, bValue⟩ := List.getElem?_eq_some_iff.mp second
  have eq : i = j := distinct.getElem_inj.mp (aValue.trans (sameVertex.trans bValue.symm))
  subst j
  exact Option.some.inj (left.symm.trans right)

private theorem prefix_sources_distinct
    (g : IndexedGraph) (idx : PProd S S → Nat) (starts : List S) (q : Array RowDiscovery)
    (ordered : Ordered q) (valid : ∀ p ∈ q, p.Valid g idx starts)
    (distinct : (q.toList.map RowDiscovery.vertex).Nodup)
    (entry : RowDiscovery) (position : Nat) (atEntry : q[position]? = some entry)
    (x y : S) (left : starts[entry.seed.1]? = some x) (right : starts[entry.seed.2]? = some y)
    (trace : List Nat) (traced : traceRows g (idx ⟨x,y⟩) entry.reversedSlots.reverse = some trace) :
    (trace.take entry.reversedSlots.length).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
  intro i j hi hj earlier same
  have ilt : i < entry.reversedSlots.length := Nat.lt_of_lt_of_le hi (List.length_take_le _ _)
  have jlt : j < entry.reversedSlots.length := Nat.lt_of_lt_of_le hj (List.length_take_le _ _)
  obtain ⟨beforeI, _, a, atA, aDepth, getsA⟩ :=
    proper_prefix_queue_position g idx starts q ordered valid entry position atEntry x y left right i ilt
  obtain ⟨beforeJ, _, b, atB, bDepth, getsB⟩ :=
    proper_prefix_queue_position g idx starts q ordered valid entry position atEntry x y left right j jlt
  have covers := (traceRows_spec g entry.reversedSlots.reverse (idx ⟨x,y⟩) trace traced).2
  have traceI := (covers i (by simpa using Nat.le_of_lt ilt)).symm.trans getsA
  have traceJ := (covers j (by simpa using Nat.le_of_lt jlt)).symm.trans getsB
  rw [← List.getElem?_take_of_lt ilt, List.getElem?_eq_getElem hi] at traceI
  rw [← List.getElem?_take_of_lt jlt, List.getElem?_eq_getElem hj] at traceJ
  have sameVertex : a.vertex = b.vertex :=
    Option.some.inj (traceI.symm.trans ((congrArg some same).trans traceJ))
  have eq := queue_vertex_inj q distinct beforeI beforeJ a b atA atB sameVertex
  exact (Nat.ne_of_lt earlier) (aDepth.symm.trans ((congrArg (fun p : RowDiscovery => p.reversedSlots.length) eq).trans bDepth))

private theorem prefix_avoids_first_cycle_entry
    (g : IndexedGraph) (idx : PProd S S → Nat) (starts : List S) (q : Array RowDiscovery)
    (ordered : Ordered q) (valid : ∀ p ∈ q, p.Valid g idx starts)
    (cycleVertices : List Nat) (entry : RowDiscovery)
    (firstEntry : q.find? (fun p => cycleVertices.contains p.vertex) = some entry)
    (x y : S) (left : starts[entry.seed.1]? = some x) (right : starts[entry.seed.2]? = some y)
    (trace : List Nat) (traced : traceRows g (idx ⟨x,y⟩) entry.reversedSlots.reverse = some trace) :
    ∀ v ∈ trace.take entry.reversedSlots.length, v ∉ cycleVertices := by
  obtain ⟨_, position, existsAt, eq, earliest⟩ := Array.find?_eq_some_iff_getElem.mp firstEntry
  have atEntry : q[position]? = some entry :=
    (Array.getElem?_eq_getElem existsAt).trans (congrArg some eq)
  intro v present candidate
  obtain ⟨i, seenAt⟩ := List.mem_iff_getElem?.mp present
  have fits : i < entry.reversedSlots.length :=
    Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp seenAt).1 (List.length_take_le _ _)
  obtain ⟨j, earlier, p, hp, _, followed⟩ := proper_prefix_queue_position g idx starts q ordered valid
    entry position atEntry x y left right i fits
  have recover := (traceRows_spec g entry.reversedSlots.reverse (idx ⟨x,y⟩) trace traced).2 i
    (by simpa using Nat.le_of_lt fits)
  rw [List.getElem?_take_of_lt fits] at seenAt
  have endpoint : p.vertex = v := Option.some.inj (followed.symm.trans (recover.trans seenAt))
  have atEarlier := (Array.getElem?_eq_some_iff.mp hp).2
  have absent := earliest j earlier
  change (!(cycleVertices.contains q[j].vertex)) = true at absent
  have lies : cycleVertices.contains p.vertex = true := by
    rw [endpoint]
    exact List.contains_iff_mem.mpr candidate
  simp only [atEarlier, lies, Bool.not_true, reduceCtorEq] at absent

private theorem trace_prefix_offDiagonal
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (located : ∀ p, vertices[index p]? = some p)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (reflects : ∀ a b, sameReading a b = true ↔ a = b)
    (actions : List A) (origin finish : PProd S S) (slots trace : List Nat)
    (traced : traceRows (archiveIndexedGraph vertices index step cost sameReading actions)
      (index origin) slots = some trace)
    (followed : followRows (archiveIndexedGraph vertices index step cost sameReading actions)
      (index origin) slots = some (index finish))
    (separate : finish.fst ≠ finish.snd) :
    ∀ j ∈ trace.take slots.length, ∃ p, index p = j ∧ p.fst ≠ p.snd := by
  let graph := archiveIndexedGraph vertices index step cost sameReading actions
  intro j included
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp included
  have inTrace : i < slots.length :=
    Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hi).1 (List.length_take_le _ _)
  rw [List.getElem?_take_of_lt inTrace] at hi
  have first := ((traceRows_spec graph slots (index origin) trace traced).2 i (Nat.le_of_lt inTrace)).trans hi
  obtain ⟨initial, _, indexed, _⟩ := labelled_end_of_indexed_follow vertices index located step cost
    sameReading reflects actions origin (slots.take i) j first
  refine ⟨initial.finalPair, indexed, ?_⟩
  intro diagonal
  rw [← List.take_append_drop i slots, followRows_append, first] at followed
  have later : followRows graph (index initial.finalPair) (slots.drop i) = some (index finish) :=
    indexed.symm ▸ followed
  obtain ⟨result, _, atFinish, walk⟩ := labelled_end_of_indexed_follow vertices index located step cost
    sameReading reflects actions initial.finalPair (slots.drop i) (index finish) later
  have endpoints := (archive_weighted_walk_from_same_state step cost diagonal walk).1
  have identifies : result.finalPair = finish := Option.some.inj (by
    rw [← located result.finalPair, atFinish, located finish])
  exact separate (identifies ▸ endpoints)

private theorem bounded_cycle_sources
    (graph : IndexedGraph) (origin : Nat) (slots path : List Nat)
    (traced : traceRows graph origin slots = some path)
    (i j : Nat) (cut : scanFirstReturn [] path = some (i,j)) :
    let cycle := (path.drop i).take (j-i)
    i < j ∧ j ≤ slots.length ∧ cycle.Nodup ∧ cycle.length = j-i := by
  let cycle := (path.drop i).take (j-i)
  have clean := scanFirstReturn_correct List.nodup_nil path
  simp only [cut, List.nil_append] at clean
  obtain ⟨earlier, jBound, _, before⟩ := clean
  have len := (traceRows_spec graph slots origin path traced).1
  have same : cycle = (path.take j).drop i := (List.drop_take (i := i) (j := j)).symm
  refine ⟨earlier, by omega, ?_, ?_⟩
  · change cycle.Nodup
    rw [same]
    exact (List.drop_sublist i _).nodup before
  · rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]

private theorem offDiagonal_in_pair_pool
    (index : PProd S S → Nat) (states : List S)
    (listed : ∀ x, ∃ i, archiveStartAt states i = some x)
    {p : PProd S S} (different : p.fst ≠ p.snd) :
    index p ∈ (archiveOrderedStatePairs states).map index := by
  obtain ⟨i, looked⟩ := archiveOrderedStatePairs_covers states p (listed p.fst) (listed p.snd) different
  rw [archiveStartAt_get] at looked
  exact List.mem_map.mpr ⟨p, List.mem_of_getElem? looked, rfl⟩

private theorem reachable_on_closed_rows (graph : IndexedGraph) (cycle : List Nat)
    (origin entry target offset i : Nat)
    (atEntry : followRows graph origin (cycle.take offset) = some entry)
    (closed : followRows graph origin cycle = some origin)
    (atTarget : followRows graph origin (cycle.take i) = some target) :
    ∃ slots, followRows graph entry slots = some target := by
  by_cases before : offset ≤ i
  · have split : cycle.take i = cycle.take offset ++ (cycle.drop offset).take (i - offset) := by
      simpa only [List.take_take, Nat.min_eq_left before, List.drop_take] using
        (List.take_append_drop offset (cycle.take i)).symm
    rw [split, followRows_append, atEntry] at atTarget
    exact ⟨(cycle.drop offset).take (i - offset), atTarget⟩
  · have back : followRows graph entry (cycle.drop offset) = some origin := by
      rw [← List.take_append_drop offset cycle, followRows_append, atEntry] at closed
      exact closed
    refine ⟨cycle.drop offset ++ cycle.take i, ?_⟩
    rw [followRows_append, back]
    exact atTarget

private theorem entry_combined_length_le
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (located : ∀ p, vertices[index p]? = some p)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (reflects : ∀ a b, sameReading a b = true ↔ a = b)
    (actions : List A) (starts : List S)
    (cycleVertices : List Nat) (separateCycle : cycleVertices.Nodup)
    (offDiagonal : ∀ r ∈ cycleVertices, ∃ p, index p = r ∧ p.fst ≠ p.snd)
    (complete : ∀ a, ∃ i, archiveStartAt actions i = some a)
    (entry : RowDiscovery)
    (cycleReached : ∀ r ∈ cycleVertices, ∃ slots, followRows
      (archiveIndexedGraph vertices index step cost sameReading actions) entry.vertex slots = some r)
    (firstEntry : (discoverRows (archiveIndexedGraph vertices index step cost sameReading actions)
      index starts).find? (fun p => cycleVertices.contains p.vertex) = some entry) :
    ∃ x y, starts[entry.seed.1]? = some x ∧ starts[entry.seed.2]? = some y ∧
      entry.reversedSlots.length + cycleVertices.length ≤ (reachableOffDiagonalRows vertices index
        (archiveIndexedGraph vertices index step cost sameReading actions) ⟨x,y⟩).length := by
  let graph := archiveIndexedGraph vertices index step cost sameReading actions
  let q := discoverRows graph index starts
  have valid := discoverRows_valid graph index starts
  have order := orderedDiscover graph index starts
  have inQueue := Array.mem_of_find?_eq_some firstEntry
  obtain ⟨x, y, hx, hy, reached⟩ := valid entry inQueue
  obtain ⟨i, fits, eq⟩ := Array.mem_iff_getElem.mp inQueue
  have atEntry : q[i]? = some entry :=
    (Array.getElem?_eq_getElem fits).trans (congrArg some eq)
  have selected : (fun p : RowDiscovery => cycleVertices.contains p.vertex) entry = true :=
    Array.find?_some (p := fun p : RowDiscovery => cycleVertices.contains p.vertex) firstEntry
  have inCycle : entry.vertex ∈ cycleVertices := List.contains_iff_mem.mp selected
  obtain ⟨finish, finishIndex, staysSeparate⟩ := offDiagonal entry.vertex inCycle
  obtain ⟨charge, paid⟩ := indexedChoiceWeight_exists graph (index ⟨x,y⟩) entry.vertex
    entry.reversedSlots.reverse reached
  obtain ⟨trace, traced⟩ := traceRows_exists_of_weight graph (index ⟨x,y⟩) entry.reversedSlots.reverse charge paid
  obtain ⟨bound, targets⟩ := archiveGraph_targets_bounded vertices index located step cost sameReading actions
  have distinct := (discoverRows_complete graph index starts bound targets).1
  have prefixUnique := prefix_sources_distinct graph index starts q order valid distinct entry i atEntry
    x y hx hy trace traced
  have disjoint := prefix_avoids_first_cycle_entry graph index starts q order valid cycleVertices entry
    firstEntry x y hx hy trace traced
  let front := trace.take entry.reversedSlots.length
  have unique : (front ++ cycleVertices).Nodup := by
    rw [List.nodup_append]
    refine ⟨prefixUnique, separateCycle, ?_⟩
    intro a aListed b bListed same
    exact disjoint a aListed (same.symm ▸ bListed)
  have pathLength := (traceRows_spec graph entry.reversedSlots.reverse (index ⟨x,y⟩) trace traced).1
  have length : front.length = entry.reversedSlots.length := by
    dsimp only [front]
    rw [List.length_take, List.length_reverse] at *
    omega
  refine ⟨x, y, hx, hy, ?_⟩
  let reachable := reachableOffDiagonalRows vertices index graph ⟨x,y⟩
  have inReach (p : PProd S S) (different : p.fst ≠ p.snd) (slots : List Nat)
      (walk : followRows graph (index ⟨x,y⟩) slots = some (index p)) : index p ∈ reachable :=
    reachableOffDiagonalRows_mem vertices index located step cost sameReading reflects actions complete
      ⟨x,y⟩ p (followRows_archive_reaches vertices index located step cost sameReading reflects
        actions ⟨x,y⟩ p slots walk) different
  have reachableCover : front ++ cycleVertices ⊆ reachable := by
    intro r both
    rcases List.mem_append.mp both with before | around
    · obtain ⟨t, ht⟩ := List.mem_iff_getElem?.mp before
      have fits : t < entry.reversedSlots.length := by rw [← length]; exact (List.getElem?_eq_some_iff.mp ht).1
      have inTrace : t < entry.reversedSlots.reverse.length := by simpa using fits
      change (trace.take entry.reversedSlots.length)[t]? = some r at ht
      rw [List.getElem?_take_of_lt fits] at ht
      have follow := ((traceRows_spec graph entry.reversedSlots.reverse (index ⟨x,y⟩) trace traced).2 t
        (Nat.le_of_lt inTrace)).trans ht
      have inPrefix : r ∈ trace.take entry.reversedSlots.reverse.length := by simpa using before
      have endAt : followRows graph (index ⟨x,y⟩) entry.reversedSlots.reverse = some (index finish) :=
        finishIndex.symm ▸ reached
      obtain ⟨p, indexed, different⟩ := trace_prefix_offDiagonal vertices index located step cost
        sameReading reflects actions ⟨x,y⟩ finish entry.reversedSlots.reverse trace traced endAt
        staysSeparate r inPrefix
      exact indexed ▸ inReach p different _ (indexed.symm ▸ follow)
    · obtain ⟨p, indexed, different⟩ := offDiagonal r around
      obtain ⟨slots, follow⟩ := cycleReached r around
      have fullWalk : followRows graph (index ⟨x,y⟩) (entry.reversedSlots.reverse ++ slots) = some r := by
        rw [followRows_append, reached]
        exact follow
      exact indexed ▸ inReach p different _ (indexed.symm ▸ fullWalk)
  simpa only [List.length_append, length] using unique.length_le_of_subset reachableCover

private theorem accepted_indexed_closed_return
    (rows : Array (List (LabelledEdge (PProd S S) A R))) (index : PProd S S → Nat)
    (origin : PProd S S) (initial cycle : List Nat) (middle : Nat) (weight : Int) :
    let graph := rows.map (List.map fun edge => ⟨index edge.target, edge.weight⟩)
    followRows graph (index origin) initial = some middle →
    followRows graph middle cycle = some middle →
    indexedChoicesGap graph middle cycle = some weight →
    weight ≠ 0 →
    ∃ front loop, checkRowLasso rows index origin initial cycle = some ⟨front,loop⟩ ∧
      loop.gap = weight := by
  dsimp only
  intro first closed paid nonzero
  obtain ⟨front, start, endpoint⟩ := Option.map_eq_some_iff.mp
    ((replayRowChoices_endpoint rows index origin initial).trans first)
  obtain ⟨loop, accepted, loopEnd⟩ :=
    Option.map_eq_some_iff.mp ((replayRowChoices_endpoint rows index front.finalPair cycle).trans
      ((congrArg (fun i => followRows _ i cycle) endpoint).trans closed))
  have cost := replayRowChoices_indexed rows index front.finalPair cycle
  rw [accepted, Option.map_some, endpoint, paid] at cost
  have gap : loop.gap = weight := Option.some.inj cost
  refine ⟨front, loop, ?_, gap⟩
  have same := loopEnd.trans endpoint.symm
  simp only [checkRowLasso, start, accepted, same, gap, true_and, ite_eq_left nonzero]

private theorem followRows_in_closed_set (graph : IndexedGraph) (P : Nat → Prop)
    (closed : ∀ u, P u → ∀ edge ∈ graph.getD u [], P edge.fst)
    (slots : List Nat) (origin last : Nat) (start : P origin)
    (walk : followRows graph origin slots = some last) : P last := by
  induction slots generalizing origin with
  | nil => exact (Option.some.inj walk) ▸ start
  | cons slot rest ih =>
    simp only [followRows] at walk
    cases edge : (graph.getD origin [])[slot]? with
    | none => simp only [edge, reduceCtorEq] at walk
    | some e =>
      exact ih e.fst (closed origin start e (List.mem_of_getElem? edge))
        (by simpa only [edge] using walk)

private theorem followRows_stays_queued (graph : IndexedGraph) (queue : Array RowDiscovery)
    (closed : ∀ p ∈ queue, ∀ e ∈ graph.getD p.vertex [], e.fst ∈ queue.toList.map RowDiscovery.vertex)
    (slots : List Nat) (origin last : Nat)
    (start : origin ∈ queue.toList.map RowDiscovery.vertex)
    (walk : followRows graph origin slots = some last) :
    last ∈ queue.toList.map RowDiscovery.vertex := by
  refine followRows_in_closed_set graph (· ∈ queue.toList.map RowDiscovery.vertex) ?_
    slots origin last start walk
  intro u member e edge
  obtain ⟨parent, present, rfl⟩ := List.mem_map.mp member
  exact closed parent (by simpa using present) e edge

/-- Increase in the upper signed-cost bound between two consecutive table layers. -/
def indexedUpperGrowth (graph : IndexedGraph) (horizon row : Nat) : Int :=
  upperAt graph (horizon + 1) row - upperAt graph horizon row

private def archiveLassoCoversTableGrowth
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (actions : List A) (k : Nat) (starts : List S)
    (w : IndexedArchiveLasso S A R) : Prop :=
  ∃ x ∈ starts, ∃ y ∈ starts, ∃ p, ArchiveReaches step cost ⟨x,y⟩ p ∧
    let graph := archiveIndexedGraph vertices index step cost sameReading actions
    let increase := indexedUpperGrowth graph k (index p)
    0 < increase ∧ increase ≤ w.cycle.gap

private theorem extractIndexedArchiveLassoAt_complete_of_unstable
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (located : ∀ p, vertices[index p]? = some p)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (actions : List A)
    (reflects : ∀ a b, sameReading a b = true ↔ a = b)
    (complete : ∀ a, ∃ i, archiveStartAt actions i = some a)
    (starts : List S) (k : Nat)
    (small : ∀ root ∈ orderedStarts starts,
      (reachableOffDiagonalRows vertices index
        (archiveIndexedGraph vertices index step cost sameReading actions) root).length ≤ k)
    (unstable : archiveIndexedStableForStarts vertices index step cost sameReading actions k starts = false) :
    ∃ w, extractIndexedArchiveLassoAt vertices index step cost sameReading actions k starts = some w ∧
      (∃ x y, archiveStartAt starts w.leftStart = some x ∧
        archiveStartAt starts w.rightStart = some y ∧
        w.initial.archive.length + w.cycle.archive.length ≤
          (reachableOffDiagonalRows vertices index
            (archiveIndexedGraph vertices index step cost sameReading actions) ⟨x,y⟩).length) ∧
      archiveLassoCoversTableGrowth vertices index step cost sameReading actions k starts w := by
  let graph := archiveIndexedGraph vertices index step cost sameReading actions
  let queue := discoverRows graph index starts
  let grows := fun p : RowDiscovery => decide (upperAt graph k p.vertex < upperAt graph k.succ p.vertex)
  obtain ⟨growing, selected, growth⟩ :=
    discovered_growth vertices index located step cost sameReading actions reflects complete k starts unstable
  have growingIn := Array.mem_of_find?_eq_some selected
  obtain ⟨x, y, left, right, reached⟩ :=
    discoverRows_valid graph index starts growing growingIn
  obtain ⟨frontReplay, _, prefixEnd, beforeGrowth⟩ := labelled_end_of_indexed_follow vertices index located
    step cost sameReading reflects actions ⟨x,y⟩ growing.reversedSlots.reverse growing.vertex reached
  have notEmpty : (!starts.isEmpty) = true := by
    cases starts with
    | nil => simp at left
    | cons head tail => rfl
  have grew : upperAt graph k (index frontReplay.finalPair) < upperAt graph (k + 1) (index frontReplay.finalPair) :=
    prefixEnd.symm ▸ growth
  let pool := reachableOffDiagonalRows vertices index graph ⟨x,y⟩
  have seedAllowed : (⟨x,y⟩ : PProd S S) ∈ orderedStarts starts :=
    (mem_orderedStarts starts ⟨x,y⟩).mpr ⟨List.mem_of_getElem? left, List.mem_of_getElem? right⟩
  have growReach : ArchiveReaches step cost ⟨x,y⟩ frontReplay.finalPair :=
    ⟨frontReplay.archive, frontReplay.gap, beforeGrowth⟩
  obtain ⟨slots, i, j, atLoop, loopWeight, backtracked, firstReturn, within, beforeLoop, aroundLoop,
    loopPaid, growthCharge⟩ := growingTrace_has_nonzero_return vertices index located step cost sameReading
      reflects actions frontReplay.finalPair k pool (small _ seedAllowed)
      (fun p later different => reachableOffDiagonalRows_mem vertices index located step cost sameReading
        reflects actions complete ⟨x,y⟩ p
        (archiveReachable_trans step cost growReach later) different) grew
  have positive : 0 < loopWeight := by
    have toBound : upperAt graph (k + 1) (index frontReplay.finalPair) -
        upperAt graph k (index frontReplay.finalPair) ≤ loopWeight := growthCharge
    omega
  have nonzero : loopWeight ≠ 0 := Int.ne_of_gt positive
  have walked : indexedChoicesGap graph (index frontReplay.finalPair) slots =
      some (upperAt graph (k + 1) (index frontReplay.finalPair)) := by
    obtain ⟨other, found, _, paid, _⟩ :=
      backtrackUpper_attains graph (k + 1) (index frontReplay.finalPair)
    cases Option.some.inj (found.symm.trans backtracked)
    exact paid
  obtain ⟨path, traced⟩ := traceRows_exists_of_weight graph (index frontReplay.finalPair) slots _ walked
  have returned : scanFirstReturn [] path = some (i,j) := by
    change (traceRows graph (index frontReplay.finalPair) slots).bind (scanFirstReturn []) = some (i,j) at firstReturn
    simpa only [traced, Option.bind_some] using firstReturn
  let cycleVertices := (path.drop i).take (j - i)
  let cycleSlots := (slots.drop i).take (j - i)
  obtain ⟨before, cycleEnd, distinct, count⟩ :=
    bounded_cycle_sources graph (index frontReplay.finalPair) slots path traced i j returned
  have cycleSize : cycleSlots.length = j - i := by
    dsimp only [cycleSlots]
    rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
  have inside {q : Nat} (inCycle : q ∈ cycleVertices) :
      ∃ offset < j - i, path[i + offset]? = some q := by
    obtain ⟨offset, atOffset⟩ := List.mem_iff_getElem?.mp inCycle
    have small : offset < j-i :=
      Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp atOffset).1 (List.length_take_le _ _)
    rw [List.getElem?_take_of_lt small, List.getElem?_drop] at atOffset
    exact ⟨offset, small, atOffset⟩
  have separate : ∀ q ∈ cycleVertices, ∃ p, index p = q ∧ p.fst ≠ p.snd := by
    intro q belongs
    obtain ⟨offset, small, atOffset⟩ := inside belongs
    exact growingTrace_offDiagonal vertices index located step cost sameReading reflects actions
      frontReplay.finalPair slots path _ k walked traced grew (i + offset) (by omega) q atOffset
  obtain ⟨indexes, targets⟩ := archiveGraph_targets_bounded vertices index located step cost sameReading actions
  have closed := (discoverRows_complete graph index starts indexes targets).2.2
  have inRows (q : Nat) (inCycle : q ∈ cycleVertices) : q ∈ queue.toList.map RowDiscovery.vertex := by
    obtain ⟨offset, small, atOffset⟩ := inside inCycle
    have along := ((traceRows_spec graph slots (index frontReplay.finalPair) path traced).2
      (i + offset) (by omega)).trans atOffset
    exact followRows_stays_queued graph queue closed _ _ q
      (prefixEnd.symm ▸ List.mem_map.mpr ⟨growing, by simpa using growingIn, rfl⟩) along
  have hasEntry : ∃ entry, queue.find? (fun p => cycleVertices.contains p.vertex) = some entry := by
    cases found : queue.find? (fun p => cycleVertices.contains p.vertex) with
    | some entry => exact ⟨entry, rfl⟩
    | none =>
      have headFits : 0 < cycleVertices.length := by rw [count]; omega
      obtain ⟨entry, inQueue, same⟩ := List.mem_map.mp
        (inRows cycleVertices[0] (List.getElem_mem headFits))
      have misses := Array.find?_eq_none.mp found entry (by simpa using inQueue)
      exact (misses (List.contains_iff_mem.mpr (same.symm ▸ List.getElem_mem headFits))).elim
  obtain ⟨entry, foundEntry⟩ := hasEntry
  have inCycle : entry.vertex ∈ cycleVertices := List.contains_iff_mem.mp
    (Array.find?_some (p := fun p : RowDiscovery => cycleVertices.contains p.vertex) foundEntry)
  have hasOffset : ∃ offset, cycleVertices.findIdx? (· == entry.vertex) = some offset := by
    cases h : cycleVertices.findIdx? (· == entry.vertex) with
    | some offset => exact ⟨offset, rfl⟩
    | none =>
      have absent := List.findIdx?_eq_none_iff.mp h entry.vertex inCycle
      simp at absent
  obtain ⟨offset, foundOffset⟩ := hasOffset
  have atEntry := tracedCut graph slots path (index frontReplay.finalPair) i (j-i) offset
    atLoop entry.vertex traced beforeLoop foundOffset (by omega)
  obtain ⟨rotated, rotatedPaid⟩ :=
    rotate_closed_rows graph cycleSlots atLoop entry.vertex offset loopWeight atEntry aroundLoop loopPaid
  have cycleReachable (v : Nat) (hv : v ∈ cycleVertices) :
      ∃ slots, followRows graph entry.vertex slots = some v := by
    obtain ⟨t, fits, found⟩ := inside hv
    have prefixVisit : followRows graph (index frontReplay.finalPair) (slots.take (i + t)) = some v :=
      ((traceRows_spec graph slots (index frontReplay.finalPair) path traced).2 (i+t) (by omega)).trans found
    rw [List.take_add, followRows_append, beforeLoop, Option.bind_some] at prefixVisit
    have fromLoop : followRows graph atLoop (cycleSlots.take t) = some v := by
      dsimp only [cycleSlots]
      simpa only [List.take_take, Nat.min_eq_left (Nat.le_of_lt fits)] using prefixVisit
    exact reachable_on_closed_rows graph cycleSlots atLoop entry.vertex v offset t atEntry aroundLoop fromLoop
  obtain ⟨leftSeed, rightSeed, firstSeed, secondSeed, seedTotal⟩ :=
    entry_combined_length_le vertices index located step cost sameReading reflects actions
      starts cycleVertices distinct separate complete entry cycleReachable foundEntry
  obtain ⟨a, b, startA, startB, traceEntry⟩ :=
    discoverRows_valid graph index starts entry (Array.mem_of_find?_eq_some foundEntry)
  let rows := archiveLabelledRows vertices step cost sameReading actions
  have accepted := accepted_indexed_closed_return rows index ⟨a,b⟩ entry.reversedSlots.reverse
    (cycleSlots.drop offset ++ cycleSlots.take offset) entry.vertex loopWeight
  rw [archiveLabelledRows_erase] at accepted
  obtain ⟨front, loop, replays, originalCharge⟩ := accepted traceEntry rotated rotatedPaid nonzero
  have slotLengths : entry.reversedSlots.reverse.length +
      (cycleSlots.drop offset ++ cycleSlots.take offset).length =
        entry.reversedSlots.length + cycleVertices.length := by
    have lengths := congrArg List.length (List.take_append_drop offset cycleSlots)
    rw [List.length_append, cycleSize] at lengths
    rw [List.length_reverse, List.length_append, count]
    omega
  have bound : entry.reversedSlots.reverse.length +
      (cycleSlots.drop offset ++ cycleSlots.take offset).length ≤ k := by
    rw [slotLengths]
    apply Nat.le_trans seedTotal
    have allowed : (⟨leftSeed, rightSeed⟩ : PProd S S) ∈ orderedStarts starts :=
      (mem_orderedStarts starts ⟨leftSeed, rightSeed⟩).mpr
        ⟨List.mem_of_getElem? firstSeed, List.mem_of_getElem? secondSeed⟩
    exact small _ allowed
  have native : extractRowLasso graph starts (fun _ => discoverRows graph index starts) k =
      some ⟨entry.seed, entry.reversedSlots.reverse, cycleSlots.drop offset ++ cycleSlots.take offset⟩ := by
    unfold extractRowLasso
    have chosen : queue.find? (fun p => decide
        (layerUpper (indexedBounds graph k) p.vertex <
          layerUpper (advance graph (indexedBounds graph k)) p.vertex)) = some growing := by
      rw [← indexedBounds_succ]
      exact selected
    rw [prefixEnd] at backtracked traced
    change backtrackUpper graph (indexedHistory graph (k + 1)) growing.vertex = some slots at backtracked
    dsimp only [queue] at chosen foundEntry
    dsimp only [cycleVertices] at foundEntry foundOffset
    simp only [notEmpty, guard, ite_true, pure, bind, Option.bind_some, chosen,
      backtracked, traced, returned, foundEntry, foundOffset, cycleSlots]
  have archived := (checkRowLasso_sound vertices index located step cost sameReading reflects
    actions ⟨a,b⟩ entry.reversedSlots.reverse (cycleSlots.drop offset ++ cycleSlots.take offset)
    front loop replays).1
  have firstSeedArchive : archiveStartAt starts entry.seed.1 = some leftSeed := by
    simpa only [archiveStartAt_get] using firstSeed
  have secondSeedArchive : archiveStartAt starts entry.seed.2 = some rightSeed := by
    simpa only [archiveStartAt_get] using secondSeed
  refine ⟨⟨entry.seed.1, entry.seed.2, front, loop⟩, ?_,
    ⟨leftSeed, rightSeed, firstSeedArchive, secondSeedArchive, ?_⟩, ?_⟩
  · change (show Option (IndexedArchiveLasso S A R) from
    match extractRowLasso graph starts (fun _ => discoverRows graph index starts) k with
    | none => none
    | some candidate =>
      if candidate.initial.length + candidate.cycle.length ≤ k then
        match starts[candidate.seed.1]?, starts[candidate.seed.2]? with
        | some a, some b =>
          (checkRowLasso rows index ⟨a,b⟩ candidate.initial candidate.cycle).map fun replays =>
            ⟨candidate.seed.1, candidate.seed.2, replays.fst, replays.snd⟩
        | _, _ => none
      else none) = _
    simp only [native, startA, startB, replays, Option.map_some, ite_eq_left bound]
  · change front.archive.length + loop.archive.length ≤ _
    rw [archived, slotLengths]
    exact seedTotal
  · refine ⟨x, List.mem_of_getElem? left, y, List.mem_of_getElem? right, frontReplay.finalPair,
      ⟨frontReplay.archive, frontReplay.gap, beforeGrowth⟩, ?_⟩
    change 0 < upperAt graph (k + 1) (index frontReplay.finalPair) - upperAt graph k (index frontReplay.finalPair) ∧
      upperAt graph (k + 1) (index frontReplay.finalPair) - upperAt graph k (index frontReplay.finalPair) ≤ loop.gap
    exact ⟨by omega, originalCharge.symm ▸ growthCharge⟩

private theorem offDiagonalPool_count_le_global
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (located : ∀ p, vertices[index p]? = some p)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (actions : List A)
    (reflects : ∀ a b, sameReading a b = true ↔ a = b)
    (complete : ∀ a, ∃ i, archiveStartAt actions i = some a)
    (states : List S) (listed : ∀ x, ∃ i, archiveStartAt states i = some x) (starts : List S) :
    let graph := archiveIndexedGraph vertices index step cost sameReading actions
    let reachable := reachableIndices graph ((orderedStarts starts).map index)
    (reachable.filter (offDiagonalRow vertices index)).length ≤ states.length.mul states.length.pred := by
  let graph := archiveIndexedGraph vertices index step cost sameReading actions
  let roots := orderedStarts starts
  let reachable := reachableIndices graph (roots.map index)
  dsimp only
  have unique : (reachable.filter (offDiagonalRow vertices index)).Nodup :=
    List.filter_sublist.nodup (reachableIndices_nodup graph (roots.map index))
  have covered : reachable.filter (offDiagonalRow vertices index) ⊆
      (archiveOrderedStatePairs states).map index := by
    intro row yes
    obtain ⟨present, unequal⟩ := List.mem_filter.mp yes
    obtain ⟨root, _, target, _, address⟩ :=
      (archiveReachableIndices_iff vertices index located step cost sameReading actions
        reflects complete roots row).mp present
    have different : target.fst ≠ target.snd := by
      intro equal
      have same : (⟨target.fst, target.fst⟩ : PProd S S) = target := by
        rcases target with ⟨x,y⟩
        cases equal
        rfl
      change offDiagonalRow vertices index row = true at unequal
      rw [← address, offDiagonalRow, located target] at unequal
      change (index ⟨target.fst, target.fst⟩ != index target) = true at unequal
      simp only [congrArg index same, bne_self_eq_false, reduceCtorEq] at unequal
    exact address ▸ offDiagonal_in_pair_pool index states listed different
  simpa only [List.length_map, archiveOrderedStatePairs_length] using
    unique.length_le_of_subset covered

/-- With complete finite inputs, the extractor returns a labelled closed return exactly
when no uniform clock decoder exists. -/
private theorem extractIndexedArchiveLasso_with_seed_bound_iff_no_uniform_decoder
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (located : ∀ p, vertices[index p]? = some p)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (actions : List A)
    (reflects : ∀ a b, sameReading a b = true ↔ a = b)
    (complete : ∀ a, ∃ i, archiveStartAt actions i = some a)
    (states : List S) (listed : ∀ x, ∃ i, archiveStartAt states i = some x)
    (compare : ∀ a b : S, a = b ∨ a ≠ b) (starts : List S) :
    (∃ w, extractIndexedArchiveLasso vertices index step cost sameReading actions states starts = some w ∧
      (∃ x y, archiveStartAt starts w.leftStart = some x ∧
        archiveStartAt starts w.rightStart = some y ∧
        w.initial.archive.length + w.cycle.archive.length ≤
          (reachableOffDiagonalRows vertices index
            (archiveIndexedGraph vertices index step cost sameReading actions) ⟨x,y⟩).length) ∧
      archiveLassoCoversTableGrowth vertices index step cost sameReading actions
        (states.length.mul states.length.pred) starts w) ↔
      ∀ r, ¬ HasUniformArchiveDecoder step cost sameReading starts r := by
  constructor
  · intro ⟨w, found, _⟩ r decoder
    obtain ⟨_, x, y, _, _, _, _, _, impossible⟩ :=
      extractIndexedArchiveLasso_sound vertices index located step cost sameReading reflects
        actions states starts w found
    exact impossible r decoder
  · intro unbounded
    let k := states.length.mul states.length.pred
    have sized := offDiagonalPool_count_le_global vertices index located step cost sameReading
      actions reflects complete states listed starts
    apply extractIndexedArchiveLassoAt_complete_of_unstable vertices index located step cost
      sameReading actions reflects complete starts k (fun root allowed =>
        Nat.le_trans (offDiagonalSeed_count_le_pool vertices index located step cost sameReading
          actions reflects complete starts root allowed) sized)
    let stable := archiveIndexedStableForStarts vertices index step cost sameReading actions k starts
    change stable = false
    cases checked : stable with
    | false => rfl
    | true =>
      have noReturns := (archiveIndexedStableForStarts_iff vertices index located step cost sameReading
        actions reflects complete states listed compare starts).mp checked
      cases starts with
      | nil =>
        have radius : HasUniformArchiveDecoder step cost sameReading [] 0 := by
          refine ⟨fun _ => 0, ?_⟩
          intro record value h
          obtain ⟨i, x, found, _⟩ := h
          rw [archiveStartAt_get] at found
          simp at found
        exact (unbounded 0 radius).elim
      | cons head tail =>
        obtain ⟨result, _, first, second, short, walked, largest⟩ :=
          recoverStartPairReplay_correct vertices index located step cost sameReading reflects
            actions complete k head tail
        obtain ⟨_, _, _, _, _, least⟩ := onStableStarts_leastRadius step cost sameReading
          reflects states listed compare (head :: tail) noReturns result first second short walked largest
        exact (unbounded _ (least _ |>.mpr (Nat.le_refl _))).elim



/-- Every returned certificate fits within the number of distinct off-diagonal rows
reachable from its own starting pair. -/
theorem extractIndexedArchiveLasso_seed_bound
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (located : ∀ p, vertices[index p]? = some p)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (actions : List A)
    (reflects : ∀ a b, sameReading a b = true ↔ a = b)
    (complete : ∀ a, ∃ i, archiveStartAt actions i = some a)
    (states : List S) (listed : ∀ x, ∃ i, archiveStartAt states i = some x)
    (compare : ∀ a b : S, a = b ∨ a ≠ b) (starts : List S)
    (w : IndexedArchiveLasso S A R)
    (found : extractIndexedArchiveLasso vertices index step cost sameReading actions states starts = some w) :
    ∃ x y, archiveStartAt starts w.leftStart = some x ∧ archiveStartAt starts w.rightStart = some y ∧
      w.initial.archive.length + w.cycle.archive.length ≤
        (reachableOffDiagonalRows vertices index
          (archiveIndexedGraph vertices index step cost sameReading actions) ⟨x,y⟩).length := by
  obtain ⟨_, _, _, _, _, _, _, _, unbounded⟩ := extractIndexedArchiveLasso_sound vertices index
    located step cost sameReading reflects actions states starts w found
  obtain ⟨v, same, bound, _⟩ := (extractIndexedArchiveLasso_with_seed_bound_iff_no_uniform_decoder
    vertices index located step cost sameReading actions reflects complete states listed compare starts).mpr unbounded
  have equal : v = w := Option.some.inj (same.symm.trans found)
  exact equal ▸ bound

/-- With complete finite inputs, the extractor returns a labelled closed return exactly
when no uniform clock decoder exists. -/
theorem extractIndexedArchiveLasso_iff_no_uniform_decoder
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (located : ∀ p, vertices[index p]? = some p)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (actions : List A)
    (reflects : ∀ a b, sameReading a b = true ↔ a = b)
    (complete : ∀ a, ∃ i, archiveStartAt actions i = some a)
    (states : List S) (listed : ∀ x, ∃ i, archiveStartAt states i = some x)
    (compare : ∀ a b : S, a = b ∨ a ≠ b) (starts : List S) :
    (∃ w, extractIndexedArchiveLasso vertices index step cost sameReading actions states starts = some w) ↔
      ∀ r, ¬ HasUniformArchiveDecoder step cost sameReading starts r := by
  constructor
  · intro ⟨w, found⟩ r decoder
    obtain ⟨_, _, _, _, _, _, _, _, unbounded⟩ := extractIndexedArchiveLasso_sound vertices index
      located step cost sameReading reflects actions states starts w found
    exact unbounded r decoder
  · intro unbounded
    obtain ⟨w, found, _⟩ := (extractIndexedArchiveLasso_with_seed_bound_iff_no_uniform_decoder
      vertices index located step cost sameReading actions reflects complete states listed compare starts).mpr unbounded
    exact ⟨w, found⟩


/-- The returned cycle has positive signed cost. It pays at least the increase
in the upper table at a reachable row used to recover the cycle. -/
theorem extractIndexedArchiveLasso_cycle_covers_growth
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (located : ∀ p, vertices[index p]? = some p)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (actions : List A)
    (reflects : ∀ a b, sameReading a b = true ↔ a = b)
    (complete : ∀ a, ∃ i, archiveStartAt actions i = some a)
    (states : List S) (listed : ∀ x, ∃ i, archiveStartAt states i = some x)
    (compare : ∀ a b : S, a = b ∨ a ≠ b) (starts : List S)
    (w : IndexedArchiveLasso S A R)
    (found : extractIndexedArchiveLasso vertices index step cost sameReading actions states starts = some w) :
    ∃ x ∈ starts, ∃ y ∈ starts, ∃ p, ArchiveReaches step cost ⟨x,y⟩ p ∧
      let graph := archiveIndexedGraph vertices index step cost sameReading actions
      let increase := indexedUpperGrowth graph (states.length.mul states.length.pred) (index p)
      0 < increase ∧ increase ≤ w.cycle.gap := by
  obtain ⟨_, _, _, _, _, _, _, _, unbounded⟩ := extractIndexedArchiveLasso_sound vertices index
    located step cost sameReading reflects actions states starts w found
  obtain ⟨v, same, _, charge⟩ := (extractIndexedArchiveLasso_with_seed_bound_iff_no_uniform_decoder
    vertices index located step cost sameReading actions reflects complete states listed compare starts).mpr unbounded
  have equal : v = w := Option.some.inj (same.symm.trans found)
  exact equal ▸ charge

end Omega.Computability.ArchiveTables
