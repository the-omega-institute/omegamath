/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OmegaMath.Computability.ArchiveClockIndexedLassoCompleteness
import all OmegaMath.Computability.ArchiveClockIndexedLassoCompleteness
import all OmegaMath.Computability.ArchiveClockShortestReplay
import all OmegaMath.Computability.ArchiveClockIndexedTables
import Lean.Util.SCC
import Std.Data.HashSet.Lemmas

/-! Omega original.

Validate component ranks and potentials to certify stability of signed archive bounds.
-/

public section
namespace Omega.Computability.ArchiveTables

private theorem rankedPotentialAlongSlots (graph : IndexedGraph) (allowed : Nat → Prop)
    (rank : Nat → Nat) (potential : Nat → Int)
    (closed : ∀ v, allowed v → ∀ e ∈ graph.getD v [], allowed e.fst)
    (ordered : ∀ v, allowed v → ∀ e ∈ graph.getD v [], rank e.fst ≤ rank v)
    (localGap : ∀ v, allowed v → ∀ e ∈ graph.getD v [],
      rank e.fst = rank v → e.snd = potential e.fst - potential v)
    (slots : List Nat) (origin terminal : Nat) (weight : Int) (seed : allowed origin)
    (followed : followRows graph origin slots = some terminal)
    (charged : indexedChoicesGap graph origin slots = some weight) :
    rank terminal ≤ rank origin ∧
      (rank terminal = rank origin → weight = potential terminal - potential origin) := by
  induction slots generalizing origin weight with
  | nil =>
    have same := Option.some.inj followed
    have zero := Option.some.inj charged
    subst terminal
    subst weight
    exact ⟨Nat.le_refl _, fun _ => (Int.sub_self _).symm⟩
  | cons slot tail ih =>
    simp only [followRows] at followed
    simp only [indexedChoicesGap] at charged
    cases used : (graph.getD origin [])[slot]? with
    | none => simp only [used, reduceCtorEq] at followed
    | some edge =>
      obtain ⟨suffix, paid⟩ := indexedChoiceWeight_exists graph edge.fst terminal tail
        (by simpa only [used] using followed)
      have edgeMem := List.mem_of_getElem? used
      have onward := ih edge.fst suffix (closed origin seed edge edgeMem)
        (by simpa only [used] using followed) paid
      have atMost := ordered origin seed edge edgeMem
      refine ⟨Nat.le_trans onward.1 atMost, ?_⟩
      intro same
      have equalRank : rank edge.fst = rank origin := Nat.le_antisymm atMost (same ▸ onward.1)
      have left := localGap origin seed edge edgeMem equalRank
      have right := onward.2 (same.trans equalRank.symm)
      have total := Option.some.inj (by simpa only [used, paid, Option.map_some] using charged)
      omega

private theorem rankedPotential_refutes_nonzero_return
    (graph : IndexedGraph) (allowed : Nat → Prop) (rank : Nat → Nat) (potential : Nat → Int)
    (closed : ∀ v, allowed v → ∀ e ∈ graph.getD v [], allowed e.fst)
    (ordered : ∀ v, allowed v → ∀ e ∈ graph.getD v [], rank e.fst ≤ rank v)
    (localGap : ∀ v, allowed v → ∀ e ∈ graph.getD v [],
      rank e.fst = rank v → e.snd = potential e.fst - potential v)
    (slots : List Nat) (origin : Nat) (weight : Int) (seed : allowed origin)
    (returns : followRows graph origin slots = some origin)
    (charged : indexedChoicesGap graph origin slots = some weight) : weight = 0 :=
  (rankedPotentialAlongSlots graph allowed rank potential closed ordered localGap
    slots origin origin weight seed returns charged).2 rfl |>.trans (Int.sub_self _)

private def rankedPotentialCheck
    (graph : IndexedGraph) (rows : List Nat) (inRows : Nat → Bool)
    (rank : Nat → Nat) (potential : Nat → Int) : Bool :=
  rows.all fun u => (graph.getD u []).all fun e =>
    inRows e.fst && decide (rank e.fst ≤ rank u) &&
      (rank e.fst != rank u || e.snd == potential e.fst - potential u)

private theorem rankedPotentialCheck_sound
    (graph : IndexedGraph) (rows : List Nat) (inRows : Nat → Bool)
    (rank : Nat → Nat) (potential : Nat → Int)
    (membership : ∀ u, inRows u = true ↔ u ∈ rows)
    (checked : rankedPotentialCheck graph rows inRows rank potential = true)
    (origin : Nat) (seed : origin ∈ rows) (slots : List Nat) (weight : Int)
    (returns : followRows graph origin slots = some origin)
    (charged : indexedChoicesGap graph origin slots = some weight) : weight = 0 := by
  have edgeCheck (u : Nat) (inside : u ∈ rows) (e : PProd Nat Int)
      (edge : e ∈ graph.getD u []) :=
    List.all_eq_true.mp (List.all_eq_true.mp checked u inside) e edge
  refine rankedPotential_refutes_nonzero_return graph (· ∈ rows) rank potential ?_ ?_ ?_
    slots origin weight seed returns charged
  · intro u inside e edge
    have pass := edgeCheck u inside e edge
    simp only [Bool.and_eq_true] at pass
    exact (membership e.fst).mp pass.1.1
  · intro u inside e edge
    have pass := edgeCheck u inside e edge
    simp only [Bool.and_eq_true, decide_eq_true_eq] at pass
    exact pass.1.2
  · intro u inside e edge same
    have pass := edgeCheck u inside e edge
    simp only [Bool.and_eq_true] at pass
    simpa only [same, bne_self_eq_false, Bool.false_or, beq_iff_eq] using pass.2

private structure RankedPotential where
  rank : Array Nat
  potential : Array (Option Int)

private def proposeRankedPotential (graph : IndexedGraph) (rows : List Nat) :
    Option RankedPotential := Id.run do
  let components := Lean.SCC.scc rows (fun u => (graph.getD u []).map PProd.fst)
  let mut rank := Array.replicate graph.size 0
  let mut potential : Array (Option Int) := Array.replicate graph.size none
  for (component, level) in components.zipIdx do
    for u in component do
      rank := rank.setIfInBounds u level
  for (component, level) in components.zipIdx do
    let first :: _ := component | continue
    potential := potential.setIfInBounds first (some 0)
    let mut pending := [first]
    while let u :: rest := pending do
      pending := rest
      let some current := potential.getD u none | return none
      for edge in graph.getD u [] do
        if edge.fst < graph.size && rank.getD edge.fst 0 == level then
          let assigned := current + edge.snd
          match potential.getD edge.fst none with
          | none =>
            potential := potential.setIfInBounds edge.fst (some assigned)
            pending := edge.fst :: pending
          | some existing =>
            if existing != assigned then return none
  return some ⟨rank, potential⟩

private def verifyRankedPotential (graph : IndexedGraph) (rows : List Nat)
    (candidate : RankedPotential) : Bool :=
  let members := Std.HashSet.ofList rows
  rankedPotentialCheck graph rows members.contains (candidate.rank.getD · 0)
    (fun u => (candidate.potential.getD u none).getD 0)

private theorem verifyRankedPotential_eq (graph : IndexedGraph) (rows : List Nat)
    (candidate : RankedPotential) :
    verifyRankedPotential graph rows candidate =
      rankedPotentialCheck graph rows rows.contains (candidate.rank.getD · 0)
        (fun u => (candidate.potential.getD u none).getD 0) := by
  have membership (v : Nat) :
      (Std.HashSet.ofList rows).contains v = rows.contains v := by
    apply Bool.eq_iff_iff.mpr
    rw [Std.HashSet.contains_iff_mem, Std.HashSet.mem_ofList, List.contains_iff_mem]
  simp only [verifyRankedPotential, rankedPotentialCheck, membership]

private theorem quietIndexedGap_zero (graph : IndexedGraph) (counted : Nat → Bool)
    (quiet : ∀ u, counted u = false → ∀ e ∈ graph.getD u [],
      counted e.fst = false ∧ e.snd = 0)
    (slots : List Nat) (origin : Nat) (weight : Int)
    (silent : counted origin = false)
    (paid : indexedChoicesGap graph origin slots = some weight) : weight = 0 := by
  induction slots generalizing origin weight with
  | nil => exact (Option.some.inj paid).symm
  | cons slot tail ih =>
    simp only [indexedChoicesGap] at paid
    cases chosen : (graph.getD origin [])[slot]? with
    | none => simp only [chosen, reduceCtorEq] at paid
    | some e =>
      obtain ⟨quietTarget, zero⟩ := quiet origin silent e (List.mem_of_getElem? chosen)
      cases next : indexedChoicesGap graph e.fst tail with
      | none => simp only [chosen, next, Option.map_none, reduceCtorEq] at paid
      | some w =>
        have tailZero := ih e.fst w quietTarget next
        simpa only [chosen, next, Option.map_some, zero, tailZero, Int.zero_add,
          Option.some.injEq] using paid.symm

private theorem generic_upper_stable (graph : IndexedGraph) (rows : List Nat)
    (counted : Nat → Bool) (k origin : Nat) (allowed : origin ∈ rows)
    (size : (rows.filter counted).length ≤ k)
    (closed : ∀ v ∈ rows, ∀ e ∈ graph.getD v [], e.fst ∈ rows)
    (quiet : ∀ u, counted u = false → ∀ e ∈ graph.getD u [],
      counted e.fst = false ∧ e.snd = 0)
    (zeroReturn : ∀ v ∈ rows, ∀ slots weight, followRows graph v slots = some v →
      indexedChoicesGap graph v slots = some weight → weight = 0) :
    upperAt graph (k+1) origin = upperAt graph k origin := by
  apply Int.le_antisymm _ (upperAt_monotone graph k (k+1) (Nat.le_succ _) origin)
  apply Int.le_of_not_gt
  intro grows
  let weight := upperAt graph (k + 1) origin
  obtain ⟨slots, _, within, paid, _⟩ := backtrackUpper_attains graph (k+1) origin
  have length : slots.length = k+1 := by
    have notShort : ¬ slots.length ≤ k := fun short =>
      (Int.not_le.mpr grows) (indexedChoiceWeight_le graph slots origin k short weight paid)
    omega
  obtain ⟨path, trace⟩ := traceRows_exists_of_weight graph origin slots weight paid
  have covered : path.take (k+1) ⊆ rows.filter counted := by
    intro v listed
    obtain ⟨n, hit⟩ := List.mem_iff_getElem?.mp listed
    have before : n < k+1 := by
      by_cases short : n < k+1
      · exact short
      · simp only [List.getElem?_take, short, ite_false, reduceCtorEq] at hit
    rw [List.getElem?_take_of_lt before] at hit
    have leading := ((traceRows_spec graph slots origin path trace).2 n (by omega)).trans hit
    have present := followRows_in_closed_set graph (· ∈ rows) closed
      (slots.take n) origin v allowed leading
    apply List.mem_filter.mpr
    refine ⟨present, ?_⟩
    cases verdict : counted v with
    | true => rfl
    | false =>
      have splitPaid : indexedChoicesGap graph origin
          (slots.take n ++ slots.drop n) = some weight := by
        simpa only [List.take_append_drop] using paid
      obtain ⟨middle, prefixWeight, suffixWeight, ends, prefixPaid, suffixPaid, total⟩ :=
        indexedChoiceWeight_split graph origin (slots.take n) (slots.drop n) weight splitPaid
      have same : middle = v := Option.some.inj (ends.symm.trans leading)
      subst middle
      have tailZero := quietIndexedGap_zero graph counted quiet _ v _ verdict suffixPaid
      have cost : prefixWeight = weight := by omega
      rw [cost] at prefixPaid
      have short : (slots.take n).length ≤ k := by rw [List.length_take]; omega
      exact ((Int.not_le.mpr grows)
        (indexedChoiceWeight_le graph (slots.take n) origin k short weight prefixPaid)).elim
  obtain ⟨i, j, hit, _, _⟩ :=
    firstReturn_before_exiting_pool graph origin k slots path (rows.filter counted)
      trace length size covered
  have found : firstRowsReturn graph origin slots = some (i,j) := by
    simp only [firstRowsReturn, trace, Option.bind_some, hit]
  obtain ⟨atLoop, curl, leading, returns, cyclePaid, contributes⟩ :=
    firstRowsReturn_charge_ge_growth graph origin slots i j found k within weight paid
  have isAllowed := followRows_in_closed_set graph (· ∈ rows) closed
    (slots.take i) origin atLoop allowed leading
  have zero := zeroReturn atLoop isAllowed _ curl returns cyclePaid
  change upperAt graph k origin < weight at grows
  omega

private def negateIndexedEdge (e : PProd Nat Int) : PProd Nat Int :=
  ⟨e.fst, -e.snd⟩

private def negateIndexedGraph (graph : IndexedGraph) : IndexedGraph :=
  graph.map (List.map negateIndexedEdge)

private theorem negateIndexedGraph_row (graph : IndexedGraph) (u : Nat) :
    (negateIndexedGraph graph).getD u [] = (graph.getD u []).map negateIndexedEdge :=
  getD_map _ graph u []

private theorem negateIndexedGraph_follows (graph : IndexedGraph) (origin : Nat)
    (slots : List Nat) :
    followRows (negateIndexedGraph graph) origin slots = followRows graph origin slots := by
  induction slots generalizing origin with
  | nil => rfl
  | cons slot rest ih =>
    simp only [followRows, negateIndexedGraph_row, List.getElem?_map]
    cases selected : (graph.getD origin [])[slot]? with
    | none => rfl
    | some edge => exact ih edge.fst

private theorem negateIndexedGraph_gap (graph : IndexedGraph) (origin : Nat)
    (slots : List Nat) :
    indexedChoicesGap (negateIndexedGraph graph) origin slots =
      (indexedChoicesGap graph origin slots).map (- ·) := by
  induction slots generalizing origin with
  | nil => rfl
  | cons slot rest ih =>
    simp only [indexedChoicesGap, negateIndexedGraph_row, List.getElem?_map]
    cases selected : (graph.getD origin [])[slot]? with
    | none => rfl
    | some edge =>
      simp only [Option.map_some, negateIndexedEdge, ih, Option.map_map, Function.comp_def]
      congr 1
      funext w
      omega

private theorem nativeRow_upper_negates_lower (edges : List (PProd Nat Int))
    (left right : Nat → Bounds) (negates : ∀ v, (right v).snd = -(left v).fst) :
    (nativeRow right (edges.map negateIndexedEdge)).snd =
      -(nativeRow left edges).fst := by
  induction edges with
  | nil => rfl
  | cons edge rest ih =>
    let front := edge.snd + (left edge.fst).fst
    let tail := (nativeRow left rest).fst
    change max (-edge.snd + (right edge.fst).snd)
      (nativeRow right (rest.map negateIndexedEdge)).snd = -(min front tail)
    rw [negates, ih]
    have amount : -edge.snd + -(left edge.fst).fst = -front := Int.neg_add.symm
    rw [amount]
    rcases Int.le_total front tail with leftMin | rightMin
    · rw [Int.min_eq_left leftMin, Int.max_eq_left (by omega)]
    · rw [Int.min_eq_right rightMin, Int.max_eq_right (by omega)]

private theorem negatedGraph_upper_negates_lower (graph : IndexedGraph) (k u : Nat) :
    upperAt (negateIndexedGraph graph) k u = -((indexedBounds graph k).getD u zeroBounds).fst := by
  induction k generalizing u with
  | zero =>
    rw [upperAt_zero]
    have atU : (indexedBounds graph 0).getD u zeroBounds = zeroBounds :=
      getD_map (fun _ : List (PProd Nat Int) => zeroBounds) graph u []
    rw [atU]
    rfl
  | succ k ih =>
    rw [upperAt_succ, negateIndexedGraph_row, indexedBounds_succ]
    have atU : (advance graph (indexedBounds graph k)).getD u zeroBounds =
        nativeRow (fun i => (indexedBounds graph k).getD i zeroBounds) (graph.getD u []) :=
      getD_map _ graph u []
    rw [atU]
    exact nativeRow_upper_negates_lower _ _ _ ih

private theorem generic_signed_stable (graph : IndexedGraph) (rows : List Nat)
    (counted : Nat → Bool) (k : Nat)
    (size : (rows.filter counted).length ≤ k)
    (closed : ∀ v ∈ rows, ∀ e ∈ graph.getD v [], e.fst ∈ rows)
    (quiet : ∀ u, counted u = false → ∀ e ∈ graph.getD u [],
      counted e.fst = false ∧ e.snd = 0)
    (zeroReturn : ∀ v ∈ rows, ∀ slots weight, followRows graph v slots = some v →
      indexedChoicesGap graph v slots = some weight → weight = 0) :
    indexedStableOn graph k rows = true := by
  apply (indexedStableOn_iff graph k rows).mpr
  intro u allowed
  apply PProd.ext
  · have closedNeg : ∀ v ∈ rows, ∀ e ∈ (negateIndexedGraph graph).getD v [], e.fst ∈ rows := by
      intro v present e h
      rw [negateIndexedGraph_row] at h
      obtain ⟨actual, edge, rfl⟩ := List.mem_map.mp h
      exact closed v present actual edge
    have quietNeg : ∀ v, counted v = false → ∀ e ∈ (negateIndexedGraph graph).getD v [],
        counted e.fst = false ∧ e.snd = 0 := by
      intro v outside e h
      rw [negateIndexedGraph_row] at h
      obtain ⟨actual, edge, rfl⟩ := List.mem_map.mp h
      obtain ⟨empty, zero⟩ := quiet v outside actual edge
      exact ⟨empty, by simp only [negateIndexedEdge, zero, Int.neg_zero]⟩
    have returnNeg : ∀ v ∈ rows, ∀ slots weight,
        followRows (negateIndexedGraph graph) v slots = some v →
        indexedChoicesGap (negateIndexedGraph graph) v slots = some weight → weight = 0 := by
      intro v present slots weight path paid
      rw [negateIndexedGraph_follows] at path
      obtain ⟨actual, recorded⟩ := indexedChoiceWeight_exists graph v v slots path
      have zero := zeroReturn v present slots actual path recorded
      rw [negateIndexedGraph_gap, recorded, zero] at paid
      exact (Option.some.inj paid).symm
    have dual := generic_upper_stable (negateIndexedGraph graph) rows counted k u allowed
      size closedNeg quietNeg returnNeg
    rw [negatedGraph_upper_negates_lower, negatedGraph_upper_negates_lower] at dual
    exact Int.neg_inj.mp dual
  · exact generic_upper_stable graph rows counted k u allowed size closed quiet zeroReturn

private def inactiveRowsAreQuiet (graph : IndexedGraph) (counted : Nat → Bool) : Bool :=
  (List.range graph.size).all fun u =>
    counted u || (graph.getD u []).all (fun e => !counted e.fst && e.snd == 0)

private theorem inactiveRowsAreQuiet_sound (graph : IndexedGraph) (counted : Nat → Bool)
    (verified : inactiveRowsAreQuiet graph counted = true) :
    ∀ u, counted u = false → ∀ e ∈ graph.getD u [],
      counted e.fst = false ∧ e.snd = 0 := by
  intro u inactive e edge
  by_cases within : u < graph.size
  · have row := List.all_eq_true.mp verified u (List.mem_range.mpr within)
    simp only [inactive, Bool.false_or] at row
    have quiet := List.all_eq_true.mp row e edge
    simpa only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] using quiet
  · have empty : graph.getD u [] = [] := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt within)]
      rfl
    rw [empty] at edge
    exact (List.not_mem_nil edge).elim

private theorem verifiedRankedPotential_stabilizes (graph : IndexedGraph)
    (rows : List Nat) (counted : Nat → Bool) (candidate : RankedPotential)
    (silent : inactiveRowsAreQuiet graph counted = true)
    (safe : verifyRankedPotential graph rows candidate = true) :
    indexedStableOn graph (rows.filter counted).length rows = true := by
  let ranks := (candidate.rank.getD · 0)
  let potential := fun u => (candidate.potential.getD u none).getD 0
  have exactCheck : rankedPotentialCheck graph rows rows.contains ranks potential = true :=
    (verifyRankedPotential_eq graph rows candidate).symm.trans safe
  apply generic_signed_stable graph rows counted _ (Nat.le_refl _)
  · intro u inside e edge
    have row := List.all_eq_true.mp exactCheck u inside
    have checked := List.all_eq_true.mp row e edge
    simp only [Bool.and_eq_true] at checked
    exact List.contains_iff_mem.mp checked.1.1
  · exact inactiveRowsAreQuiet_sound graph counted silent
  · intro u inside slots weight returned paid
    exact rankedPotentialCheck_sound graph rows rows.contains ranks potential
      (fun _ => List.contains_iff_mem) exactCheck u inside slots weight returned paid

private def indexedStableWithPotentials (graph : IndexedGraph) (rows : List Nat)
    (counted : Nat → Bool) : Bool :=
  let cutoff := rows.countP counted
  -- For short horizons, the layer comparison is cheaper than finding components.
  if decide (16 ≤ cutoff) && inactiveRowsAreQuiet graph counted &&
      (proposeRankedPotential graph rows).any (verifyRankedPotential graph rows) then true
  else indexedStableOn graph cutoff rows

private theorem indexedStableWithPotentials_eq (graph : IndexedGraph) (rows : List Nat)
    (counted : Nat → Bool) :
    indexedStableWithPotentials graph rows counted =
      indexedStableOn graph (rows.filter counted).length rows := by
  unfold indexedStableWithPotentials
  simp only [List.countP_eq_length_filter]
  split
  next successful =>
    simp only [Bool.and_eq_true] at successful
    cases proposed : proposeRankedPotential graph rows with
    | none => simp only [proposed, Option.any_none, Bool.false_eq_true, and_false] at successful
    | some candidate =>
      have verified : verifyRankedPotential graph rows candidate = true := by
        simpa only [proposed, Option.any_some] using successful.2
      exact (verifiedRankedPotential_stabilizes graph rows counted candidate successful.1.2 verified).symm
  next => rfl

end Omega.Computability.ArchiveTables
