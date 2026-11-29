/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import OmegaMath.Computability.ArchiveClockObservationThreshold
import all OmegaMath.Computability.ArchiveClockFixedRate
import all OmegaMath.Computability.ArchiveClockObservationThreshold
import Init.Omega

/-! Omega original.

Compute directed clock distances from incoming edges, keeping one layer of
minimum weights for routes with at most the current number of edges.
-/

public section
namespace Omega.Computability.ArchiveTables.ArchivePhaseGraph

private inductive BoundedWeightedWalk {V : Type} (edge : V → V → Nat → Prop)
    (start : V) : Nat → Nat → V → Prop
  | nil : BoundedWeightedWalk edge start 0 0 start
  | keep {fuel w : Nat} {finish : V} :
      BoundedWeightedWalk edge start fuel w finish → BoundedWeightedWalk edge start (fuel+1) w finish
  | snoc {fuel w : Nat} {a b : V} {stepCost : Nat} :
      BoundedWeightedWalk edge start fuel w a → edge a b stepCost →
        BoundedWeightedWalk edge start (fuel+1) (w+stepCost) b

private theorem BoundedWeightedWalk.forget {V : Type} {edge : V → V → Nat → Prop}
    {a b : V} {fuel w : Nat} (path : BoundedWeightedWalk edge a fuel w b) :
    WeightedWalk edge a w b := by
  induction path with
  | nil => exact .nil
  | keep _ prior => exact prior
  | snoc _ link prior => exact .snoc prior link

private theorem BoundedWeightedWalk.pad {V : Type} {edge : V → V → Nat → Prop}
    {a b : V} {fuel w : Nat} (path : BoundedWeightedWalk edge a fuel w b) (extra : Nat) :
    BoundedWeightedWalk edge a (fuel+extra) w b := by
  induction extra with
  | zero => exact path
  | succ _ prior => exact .keep prior

private theorem SimpleWeightedWalk.bounded {V : Type} {edge : V → V → Nat → Prop}
    {a b : V} {w : Nat} {seen : List V} (path : SimpleWeightedWalk edge a w b seen) :
    BoundedWeightedWalk edge a (seen.length-1) w b := by
  induction path with
  | nil => exact .nil
  | @snoc n x y stepCost seen previous link _ prior =>
    have nonempty : 0 < seen.length := by cases previous <;> simp
    have size : (y :: seen).length-1 = (seen.length-1)+1 := by simp only [List.length_cons]; omega
    rw [size]
    exact .snoc prior link

private def directedArcs {n : Nat} (arcs : List (Fin n × Fin n × Nat))
    (finish : Fin n) : List (Fin n × Nat) :=
  arcs.filterMap fun (source, target, price) =>
    if target = finish then some (source, price) else none

private theorem directedArcs_mem {n : Nat} (arcs : List (Fin n × Fin n × Nat))
    (source finish : Fin n) (cost : Nat) :
    (source,cost) ∈ directedArcs arcs finish ↔ (source,finish,cost) ∈ arcs := by
  constructor
  · intro member
    obtain ⟨⟨a,b,w⟩, existsArc, mapped⟩ := List.mem_filterMap.mp member
    change (if b = finish then some (a,w) else none) = some (source,cost) at mapped
    split at mapped
    · rename_i target
      subst b
      cases Option.some.inj mapped
      exact existsArc
    · cases mapped
  · intro member
    exact List.mem_filterMap.mpr ⟨(source,finish,cost), member, by simp⟩

private def incomingTable {n : Nat} (arcs : List (Fin n × Fin n × Nat)) :
    Vector (List (Fin n × Nat)) n :=
  arcs.foldr (fun (source, target, price) rows =>
    rows.set target.val ((source, price) :: rows[target.val]) target.isLt) (Vector.replicate n [])

private theorem incomingTable_entry {n : Nat} (arcs : List (Fin n × Fin n × Nat))
    (finish : Fin n) : (incomingTable arcs)[finish.val] = directedArcs arcs finish := by
  induction arcs with
  | nil => simp [incomingTable, directedArcs]
  | cons head tail prior =>
    obtain ⟨source, target, price⟩ := head
    simp only [incomingTable, List.foldr_cons]
    change ((incomingTable tail).set target.val
      ((source, price) :: (incomingTable tail)[target.val]) target.isLt)[finish.val] = _
    by_cases same : target = finish
    · subst target
      rw [Vector.getElem_set_self, prior]
      simp [directedArcs]
    · have indices : target.val ≠ finish.val := fun eq => same (Fin.eq_of_val_eq eq)
      rw [Vector.getElem_set_ne _ _ indices, prior]
      simp [directedArcs, same]

private def sparsePass {n : Nat} (incoming : Vector (List (Fin n × Nat)) n)
    (previous : Vector (Option Nat) n) : Vector (Option Nat) n :=
  Vector.ofFn fun x =>
    let prices := incoming[x.val].filterMap fun (parent, stepCost) =>
      previous[parent.val].map (· + stepCost)
    (previous[x.val].toList ++ prices).min?

private def sparseDistances {n : Nat} (incoming : Vector (List (Fin n × Nat)) n)
    (start : Fin n) : Nat → Vector (Option Nat) n
  | 0 => Vector.ofFn fun x => if x = start then some 0 else none
  | budget+1 => sparsePass incoming (sparseDistances incoming start budget)

private theorem sparseDistances_successor {n : Nat}
    (incoming : Vector (List (Fin n × Nat)) n) (start : Fin n) (fuel : Nat) :
    sparseDistances incoming start (fuel+1) = sparsePass incoming (sparseDistances incoming start fuel) :=
  rfl

private def untilFixed {α : Type} [DecidableEq α] (step : α → α) : Nat → α → α
  | 0, state => state
  | fuel+1, state =>
    let next := step state
    if next = state then next else untilFixed step fuel next

private theorem untilFixed_eq_iterate {α : Type} [DecidableEq α] (step : α → α)
    (f : Nat → α) (successor : ∀ k, f (k+1) = step (f k)) (fuel offset : Nat) :
    untilFixed step fuel (f offset) = f (offset + fuel) := by
  induction fuel generalizing offset with
  | zero => rfl
  | succ fuel prior =>
    simp only [untilFixed, ← successor]
    split
    · rename_i fixed
      have future (k : Nat) : f (offset + k) = f offset := by
        induction k with
        | zero => rfl
        | succ k kPrior =>
          rw [Nat.add_succ, successor, kPrior, ← successor, fixed]
      exact fixed.trans (future (fuel+1)).symm
    · rw [prior, Nat.succ_add, Nat.add_succ]

private def sparseDistancesFast {n : Nat} (incoming : Vector (List (Fin n × Nat)) n)
    (start : Fin n) (budget : Nat) : Vector (Option Nat) n :=
  untilFixed (sparsePass incoming) budget (sparseDistances incoming start 0)

private theorem sparseDistancesFast_eq {n : Nat} (incoming : Vector (List (Fin n × Nat)) n)
    (start : Fin n) (budget : Nat) :
    sparseDistancesFast incoming start budget = sparseDistances incoming start budget := by
  unfold sparseDistancesFast
  simpa only [Nat.zero_add] using untilFixed_eq_iterate (sparsePass incoming)
    (sparseDistances incoming start) (sparseDistances_successor incoming start) budget 0

private theorem sparseDistances_bounded {n : Nat} {edge : Fin n → Fin n → Nat → Prop}
    (incoming : Vector (List (Fin n × Nat)) n)
    (enumerates : ∀ a b w, (a,w) ∈ incoming[b.val] ↔ edge a b w)
    (start finish : Fin n) (budget : Nat) :
    ExactMinimum (fun price => BoundedWeightedWalk edge start budget price finish)
      (sparseDistances incoming start budget)[finish.val] := by
  induction budget generalizing finish with
  | zero =>
    simp only [sparseDistances, Vector.getElem_ofFn]
    constructor
    · intro w found
      split at found
      · rename_i same
        change finish = start at same
        subst finish
        cases found
        exact .nil
      · cases found
    · intro w path
      cases path
      exact ⟨0, by simp, Nat.le_refl _⟩
  | succ fuel previous =>
    simp only [sparseDistances, sparsePass, Vector.getElem_ofFn]
    apply listMin_exact
    · intro w member
      rcases List.mem_append.mp member with earlier | moved
      · exact .keep ((previous finish).1 w (Option.mem_toList.mp earlier))
      · obtain ⟨⟨a,cost⟩, arc, computed⟩ := List.mem_filterMap.mp moved
        obtain ⟨price, init, rfl⟩ := Option.map_eq_some_iff.mp computed
        exact .snoc ((previous a).1 price init) ((enumerates a finish cost).1 arc)
    · intro w path
      cases path with
      | keep path =>
        obtain ⟨best, present, smaller⟩ := (previous finish).2 _ path
        exact ⟨best, List.mem_append_left _ (Option.mem_toList.mpr present), smaller⟩
      | @snoc _ old a _ cost path arc =>
        obtain ⟨best, present, smaller⟩ := (previous a).2 old path
        refine ⟨best+cost, List.mem_append_right _ (List.mem_filterMap.mpr ?_), Nat.add_le_add_right smaller _⟩
        exact ⟨(a,cost), (enumerates a finish cost).2 arc, by simp [present]⟩

private theorem sparseDistances_exact {n : Nat} {edge : Fin n → Fin n → Nat → Prop}
    (incoming : Vector (List (Fin n × Nat)) n)
    (enumerates : ∀ a b w, (a,w) ∈ incoming[b.val] ↔ edge a b w)
    (start finish : Fin n) :
    ExactMinimum (fun w => WeightedWalk edge start w finish)
      (sparseDistances incoming start (n-1))[finish.val] := by
  have bounded := sparseDistances_bounded incoming enumerates start finish (n-1)
  constructor
  · intro w found
    exact (bounded.1 w found).forget
  · intro w route
    obtain ⟨cost, seen, simple, cheap⟩ := route.removeCycles
    have cardinal : seen.length ≤ n := by
      have fits := simple.distinct.length_le_of_subset (fun v _ => List.mem_finRange v)
      simpa using fits
    have rooms : seen.length-1 ≤ n-1 := Nat.sub_le_sub_right cardinal 1
    have enlarged := simple.bounded.pad ((n-1)-(seen.length-1))
    rw [Nat.add_sub_of_le rooms] at enlarged
    obtain ⟨best, found, lower⟩ := bounded.2 cost enlarged
    exact ⟨best, found, Nat.le_trans lower cheap⟩

private def directedClockArcs (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (observed slack : Nat → Nat) : List (Fin (p+q) × Fin (p+q) × Nat) :=
  let obs := observationDistanceArcs p q hp hq observed
  let transposed := obs.map fun (a,b,w) => (b,a,w)
  let left := fun k => packPhase (leftAt p q hp k)
  let right := fun k => packPhase (rightAt p q hq k)
  let leftArcs := (List.finRange p).map fun i => (left (i.val+1), left i.val, slack i.val)
  let rightArcs := (List.finRange q).map fun i => (right (i.val+1), right i.val, slack i.val)
  (obs ++ transposed) ++ (leftArcs ++ rightArcs)

private theorem directedClockArcs_exact (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (observed slack : Nat → Nat) (a b : Fin (p+q)) (w : Nat) :
    (a,b,w) ∈ directedClockArcs p q hp hq observed slack ↔
      RateLimitedEdge p q hp hq observed slack slack (unpackPhase a) (unpackPhase b) w := by
  let obs := observationDistanceArcs p q hp hq observed
  let transposed := obs.map fun (x,y,cost) => (y,x,cost)
  let left := fun k => packPhase (leftAt p q hp k)
  let right := fun k => packPhase (rightAt p q hq k)
  let leftArcs := (List.finRange p).map fun i => (left (i.val+1), left i.val, slack i.val)
  let rightArcs := (List.finRange q).map fun i => (right (i.val+1), right i.val, slack i.val)
  let ar := unpackPhase a
  let br := unpackPhase b
  change (a,b,w) ∈ (obs ++ transposed) ++ (leftArcs ++ rightArcs) ↔ _
  simp only [List.mem_append]
  have transpose : (a,b,w) ∈ transposed ↔ (b,a,w) ∈ obs := by
    constructor
    · intro path
      obtain ⟨⟨x,y,cost⟩, earlier, equal⟩ := List.mem_map.mp path
      cases equal
      exact earlier
    · intro path
      exact List.mem_map.mpr ⟨(b,a,w), path, rfl⟩
  rw [transpose]
  change (UndirectedWeightedArcs obs a b w ∨ ((a,b,w) ∈ leftArcs ∨ (a,b,w) ∈ rightArcs)) ↔ _
  rw [observationDistanceArcs_exact]
  have leftMatch :
      (a,b,w) ∈ leftArcs ↔
        ∃ k, k < p ∧ ar = leftAt p q hp (k+1) ∧ br = leftAt p q hp k ∧ w = slack k := by
    constructor
    · intro link
      obtain ⟨index, _, equal⟩ := List.mem_map.mp link
      cases equal
      exact ⟨index.val, index.isLt, unpack_pack_phase _, unpack_pack_phase _, rfl⟩
    · rintro ⟨k, inside, before, after, rfl⟩
      refine List.mem_map.mpr ⟨⟨k,inside⟩, List.mem_finRange _, ?_⟩
      dsimp [left, ar, br] at *
      rw [← before, ← after, pack_unpack_phase, pack_unpack_phase]
  have rightMatch :
      (a,b,w) ∈ rightArcs ↔
        ∃ k, k < q ∧ ar = rightAt p q hq (k+1) ∧ br = rightAt p q hq k ∧ w = slack k := by
    constructor
    · intro link
      obtain ⟨index, _, equal⟩ := List.mem_map.mp link
      cases equal
      exact ⟨index.val, index.isLt, unpack_pack_phase _, unpack_pack_phase _, rfl⟩
    · rintro ⟨k, inside, before, after, rfl⟩
      refine List.mem_map.mpr ⟨⟨k,inside⟩, List.mem_finRange _, ?_⟩
      dsimp [right, ar, br] at *
      rw [← before, ← after, pack_unpack_phase, pack_unpack_phase]
  rw [leftMatch, rightMatch]
  simp only [ObservationOnlyEdge, RateLimitedEdge, ar, br, or_assoc]

def sparseObservationRationalGap (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (d extra : Nat) (observed : Nat → Nat) (tick : Nat) : Option Nat :=
  let slack := fixedRateSlack d (d + extra)
  let arcs := directedClockArcs p q hp hq observed slack
  let incoming := incomingTable arcs
  let a := packPhase (rightAt p q hq tick)
  let b := packPhase (leftAt p q hp tick)
  (sparseDistancesFast incoming a (p+q-1))[b.val]

theorem sparseObservationRationalGap_exact (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (d extra : Nat) (observed : Nat → Nat) (tick : Nat) :
    let a := rightAt p q hq tick
    let b := leftAt p q hp tick
    let slack := fixedRateSlack d (d + extra)
    let edge := RateLimitedEdge p q hp hq observed slack slack
    ExactMinimum (fun w => WeightedWalk edge a w b)
      (sparseObservationRationalGap p q hp hq d extra observed tick) := by
  dsimp only
  let slack := fixedRateSlack d (d + extra)
  let arcs := directedClockArcs p q hp hq observed slack
  let incoming := incomingTable arcs
  let a := rightAt p q hq tick
  let b := leftAt p q hp tick
  let edge := RateLimitedEdge p q hp hq observed slack slack
  let indexed (x y : Fin (p+q)) (w : Nat) := edge (unpackPhase x) (unpackPhase y) w
  have enumerates (x y : Fin (p+q)) (cost : Nat) : (x,cost) ∈ incoming[y.val] ↔ indexed x y cost := by
    simp only [incoming, incomingTable_entry]
    exact (directedArcs_mem arcs x y cost).trans (directedClockArcs_exact p q hp hq observed slack x y cost)
  have table := sparseDistances_exact incoming enumerates (packPhase a) (packPhase b)
  unfold sparseObservationRationalGap
  dsimp only
  rw [sparseDistancesFast_eq]
  constructor
  · intro w computed
    have lifted := (table.1 w computed).mapVertices unpackPhase (target := edge) (fun _ _ _ h => h)
    simpa only [unpack_pack_phase] using lifted
  · intro w path
    exact table.2 w (path.mapVertices packPhase (source := edge) (target := indexed) (by
      intro x y cost link
      simpa [indexed, unpack_pack_phase] using link))

end Omega.Computability.ArchiveTables.ArchivePhaseGraph
