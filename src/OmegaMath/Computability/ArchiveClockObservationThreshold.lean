/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import OmegaMath.Computability.ArchiveClockFixedRate
import all OmegaMath.Computability.ArchiveClockFixedRate
import all OmegaMath.Computability.ArchiveClockObservedPhaseGraph
import Init.Data.List.FinRange
import Init.Data.Vector.Lemmas
import Init.Omega

public section
namespace Omega.Computability.ArchiveTables.ArchivePhaseGraph

private def IdentityEdge {V : Type} (a b : V) (weight : Nat) : Prop := a = b ∧ weight = 0

private theorem identityWalk_iff {V : Type} (a b : V) (weight : Nat) :
    WeightedWalk IdentityEdge a weight b ↔ a = b ∧ weight = 0 := by
  constructor
  · intro path
    induction path with
    | nil => exact ⟨rfl,rfl⟩
    | snoc _ edge previous =>
      obtain ⟨rfl,rfl⟩ := edge
      obtain ⟨rfl,rfl⟩ := previous
      exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact .nil

private def PaddedEdge {V : Type} (edge : V → V → Nat → Prop) (a b : V) (weight : Nat) : Prop :=
  edge a b weight ∨ IdentityEdge a b weight

private theorem purge_padding {V : Type} {edge : V → V → Nat → Prop} {start finish : V} {w k : Nat}
    (path : CountedWalk IdentityEdge (PaddedEdge edge) start w k finish) :
    WeightedWalk edge start w finish := by
  induction path with
  | nil => exact .nil
  | constant _ edge prior =>
    obtain ⟨rfl,rfl⟩ := edge
    exact Nat.add_zero _ ▸ prior
  | growing _ step prior =>
    rcases step with actual | ⟨rfl,rfl⟩
    · exact .snoc prior actual
    · exact Nat.add_zero _ ▸ prior

private theorem SimpleWeightedWalk.toPadded {V : Type} {edge : V → V → Nat → Prop}
    {start finish : V} {w : Nat} {seen : List V}
    (path : SimpleWeightedWalk edge start w finish seen) :
    ∃ count, CountedWalk IdentityEdge (PaddedEdge edge) start w count finish ∧ count+1 = seen.length := by
  induction path with
  | nil => exact ⟨0,.nil,rfl⟩
  | snoc _ arc _ prior =>
    obtain ⟨k, trace, size⟩ := prior
    exact ⟨k+1, .growing trace (Or.inl arc), by simp; omega⟩

private theorem add_padding {V : Type} {edge : V → V → Nat → Prop}
    {start finish : V} {w count : Nat}
    (path : CountedWalk IdentityEdge (PaddedEdge edge) start w count finish) (extra : Nat) :
    CountedWalk IdentityEdge (PaddedEdge edge) start w (count+extra) finish := by
  induction extra with
  | zero => exact path
  | succ more prior =>
    have extension : CountedWalk IdentityEdge (PaddedEdge edge) start (w+0)
        ((count+more)+1) finish := .growing prior (Or.inr ⟨rfl,rfl⟩)
    simpa only [Nat.add_zero, Nat.add_succ] using extension

private theorem bounded_padded_walk {n : Nat} {edge : Fin n → Fin n → Nat → Prop}
    {start finish : Fin n} {w : Nat} (path : WeightedWalk edge start w finish) :
    ∃ best, CountedWalk IdentityEdge (PaddedEdge edge) start best (n-1) finish ∧ best ≤ w := by
  obtain ⟨best, seen, simple, bound⟩ := path.removeCycles
  obtain ⟨count, trace, size⟩ := simple.toPadded
  have lengthBound := simple.distinct.length_le_of_subset (fun v _ => List.mem_finRange v)
  rw [List.length_finRange] at lengthBound
  have fits : count ≤ n-1 := by omega
  have route := add_padding trace (n-1-count)
  have countEq : count+(n-1-count)=n-1 := by omega
  exact ⟨best, countEq ▸ route, bound⟩

private def finiteDistanceTable {n : Nat} (arcs : List (Fin n × Fin n × Nat))
    (start : Fin n) : Vector (Option Nat) n :=
  let padded := arcs ++ (List.finRange n).map (fun v => (v,v,0))
  countedWalkLayerTable padded (fun a b => if a = b then some 0 else none) start (n-1)

private theorem finiteDistanceTable_exact {n : Nat} {edge : Fin n → Fin n → Nat → Prop}
    (arcs : List (Fin n × Fin n × Nat)) (enumerates : ∀ a b w, (a,b,w) ∈ arcs ↔ edge a b w)
    (start finish : Fin n) :
    ExactMinimum (fun w => WeightedWalk edge start w finish) (finiteDistanceTable arcs start)[finish.val] := by
  let padded := arcs ++ (List.finRange n).map (fun v => (v,v,0))
  have paddedExact (a b : Fin n) (w : Nat) : (a,b,w) ∈ padded ↔ PaddedEdge edge a b w := by
    simp only [padded, List.mem_append, enumerates]
    refine or_congr_right ?_
    constructor
    · intro member
      obtain ⟨v, _, eq⟩ := List.mem_map.mp member
      cases eq
      exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩
      exact List.mem_map.mpr ⟨a,List.mem_finRange a,rfl⟩
  let identityCost (a b : Fin n) : Option Nat := if a = b then some 0 else none
  have identityExact (a b : Fin n) : ExactMinimum (fun w => WeightedWalk IdentityEdge a w b)
      (identityCost a b) := by
    constructor
    · intro w found
      apply (identityWalk_iff a b w).2
      unfold identityCost at found
      split at found
      · rename_i same
        exact ⟨same,(Option.some.inj found).symm⟩
      · cases found
    · intro w route
      obtain ⟨rfl,rfl⟩ := (identityWalk_iff a b w).1 route
      exact ⟨0, by simp [identityCost], Nat.le_refl _⟩
  obtain ⟨valid, least⟩ := countedWalkLayerTable_exact padded paddedExact identityCost identityExact
    start finish (n-1)
  constructor
  · intro w found
    exact purge_padding (valid w found)
  · intro w route
    obtain ⟨best, padded, lower⟩ := bounded_padded_walk route
    obtain ⟨answer, found, smallest⟩ := least best padded
    exact ⟨answer,found,Nat.le_trans smallest lower⟩

private def observationDistanceArcs (p q : Nat) (hp : 0 < p) (hq : 0 < q) (cap : Nat → Nat) :
    List (Fin (p+q) × Fin (p+q) × Nat) :=
  let left := fun k => packPhase (leftAt p q hp k)
  let right := fun k => packPhase (rightAt p q hq k)
  let ticks := List.range (p+q-Nat.gcd p q)
  (ticks.map fun k => (left k, right k, cap k)) ++
    (ticks.map fun k => (right k, left k, cap k)) ++
    [(left 0,right 0,0),(right 0,left 0,0)]

private theorem observationDistanceArcs_exact (p q : Nat) (hp : 0 < p) (hq : 0 < q) (cap : Nat → Nat)
    (a b : Fin (p+q)) (weight : Nat) :
    (a,b,weight) ∈ observationDistanceArcs p q hp hq cap ↔
      ObservationOnlyEdge p q hp hq cap (unpackPhase a) (unpackPhase b) weight := by
  constructor
  · intro member
    simp only [observationDistanceArcs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with (forward | reverse) | first | second
    · obtain ⟨k, known, equal⟩ := List.mem_map.mp forward
      cases equal
      exact Or.inl ⟨k,List.mem_range.mp known,rfl,Or.inl ⟨unpack_pack_phase _,unpack_pack_phase _⟩⟩
    · obtain ⟨k, known, equal⟩ := List.mem_map.mp reverse
      cases equal
      exact Or.inl ⟨k,List.mem_range.mp known,rfl,Or.inr ⟨unpack_pack_phase _,unpack_pack_phase _⟩⟩
    · cases first
      exact Or.inr (Or.inl ⟨unpack_pack_phase _,unpack_pack_phase _,rfl⟩)
    · cases second
      exact Or.inr (Or.inr ⟨unpack_pack_phase _,unpack_pack_phase _,rfl⟩)
  · rintro (⟨k,known,rfl,⟨forward,reverse⟩ | ⟨reverse,forward⟩⟩ |
        ⟨forward,reverse,rfl⟩ | ⟨reverse,forward,rfl⟩)
    · simp only [observationDistanceArcs, List.mem_append]
      exact Or.inl (Or.inl (List.mem_map.mpr ⟨k,List.mem_range.mpr known,by
        rw [← forward, ← reverse, pack_unpack_phase, pack_unpack_phase]⟩))
    · simp only [observationDistanceArcs, List.mem_append]
      exact Or.inl (Or.inr (List.mem_map.mpr ⟨k,List.mem_range.mpr known,by
        rw [← forward, ← reverse, pack_unpack_phase, pack_unpack_phase]⟩))
    · simp only [observationDistanceArcs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      exact Or.inr (Or.inl (by rw [← forward, ← reverse, pack_unpack_phase, pack_unpack_phase]))
    · simp only [observationDistanceArcs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      exact Or.inr (Or.inr (by rw [← reverse, ← forward, pack_unpack_phase, pack_unpack_phase]))

private def observationDistanceTable (p q : Nat) (hp : 0 < p) (hq : 0 < q) (cap : Nat → Nat) :
    Vector (Vector (Option Nat) (p+q)) (p+q) :=
  let arcs := observationDistanceArcs p q hp hq cap
  Vector.ofFn (finiteDistanceTable arcs)

private def observationDistance (p q : Nat) (hp : 0 < p) (hq : 0 < q) (cap : Nat → Nat)
    (a b : Phase p q) : Option Nat :=
  (observationDistanceTable p q hp hq cap)[(packPhase a).val][(packPhase b).val]

private theorem observationDistance_exact (p q : Nat) (hp : 0 < p) (hq : 0 < q) (cap : Nat → Nat)
    (a b : Phase p q) :
    ExactMinimum (fun w => WeightedWalk (ObservationOnlyEdge p q hp hq cap) a w b)
      (observationDistance p q hp hq cap a b) := by
  let edge := ObservationOnlyEdge p q hp hq cap
  let indexed (x y : Fin (p+q)) (w : Nat) := edge (unpackPhase x) (unpackPhase y) w
  obtain ⟨valid, minimum⟩ := finiteDistanceTable_exact
    (edge := indexed) (observationDistanceArcs p q hp hq cap)
    (observationDistanceArcs_exact p q hp hq cap) (packPhase a) (packPhase b)
  simp only [observationDistance, observationDistanceTable, Vector.getElem_ofFn]
  constructor
  · intro w found
    have path := (valid w found).mapVertices unpackPhase (target := edge) (fun _ _ _ step => step)
    simpa only [unpack_pack_phase] using path
  · intro w path
    apply minimum w
    apply path.mapVertices packPhase
    intro x y cost arc
    simpa [indexed,unpack_pack_phase] using arc

private theorem observation_walk_reverse_weighted (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (cap : Nat → Nat) {a b : Phase p q} {length : Nat}
    (walk : Walk (ObservedEdge p q hp hq) a length b) :
    ∃ weight, WeightedWalk (ObservationOnlyEdge p q hp hq cap) b weight a := by
  induction walk with
  | nil => exact ⟨0,.nil⟩
  | @snoc n x y _ edge prior =>
    obtain ⟨w, remaining⟩ := prior
    obtain ⟨k, inside, direction⟩ := observedEdge_symm p q hp hq x y edge
    have backward : ObservationOnlyEdge p q hp hq cap y x (cap k) :=
      Or.inl ⟨k,inside,rfl,direction⟩
    have one : WeightedWalk (ObservationOnlyEdge p q hp hq cap) y (cap k) x := by
      simpa only [Nat.zero_add] using WeightedWalk.snoc WeightedWalk.nil backward
    exact ⟨cap k+w,one.append remaining⟩

private theorem scaledObservationWeight_dvd (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (d : Nat) (observed : Nat → Nat) {a b : Phase p q} {w : Nat}
    (path : WeightedWalk (ObservationOnlyEdge p q hp hq (fun k => d*observed k)) a w b) :
    d ∣ w := by
  induction path with
  | nil => exact Nat.dvd_zero d
  | snoc _ edge prior =>
    apply Nat.dvd_add prior
    rcases edge with ⟨k,_,rfl,_⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
    · exact Nat.dvd_mul_right d (observed k)
    · exact Nat.dvd_zero d
    · exact Nat.dvd_zero d

/-- Return the observation bound and least excess numerator for a
common mean of the form `1 + excess / d`. -/
def observationRationalThreshold (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (d : Nat) (observed : Nat → Nat) (tick : Nat) : Option (Nat × Nat) :=
  let table := observationDistanceTable p q hp hq (fun k => d*observed k)
  let costs := fun a b => table[(packPhase a).val][(packPhase b).val]
  (costs (rightAt p q hq tick) (leftAt p q hp tick)).map fun weight =>
    let bound := weight / d
    (bound, rationalSaturationExcess p q hp hq d costs tick bound)

/-- Compute the exact threshold directly from the observed allowances. -/
theorem observationRationalThreshold_exact (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (d : Nat) (hd : 0 < d) (pDiv : d ∣ p) (qDiv : d ∣ q)
    (observed : Nat → Nat) (tick : Nat) :
    ∃ bound excess, observationRationalThreshold p q hp hq d observed tick = some (bound,excess) ∧
      (∀ extra, let slack := fixedRateSlack d (d+extra)
        let edge := RateLimitedEdge p q hp hq observed slack slack
        excess ≤ extra ↔ WeightedWalk edge (rightAt p q hq tick) bound (leftAt p q hp tick) ∧
          ∀ n, WeightedWalk edge (rightAt p q hq tick) n (leftAt p q hp tick) → bound ≤ n) := by
  let cap := fun k => d*observed k
  let costs := observationDistance p q hp hq cap
  let start := rightAt p q hq tick
  let finish := leftAt p q hp tick
  have spec := observationDistance_exact p q hp hq cap
  obtain ⟨steps, walk⟩ := observedPhase_pair_connected p q hp hq tick
  obtain ⟨cost, observedPath⟩ := observation_walk_reverse_weighted p q hp hq cap walk
  obtain ⟨weight, found, _⟩ := (spec start finish).2 cost observedPath
  have exactPath := (spec start finish).1 _ found
  obtain ⟨bound,rfl⟩ := scaledObservationWeight_dvd p q hp hq d observed exactPath
  let excess := rationalSaturationExcess p q hp hq d costs tick bound
  refine ⟨bound,excess,?_,?_⟩
  · change (costs start finish).map _ = _
    have result : costs start finish = some (d*bound) := found
    rw [result]
    simp only [Option.map_some, Nat.mul_div_cancel_left _ hd, excess]
    rfl
  · intro extra
    exact rationalSaturationExcess_exact p q hp hq d hd pDiv qDiv observed costs spec tick bound extra found

end Omega.Computability.ArchiveTables.ArchivePhaseGraph
