/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import OmegaMath.Computability.ArchiveClockSparsePaths
public import OmegaMath.Computability.ArchiveClockGcdSaturation
import all OmegaMath.Computability.ArchiveClockObservationThreshold
import all OmegaMath.Computability.ArchiveClockSparsePaths
import all OmegaMath.Computability.ArchiveClockBidirectional
import all OmegaMath.Computability.ArchiveClockFixedRate
import Init.Omega

/-! Omega original.

Search a certified interval for the first excess numerator whose directed
clock distance reaches the observation-only bound.
-/

public section
namespace Omega.Computability.ArchiveTables.ArchivePhaseGraph

private def firstPassing (check : Nat → Bool) (lo hi : Nat) : Nat :=
  if lo < hi then
    let mid := lo + (hi-lo)/2
    if check mid then firstPassing check lo mid else firstPassing check (mid+1) hi
  else lo
termination_by hi-lo
decreasing_by all_goals omega

private theorem firstPassing_exact (check : Nat → Bool) (target : Nat)
    (correct : ∀ z, check z = true ↔ target ≤ z) (lo hi : Nat)
    (above : lo ≤ target) (below : target ≤ hi) :
    firstPassing check lo hi = target := by
  rw [firstPassing]
  split
  · let mid := lo + (hi-lo)/2
    change (if check mid then firstPassing check lo mid else firstPassing check (mid+1) hi) = target
    split
    · rename_i fires
      exact firstPassing_exact check target correct lo mid above ((correct mid).1 fires)
    · rename_i misses
      have larger : mid < target := Nat.lt_of_not_ge (fun fits => misses ((correct mid).2 fits))
      exact firstPassing_exact check target correct (mid+1) hi (Nat.succ_le_of_lt larger) below
  · omega
termination_by hi-lo
decreasing_by all_goals omega

private def directObservationArcs {n : Nat} (arcs : List (Fin n × Fin n × Nat)) :=
  arcs ++ arcs.map fun (a,b,w) => (b,a,w)

private theorem directObservationArcs_exact {n : Nat} (arcs : List (Fin n × Fin n × Nat))
    (a b : Fin n) (w : Nat) :
    (a,b,w) ∈ directObservationArcs arcs ↔ UndirectedWeightedArcs arcs a b w := by
  unfold directObservationArcs UndirectedWeightedArcs
  rw [List.mem_append]
  constructor
  · rintro (forward | backward)
    · exact Or.inl forward
    · obtain ⟨⟨x,y,price⟩, here, equal⟩ := List.mem_map.mp backward
      cases equal
      exact Or.inr here
  · rintro (forward | backward)
    · exact Or.inl forward
    · exact Or.inr (List.mem_map.mpr ⟨(b,a,w), backward, rfl⟩)

private def sparseObservationBound (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (obs : Nat → Nat) (tick : Nat) : Option Nat :=
  let arcs := directObservationArcs (observationDistanceArcs p q hp hq obs)
  let incoming := incomingTable arcs
  let a := packPhase (rightAt p q hq tick)
  let b := packPhase (leftAt p q hp tick)
  (sparseDistancesFast incoming a (p+q-1))[b.val]

private theorem sparseObservationBound_exact (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (obs : Nat → Nat) (tick : Nat) :
    ExactMinimum (fun w => WeightedWalk (ObservationOnlyEdge p q hp hq obs)
      (rightAt p q hq tick) w (leftAt p q hp tick)) (sparseObservationBound p q hp hq obs tick) := by
  let base := observationDistanceArcs p q hp hq obs
  let arcs := directObservationArcs base
  let incoming := incomingTable arcs
  let a := rightAt p q hq tick
  let b := leftAt p q hp tick
  let edge := ObservationOnlyEdge p q hp hq obs
  let indexed (x y : Fin (p+q)) (w : Nat) := edge (unpackPhase x) (unpackPhase y) w
  have enumerates (x y : Fin (p+q)) (w : Nat) : (x,w) ∈ incoming[y.val] ↔ indexed x y w := by
    rw [show incoming[y.val] = directedArcs arcs y from incomingTable_entry arcs y]
    exact (directedArcs_mem arcs x y w).trans ((directObservationArcs_exact base x y w).trans
      (observationDistanceArcs_exact p q hp hq obs x y w))
  have table := sparseDistances_exact incoming enumerates (packPhase a) (packPhase b)
  unfold sparseObservationBound
  dsimp only
  rw [sparseDistancesFast_eq]
  constructor
  · intro w found
    have path := (table.1 w found).mapVertices unpackPhase (target := edge) (fun _ _ _ h => h)
    simpa only [unpack_pack_phase] using path
  · intro w walk
    exact table.2 w (walk.mapVertices packPhase (target := indexed) (by
      intro x y cost link
      simpa [indexed, unpack_pack_phase] using link))

/-- Compute the observation bound and least excess numerator by binary
search. The positive denominator must divide both periods. -/
def observationRationalThresholdSparse (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (d : Nat) (obs : Nat → Nat) (tick : Nat) : Option (Nat × Nat) :=
  (sparseObservationBound p q hp hq (fun k => d*obs k) tick).map fun weight =>
    let bound := weight/d
    let check := fun e => sparseObservationRationalGap p q hp hq d e obs tick == some bound
    (bound, firstPassing check 0 (requiredNumeratorExcess bound 0 (p.gcd q/d)))

/-- The sparse search gives the same bound and exact threshold as the
cycle-block computation for every admissible denominator. -/
theorem observationRationalThresholdSparse_eq (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (d : Nat) (hd : 0 < d) (pd : d ∣ p) (qd : d ∣ q)
    (obs : Nat → Nat) (tick : Nat) :
    observationRationalThresholdSparse p q hp hq d obs tick = observationRationalThreshold p q hp hq d obs tick := by
  obtain ⟨bound,target,original,threshold⟩ :=
    observationRationalThreshold_exact p q hp hq d hd pd qd obs tick
  let cap := fun k => d*obs k
  let a := rightAt p q hq tick
  let b := leftAt p q hp tick
  let rate := p.gcd q/d
  let check := fun e => sparseObservationRationalGap p q hp hq d e obs tick == some bound
  have fromObs := observationRationalThreshold_bound p q hp hq d hd obs tick bound target original
  have sparseObs := sparseObservationBound_exact p q hp hq cap tick
  obtain ⟨w,sparseFound,sparseLe⟩ := sparseObs.2 _ fromObs.1
  have otherLe := fromObs.2 w (sparseObs.1 w sparseFound)
  rw [Nat.le_antisymm sparseLe otherLe] at sparseFound
  have sound (e : Nat) : check e = true ↔ target ≤ e := by
    let slack := fixedRateSlack d (d+e)
    let edge := RateLimitedEdge p q hp hq obs slack slack
    let shortest := WeightedWalk edge a bound b ∧ ∀ w, WeightedWalk edge a w b → bound ≤ w
    have sparse := sparseObservationRationalGap_exact p q hp hq d e obs tick
    change (sparseObservationRationalGap p q hp hq d e obs tick == some bound) = true ↔ target ≤ e
    rw [beq_iff_eq]
    have exactValue : sparseObservationRationalGap p q hp hq d e obs tick = some bound ↔ shortest := by
      constructor
      · intro found
        refine ⟨sparse.1 _ found, ?_⟩
        intro w path
        obtain ⟨best, same, low⟩ := sparse.2 _ path
        rw [found] at same
        simpa only [← Option.some.inj same] using low
      · rintro ⟨path, minimal⟩
        obtain ⟨best, found, low⟩ := sparse.2 _ path
        exact Nat.le_antisymm low (minimal _ (sparse.1 _ found)) ▸ found
    exact exactValue.trans (threshold e).symm
  have ratePos : 0 < rate := by
    change 1 ≤ p.gcd q / d
    rw [Nat.le_div_iff_mul_le hd, Nat.one_mul]
    exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left q hp) (Nat.dvd_gcd pd qd)
  let upper := requiredNumeratorExcess bound 0 rate
  have upperEnough : bound ≤ rate*upper := by
    simpa only [Nat.sub_zero] using
      (requiredNumeratorExcess_le_iff bound 0 rate upper ratePos).1 (Nat.le_refl _)
  have bounded : target ≤ upper := (threshold upper).2
    (rationalGap_saturation_at_gcd_rate p q hp hq d upper bound hd pd qd obs tick
      fromObs.1 fromObs.2 upperEnough)
  rw [original]
  change (sparseObservationBound p q hp hq cap tick).map _ = _
  rw [sparseFound]
  simp only [Option.map_some, Nat.mul_div_cancel_left _ hd]
  rw [firstPassing_exact check target sound 0 upper (Nat.zero_le _) bounded]

end Omega.Computability.ArchiveTables.ArchivePhaseGraph
