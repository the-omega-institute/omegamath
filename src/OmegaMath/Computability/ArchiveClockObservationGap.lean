/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import OmegaMath.Computability.ArchiveClockObservationThreshold
import all OmegaMath.Computability.ArchiveClockObservationThreshold
import all OmegaMath.Computability.ArchiveClockFixedRate
import all OmegaMath.Computability.ArchiveClockSparsePaths
import Init.Omega

/-! Omega original.

For a fixed rational mean, compute the exact signed gap by evaluating the
minimum-weight routes with each feasible number of cycle-edge blocks.
-/

public section
namespace Omega.Computability.ArchiveTables.ArchivePhaseGraph

private def rationalGapLayers (p q : Nat) (hp : 0 < p) (hq : 0 < q) (d : Nat)
    (costs : Phase p q → Phase p q → Option Nat) (tick : Nat) : List (Nat × Nat) :=
  let a := packPhase (rightAt p q hq tick)
  let b := packPhase (leftAt p q hp tick)
  let indexed := fun u v => costs (unpackPhase u) (unpackPhase v)
  let arcs := unitCycleArcs p q hp hq
  let initial := countedWalkLayerTable arcs indexed a 0
  collectLayerPrices arcs indexed b d ((p + q - 1) / d) 0 initial

private def rationalGapCandidates (p q : Nat) (hp : 0 < p) (hq : 0 < q) (d extra : Nat)
    (costs : Phase p q → Phase p q → Option Nat) (tick bound : Nat) : List Nat :=
  bound :: (rationalGapLayers p q hp hq d costs tick).map
    (fun (baseline, blocks) => baseline + blocks * extra)

private theorem rationalGapCandidates_exact
    (p q : Nat) (hp : 0 < p) (hq : 0 < q) (d extra : Nat)
    (hd : 0 < d) (pd : d ∣ p) (qd : d ∣ q) (obs : Nat → Nat)
    (costs : Phase p q → Phase p q → Option Nat)
    (checked : ∀ a b, ExactMinimum
      (fun w => WeightedWalk (ObservationOnlyEdge p q hp hq (fun k => d * obs k)) a w b) (costs a b))
    (tick bound : Nat)
    (found : costs (rightAt p q hq tick) (leftAt p q hp tick) = some (d * bound)) :
    let a := rightAt p q hq tick
    let b := leftAt p q hp tick
    let slack := fixedRateSlack d (d + extra)
    let raw := RateLimitedEdge p q hp hq obs slack slack
    ExactMinimum (fun w => WeightedWalk raw a w b)
      (rationalGapCandidates p q hp hq d extra costs tick bound).min? := by
  dsimp only
  let a := rightAt p q hq tick
  let b := leftAt p q hp tick
  let cap := fun k => d * obs k
  let fixed := ObservationOnlyEdge p q hp hq cap
  let step := BaselineStepEdge p q hp hq 1 1
  let arcs := unitCycleArcs p q hp hq
  let indexed := fun u v => costs (unpackPhase u) (unpackPhase v)
  let rows := (p + q - 1) / d
  let initial := countedWalkLayerTable arcs indexed (packPhase a) 0
  let layers := collectLayerPrices arcs indexed (packPhase b) d rows 0 initial
  let slack := fixedRateSlack d (d + extra)
  let raw := RateLimitedEdge p q hp hq obs slack slack
  let uniform := RateLimitedEdge p q hp hq cap (fun _ => extra) (fun _ => extra)
  have shifted : uniform = ShiftedEdge fixed step extra := by
    have eq := rateLimited_eq_shifted p q hp hq cap 1 1 extra (by omega) (by omega)
    have unit : fixedRateSlack 1 (1 + 1 * extra) = fun _ => extra := by
      rw [Nat.one_mul]
      exact funext (unit_slack extra)
    simpa only [unit] using eq
  have lift := rational_clock_walk_scaled p q hp hq d extra hd pd qd obs tick
  have convert (cost : Nat) (path : WeightedWalk uniform a (d * cost) b) :
      WeightedWalk raw a cost b := by
    obtain ⟨w, useful, eq⟩ := lift.2 _ path
    exact ((Nat.mul_right_inj (Nat.ne_of_gt hd)).mp eq).symm ▸ useful
  have evaluate {base blocks : Nat}
      (walk : CountedWalk fixed step a (d*base) (d*blocks) b) :
      WeightedWalk raw a (base + blocks*extra) b := by
    apply convert
    rw [shifted, Nat.mul_add, ← Nat.mul_assoc]
    exact walk.evaluate extra
  let price (k : Nat) := (scaledCountedWalkCosts p q hp hq costs a b (d*k)).map (· / d)
  have inLayers (base blocks : Nat) :
      (base,blocks) ∈ layers ↔ 0 < blocks ∧ d*blocks < p+q ∧ price blocks = some base := by
    have within : blocks ≤ rows ↔ d*blocks < p+q := by
      change blocks ≤ (p+q-1)/d ↔ _
      rw [Nat.le_div_iff_mul_le hd, Nat.mul_comm blocks d]
      omega
    simpa only [Nat.mul_zero, Nat.zero_add, within, price, scaledCountedWalkCosts, layers,
      initial, rows, arcs, indexed] using
      (collectLayerPrices_mem arcs indexed (packPhase a) (packPhase b) d rows 0 base blocks)
  have layerExact (blocks : Nat) :=
    unscaledCountedWalkCosts_exact p q hp hq d hd obs costs checked a b blocks
  change ExactMinimum (fun w => WeightedWalk raw a w b)
    (bound :: layers.map (fun (base, blocks) => base + blocks * extra)).min?
  apply listMin_exact
  · intro w member
    rcases List.mem_cons.mp member with equal | later
    · subst w
      apply convert
      rw [shifted]
      exact ((checked a b).1 _ found).mapVertices id (fun _ _ _ h => Or.inl h)
    · obtain ⟨⟨base, blocks⟩, chosen, rfl⟩ := List.mem_map.mp later
      exact evaluate ((layerExact blocks).1 base ((inLayers base blocks).1 chosen).2.2)
  · intro w path
    have scaledPath := lift.1 _ path
    change WeightedWalk uniform a (d*w) b at scaledPath
    rw [shifted] at scaledPath
    let cover : List (Phase p q) := (List.finRange p).map Sum.inl ++ (List.finRange q).map Sum.inr
    have covers (x : Phase p q) : x ∈ cover := by
      cases x with
      | inl i => exact List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
      | inr j => exact List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
    obtain ⟨cost, count, walk, cheap, small⟩ :=
      scaledPath.exists_short_counted cover covers (fun _ _ _ h => h)
    have size : cover.length = p+q := by simp [cover]
    rw [size] at small
    obtain ⟨base, rfl⟩ := scaled_base_divisible p q hp hq d obs walk
    obtain ⟨blocks, rfl⟩ := scaled_query_step_count_divisible p q hp hq d hd pd qd obs tick walk
    have noMore : base + blocks * extra ≤ w := by
      apply Nat.le_of_mul_le_mul_left (c := d) _ hd
      simpa only [Nat.mul_add, Nat.mul_assoc] using cheap
    by_cases positive : 0 < blocks
    · obtain ⟨better, layer, below⟩ := (layerExact blocks).2 _ walk
      refine ⟨better + blocks * extra, List.mem_cons_of_mem _ (List.mem_map.mpr ?_), ?_⟩
      · exact ⟨(better,blocks), (inLayers better blocks).2 ⟨positive, small, layer⟩, rfl⟩
      · exact Nat.le_trans (Nat.add_le_add_right below _) noMore
    · have zero : blocks = 0 := by omega
      subst blocks
      have noStep : CountedWalk fixed step a (d*base) 0 b := by
        simpa only [Nat.mul_zero] using walk
      obtain ⟨best, minFound, below⟩ := (checked a b).2 _ (CountedWalk.noStep_iff.mp noStep)
      rw [found] at minFound
      have low := Nat.le_of_mul_le_mul_left (c := d)
        (by simpa only [← Option.some.inj minFound] using below) hd
      exact ⟨bound, List.mem_cons_self, Nat.le_trans low (by simpa only [Nat.zero_mul, Nat.add_zero] using noMore)⟩

private def scanGapLayers {n : Nat} (arcs : List (Fin n × Fin n × Nat))
    (dist : Fin n → Fin n → Option Nat) (finish : Fin n) (d extra : Nat) :
    Nat → Nat → Vector (Option Nat) n → Nat → Nat
  | 0, _, _, best => best
  | rows + 1, block, table, best =>
    if best ≤ (block + 1) * extra then best
    else
      let next := advanceLayerTable arcs dist table d
      let updated := match next[finish.val] with
        | none => best
        | some weight => min best (weight / d + (block + 1) * extra)
      scanGapLayers arcs dist finish d extra rows (block + 1) next updated

private theorem min_cons_swap (best candidate : Nat) (rest : List Nat) :
    (min best candidate :: rest).min? = (best :: candidate :: rest).min? := by
  rw [List.min?_cons, List.min?_cons (x := best), List.min?_cons (x := candidate)]
  cases rest.min? <;> simp [Nat.min_assoc]

private theorem scanGapLayers_eq {n : Nat} (arcs : List (Fin n × Fin n × Nat))
    (dist : Fin n → Fin n → Option Nat) (finish : Fin n) (d extra : Nat)
    (rows block : Nat) (table : Vector (Option Nat) n) (best : Nat) :
    some (scanGapLayers arcs dist finish d extra rows block table best) =
      (best :: (collectLayerPrices arcs dist finish d rows block table).map
        (fun (base, k) => base + k * extra)).min? := by
  induction rows generalizing block table best with
  | zero => simp [scanGapLayers, collectLayerPrices]
  | succ rows recursive =>
    simp only [scanGapLayers]
    split
    · rename_i stop
      symm
      apply List.min?_eq_some_iff.mpr
      refine ⟨List.mem_cons_self, ?_⟩
      intro v member
      rcases List.mem_cons.mp member with rfl | later
      · exact Nat.le_refl _
      obtain ⟨⟨base,k⟩, present, rfl⟩ := List.mem_map.mp later
      have order := collectLayerPrices_above arcs dist finish d (rows + 1) block table present
      exact Nat.le_trans (Nat.le_trans stop (Nat.mul_le_mul_right extra (Nat.succ_le_of_lt order)))
        (Nat.le_add_left _ _)
    · simp only [collectLayerPrices]
      cases current : (advanceLayerTable arcs dist table d)[finish.val] with
      | none => simpa only [current] using recursive (block + 1) (advanceLayerTable arcs dist table d) best
      | some w =>
        simp only [List.map_cons]
        rw [recursive, min_cons_swap]

private def layeredObservationRationalGap (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (d extra : Nat) (observed : Nat → Nat) (tick : Nat) : Option Nat :=
  let table := observationDistanceTable p q hp hq (fun k => d * observed k)
  let costs := fun a b => table[(packPhase a).val][(packPhase b).val]
  let start := rightAt p q hq tick
  let finish := leftAt p q hp tick
  let arcs := unitCycleArcs p q hp hq
  let a := packPhase start
  let b := packPhase finish
  let indexed := fun u v => costs (unpackPhase u) (unpackPhase v)
  let initial := countedWalkLayerTable arcs indexed a 0
  (costs start finish).map fun raw =>
    scanGapLayers arcs indexed b d extra ((p + q - 1) / d) 0 initial (raw / d)

private theorem layeredObservationRationalGap_exact (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (d extra : Nat) (hd : 0 < d) (pd : d ∣ p) (qd : d ∣ q)
    (observed : Nat → Nat) (tick : Nat) :
    let a := rightAt p q hq tick
    let b := leftAt p q hp tick
    let slack := fixedRateSlack d (d + extra)
    let edge := RateLimitedEdge p q hp hq observed slack slack
    ∃ gap, layeredObservationRationalGap p q hp hq d extra observed tick = some gap ∧
      WeightedWalk edge a gap b ∧ ∀ w, WeightedWalk edge a w b → gap ≤ w := by
  dsimp only
  let cap := fun k => d * observed k
  let costs := observationDistance p q hp hq cap
  let a := rightAt p q hq tick
  let b := leftAt p q hp tick
  have exactCosts := observationDistance_exact p q hp hq cap
  obtain ⟨_, phasePath⟩ := observedPhase_pair_connected p q hp hq tick
  obtain ⟨weight, obsPath⟩ := observation_walk_reverse_weighted p q hp hq cap phasePath
  obtain ⟨cost, found, _⟩ := (exactCosts a b).2 weight obsPath
  obtain ⟨bound, rfl⟩ := scaledObservationWeight_dvd p q hp hq d observed
    ((exactCosts a b).1 cost found)
  change costs a b = some (d * bound) at found
  let candidates := rationalGapCandidates p q hp hq d extra costs tick bound
  have certified := rationalGapCandidates_exact p q hp hq d extra hd pd qd observed costs exactCosts
    tick bound found
  have nonempty : candidates ≠ [] := by unfold candidates rationalGapCandidates; simp
  cases result : candidates.min? with
  | none => exact (nonempty (List.min?_eq_none_iff.mp result)).elim
  | some gap =>
    have computed : layeredObservationRationalGap p q hp hq d extra observed tick = some gap := by
      change (costs a b).map _ = _
      rw [found]
      simp only [Option.map_some, Nat.mul_div_cancel_left _ hd, scanGapLayers_eq]
      exact result
    change ExactMinimum _ candidates.min? at certified
    refine ⟨gap, computed, certified.1 gap result, ?_⟩
    intro w path
    obtain ⟨best, same, lower⟩ := certified.2 w path
    rw [result] at same
    simpa only [← Option.some.inj same] using lower

/-- Compute the largest left-minus-right cumulative gap at a selected tick
and common mean `1 + extra / d`. -/
def observationRationalGap (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (d extra : Nat) (observed : Nat → Nat) (tick : Nat) : Option Nat :=
  if 0 < d ∧ d ∣ p ∧ d ∣ q then
    sparseObservationRationalGap p q hp hq d extra observed tick
  else
    layeredObservationRationalGap p q hp hq d extra observed tick

private theorem sparse_gap_agrees_with_layers (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (d extra : Nat) (hd : 0 < d) (pd : d ∣ p) (qd : d ∣ q)
    (obs : Nat → Nat) (tick : Nat) :
    sparseObservationRationalGap p q hp hq d extra obs tick =
      layeredObservationRationalGap p q hp hq d extra obs tick := by
  obtain ⟨gap, result, reaches, least⟩ :=
    layeredObservationRationalGap_exact p q hp hq d extra hd pd qd obs tick
  have sparse := sparseObservationRationalGap_exact p q hp hq d extra obs tick
  obtain ⟨value, found, below⟩ := sparse.2 gap reaches
  have above := least value (sparse.1 value found)
  rw [found, result, Nat.le_antisymm below above]

private theorem observationRationalGap_eq_layers (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (d extra : Nat) (obs : Nat → Nat) (tick : Nat) :
    observationRationalGap p q hp hq d extra obs tick =
      layeredObservationRationalGap p q hp hq d extra obs tick := by
  unfold observationRationalGap
  split
  · rename_i admissible
    exact sparse_gap_agrees_with_layers p q hp hq d extra admissible.1 admissible.2.1 admissible.2.2 obs tick
  · rfl

/-- The returned gap is the attained minimum of the directed phase constraints. -/
theorem observationRationalGap_exact (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (d extra : Nat) (hd : 0 < d) (pd : d ∣ p) (qd : d ∣ q)
    (observed : Nat → Nat) (tick : Nat) :
    let a := rightAt p q hq tick
    let b := leftAt p q hp tick
    let slack := fixedRateSlack d (d + extra)
    let edge := RateLimitedEdge p q hp hq observed slack slack
    ∃ gap, observationRationalGap p q hp hq d extra observed tick = some gap ∧
      WeightedWalk edge a gap b ∧ ∀ w, WeightedWalk edge a w b → gap ≤ w := by
  simpa only [observationRationalGap_eq_layers] using
    layeredObservationRationalGap_exact p q hp hq d extra hd pd qd observed tick

/-- Compute the baseline weight and cycle-block count of each candidate for
one query tick. The same list can be evaluated at multiple excess numerators. -/
def observationRationalGapProfile (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (d : Nat) (observed : Nat → Nat) (tick : Nat) : Option (List (Nat × Nat)) :=
  let table := observationDistanceTable p q hp hq (fun k => d * observed k)
  let costs := fun a b => table[(packPhase a).val][(packPhase b).val]
  let start := rightAt p q hq tick
  let finish := leftAt p q hp tick
  (costs start finish).map fun bound =>
    (bound / d, 0) :: rationalGapLayers p q hp hq d costs tick

/-- Return the least candidate weight at the chosen excess numerator. -/
def evaluateGapProfile (profile : List (Nat × Nat)) (extra : Nat) : Option Nat :=
  (profile.map fun (base, blocks) => base + blocks * extra).min?

/-- Evaluating the precomputed candidates agrees with the single-mean program. -/
theorem observationRationalGapProfile_evaluate (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (d extra : Nat) (observed : Nat → Nat) (tick : Nat) :
    (observationRationalGapProfile p q hp hq d observed tick).bind
        (fun profile => evaluateGapProfile profile extra) =
      observationRationalGap p q hp hq d extra observed tick := by
  let cap := fun k => d * observed k
  let costs := observationDistance p q hp hq cap
  let a := rightAt p q hq tick
  let b := leftAt p q hp tick
  rw [observationRationalGap_eq_layers]
  unfold observationRationalGapProfile layeredObservationRationalGap
  dsimp only
  change ((costs a b).map _).bind _ = (costs a b).map _
  cases result : costs a b with
  | none => rfl
  | some weight =>
    dsimp [evaluateGapProfile, rationalGapLayers]
    simp only [List.map_cons, Nat.zero_mul, Nat.add_zero, scanGapLayers_eq]

end Omega.Computability.ArchiveTables.ArchivePhaseGraph
