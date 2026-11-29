/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import OmegaMath.Computability.ArchiveClockObservedPhaseGraph
import all OmegaMath.Computability.ArchiveClockObservedPhaseGraph
import all OmegaMath.Computability.ArchiveClockExactCycleCutoff
import all OmegaMath.Computability.ArchiveClockScaledTwoThree
import all OmegaMath.Computability.ArchiveClockOneActionPeriod
import Init.Omega

/-! Omega original.

Both clock trajectories start with zero cumulative charge. Their initial
phases therefore share one vertex in the graph of observed phase pairs.
Shortest walks in this graph give sharp error bounds for clocks of equal mean.
-/

public section

namespace Omega.Computability.ArchiveTables.ArchivePhaseGraph

/-- Represent the right initial phase by the left initial phase. -/
def commonOriginPhase (p q : Nat) (hp : 0 < p) (v : Phase p q) : Phase p q :=
  match v with
  | .inl i => .inl i
  | .inr j => if j.val = 0 then leftAt p q hp 0 else .inr j

/-- An observed comparison after identifying the initial phases. -/
def CommonOriginEdge (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (x y : Phase p q) : Prop :=
  ∃ u v, ObservedEdge p q hp hq u v ∧
    commonOriginPhase p q hp u = x ∧ commonOriginPhase p q hp v = y

private theorem commonOriginEdge_symm (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (x y : Phase p q) (edge : CommonOriginEdge p q hp hq x y) :
    CommonOriginEdge p q hp hq y x := by
  obtain ⟨u, v, bound, hu, hv⟩ := edge
  exact ⟨v, u, observedEdge_symm p q hp hq u v bound, hv, hu⟩

private theorem walk_commonOriginPhase (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (start finish : Phase p q) (m : Nat) (path : Walk (ObservedEdge p q hp hq) start m finish) :
    Walk (CommonOriginEdge p q hp hq) (commonOriginPhase p q hp start) m
      (commonOriginPhase p q hp finish) := by
  induction path with
  | nil => exact .nil
  | @snoc n x y path edge ih =>
    exact .snoc ih ⟨x, y, edge, rfl, rfl⟩

/-- Identifying the two initial phases gives the exact bound for periodic
corrections with a common origin. -/
private theorem exact_gap_with_common_origin (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (tick cap : Nat) :
    let edge := CommonOriginEdge p q hp hq
    let start := commonOriginPhase p q hp (leftAt p q hp tick)
    let finish := commonOriginPhase p q hp (rightAt p q hq tick)
    ∃ n, Walk edge start n finish ∧ (∀ m, Walk edge start m finish → n ≤ m) ∧
      (∀ f g : Nat → Int, f 0 = g 0 →
        (∀ k, f (k+p) = f k) → (∀ k, g (k+q) = g k) →
        (∀ k, k < p+q-Nat.gcd p q → (f k-g k).natAbs ≤ cap) →
        (f tick-g tick).natAbs ≤ n*cap) ∧
      (∃ f g : Nat → Int, f 0 = 0 ∧ g 0 = 0 ∧
        (∀ k, f (k+p) = f k) ∧ (∀ k, g (k+q) = g k) ∧
        (∀ k, k < p+q-Nat.gcd p q → (f k-g k).natAbs ≤ cap) ∧
        (f tick-g tick).natAbs = n*cap) := by
  let start := commonOriginPhase p q hp (leftAt p q hp tick)
  let finish := commonOriginPhase p q hp (rightAt p q hq tick)
  have closed : ∃ m, Walk (CommonOriginEdge p q hp hq) start m finish := by
    obtain ⟨m, raw⟩ := observedPhase_pair_connected p q hp hq tick
    exact ⟨m, walk_commonOriginPhase p q hp hq _ _ m raw⟩
  obtain ⟨n, path, minimal, upper, value, limited, maximum⟩ :=
    gap_eq_shortest_walk (CommonOriginEdge p q hp hq) (commonOriginEdge_symm p q hp hq)
      start finish cap closed
  refine ⟨n, path, minimal, ?_, ?_⟩
  · intro f g origins fPeriod gPeriod tested
    let labels : Phase p q → Int := Sum.elim (fun i => f i.val) (fun j => g j.val)
    have anchor (v : Phase p q) : labels (commonOriginPhase p q hp v) = labels v := by
      cases v with
      | inl i => rfl
      | inr j =>
        by_cases initial : j.val = 0
        · simpa [labels, commonOriginPhase, initial, leftAt] using origins
        · simp [commonOriginPhase, initial]
    have left (k : Nat) : labels (leftAt p q hp k) = f k :=
      (periodicWithin_eq_mod f (k+1) p hp (fun i _ => fPeriod i) k (by omega)).symm
    have right (k : Nat) : labels (rightAt p q hq k) = g k :=
      (periodicWithin_eq_mod g (k+1) q hq (fun i _ => gPeriod i) k (by omega)).symm
    have bounded (x y : Phase p q) (link : CommonOriginEdge p q hp hq x y) :
        (labels x - labels y).natAbs ≤ cap := by
      obtain ⟨u, v, original, rfl, rfl⟩ := link
      rw [anchor, anchor]
      obtain ⟨k, early, direction | direction⟩ := original
      · obtain ⟨rfl, rfl⟩ := direction
        simpa only [left, right] using tested k early
      · obtain ⟨rfl, rfl⟩ := direction
        rw [left, right, ← Int.natAbs_neg, Int.neg_sub]
        exact tested k early
    simpa only [start, finish, anchor, left, right] using upper labels bounded
  · let base := value (leftAt p q hp 0)
    let f (k : Nat) := value (commonOriginPhase p q hp (leftAt p q hp k)) - base
    let g (k : Nat) := value (commonOriginPhase p q hp (rightAt p q hq k)) - base
    have fZero : f 0 = 0 := by simp [f, base, commonOriginPhase, leftAt]
    have gZero : g 0 = 0 := by simp [g, base, commonOriginPhase, leftAt, rightAt]
    refine ⟨f, g, fZero, gZero, ?_, ?_, ?_, ?_⟩
    · intro k
      simp [f, leftAt, Nat.add_mod_right]
    · intro k
      simp [g, rightAt, Nat.add_mod_right]
    · intro k early
      have link : CommonOriginEdge p q hp hq
          (commonOriginPhase p q hp (leftAt p q hp k))
          (commonOriginPhase p q hp (rightAt p q hq k)) :=
        ⟨_, _, ⟨k, early, Or.inl ⟨rfl, rfl⟩⟩, rfl, rfl⟩
      have gap : f k-g k = value (commonOriginPhase p q hp (leftAt p q hp k)) -
          value (commonOriginPhase p q hp (rightAt p q hq k)) := by
        dsimp only [f, g]
        omega
      rw [gap]
      exact limited _ _ link
    · have gap : f tick-g tick = value start - value finish := by
        dsimp only [f, g, start, finish]
        omega
      rw [gap]
      exact maximum



/-- Equal mean charge, including nonintegral means, preserves the
common-origin graph bound for actual clock trajectories. -/
theorem commonOrigin_graph_bound_for_clocks {S : Type u}
    (p q : Nat) (hp : 0 < p) (hq : 0 < q) (tick cap : Nat) :
    let edge := CommonOriginEdge p q hp hq
    let start := commonOriginPhase p q hp (leftAt p q hp tick)
    let finish := commonOriginPhase p q hp (rightAt p q hq tick)
    ∃ n, Walk edge start n finish ∧ (∀ m, Walk edge start m finish → n ≤ m) ∧
      (∀ (step : S → S) (charge : S → Int) (l r : S),
        clockOrbit step l p = l → clockOrbit step r q = r →
        (↑q : Int) * clockPrefixCharge step charge l p =
          (↑p : Int) * clockPrefixCharge step charge r q →
        (∀ k, k < p+q-Nat.gcd p q → (clockPrefixGap step charge l r k).natAbs ≤ cap) →
        (clockPrefixGap step charge l r tick).natAbs ≤ n*cap) := by
  obtain ⟨n, path, shortest, upper, _⟩ := exact_gap_with_common_origin p q hp hq tick (p*cap)
  refine ⟨n, path, shortest, ?_⟩
  intro step charge l r lBack rBack equalMean tested
  let a := clockPrefixCharge step charge l p
  let b := clockPrefixCharge step charge r q
  let scaled (start : S) (k : Nat) :=
    (↑p : Int) * clockPrefixCharge step charge start k - (↑k : Int)*a
  have leftReturn (k : Nat) : scaled l (k+p) = scaled l k := by
    have delta := archivePrefix_period_charge step charge l 0 p k
      (by simpa [clockOrbit] using lBack)
    simp only [Nat.zero_add, clockPrefixCharge, Int.sub_zero] at delta
    change (↑p : Int) * clockPrefixCharge step charge l (k+p) - (↑(k+p) : Int)*a = _
    rw [← Int.ofNat_add_ofNat, Int.add_mul]
    have diff := congrArg (fun z : Int => (↑p : Int)*z) delta
    rw [Int.mul_sub] at diff
    change (↑p : Int) * clockPrefixCharge step charge l (k+p) -
      (↑p : Int) * clockPrefixCharge step charge l k = (↑p : Int)*a at diff
    dsimp only [scaled]
    omega
  have rightReturn (k : Nat) : scaled r (k+q) = scaled r k := by
    have delta := archivePrefix_period_charge step charge r 0 q k
      (by simpa [clockOrbit] using rBack)
    simp only [Nat.zero_add, clockPrefixCharge, Int.sub_zero] at delta
    change (↑p : Int) * clockPrefixCharge step charge r (k+q) - (↑(k+q) : Int)*a = _
    rw [← Int.ofNat_add_ofNat, Int.add_mul]
    have diff := congrArg (fun z : Int => (↑p : Int)*z) delta
    rw [Int.mul_sub] at diff
    change (↑p : Int) * clockPrefixCharge step charge r (k+q) -
      (↑p : Int) * clockPrefixCharge step charge r k = (↑p : Int)*b at diff
    change (↑q : Int)*a = (↑p : Int)*b at equalMean
    dsimp only [scaled]
    omega
  have gap (k : Nat) :
      (scaled l k - scaled r k).natAbs = p*(clockPrefixGap step charge l r k).natAbs := by
    have eq : scaled l k - scaled r k = (↑p : Int)*clockPrefixGap step charge l r k := by
      dsimp only [scaled, clockPrefixGap]
      rw [Int.mul_sub]
      omega
    rw [eq, Int.natAbs_mul, Int.natAbs_natCast]
  have initial : scaled l 0 = scaled r 0 := by simp [scaled, clockPrefixCharge]
  have early (k : Nat) (hk : k < p+q-Nat.gcd p q) :
      (scaled l k - scaled r k).natAbs ≤ p*cap := by
    rw [gap]
    exact Nat.mul_le_mul_left p (tested k hk)
  have h := upper (scaled l) (scaled r) initial leftReturn rightReturn early
  rw [gap, ← Nat.mul_assoc, Nat.mul_comm n p, Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h hp



private theorem finitePhase_bound (f : Nat → Int) (period : Nat) :
    ∃ bound : Nat, ∀ k < period, (f k).natAbs ≤ bound := by
  induction period with
  | zero => exact ⟨0, fun k h => (Nat.not_lt_zero k h).elim⟩
  | succ period ih =>
    obtain ⟨old, bounded⟩ := ih
    refine ⟨max old (f period).natAbs, ?_⟩
    intro k hk
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with small | rfl
    · exact Nat.le_trans (bounded k small) (Nat.le_max_left _ _)
    · exact Nat.le_max_right _ _

private theorem positiveCycle_witness (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (f g : Nat → Int) (fZero : f 0 = 0) (gZero : g 0 = 0)
    (fPeriod : ∀ k, f (k + p) = f k) (gPeriod : ∀ k, g (k + q) = g k) :
    ∃ (step : TwoCycleStates p q → TwoCycleStates p q)
      (charge : TwoCycleStates p q → Int) (l r : TwoCycleStates p q) (mean : Int),
      (∀ state, 0 < charge state) ∧
      clockOrbit step l p = l ∧ clockOrbit step r q = r ∧
      clockPrefixCharge step charge l p = (↑p : Int)*mean ∧
      clockPrefixCharge step charge r q = (↑q : Int)*mean ∧
      ∀ k, clockPrefixGap step charge l r k = f k - g k := by
  have positive (side : Bool) : 0 < cyclePeriod p q side := by
    cases side
    · exact hp
    · exact hq
  let step := cycleStep p q positive
  let l := cycleStart p q positive false
  let r := cycleStart p q positive true
  obtain ⟨fBound, fWithin⟩ := finitePhase_bound f p
  obtain ⟨gBound, gWithin⟩ := finitePhase_bound g q
  let bound := fBound + gBound
  let mean : Int := 2*(↑bound : Int) + 1
  let potential (s : TwoCycleStates p q) :=
    if s.1 then g s.2.val else f s.2.val
  let charge (s : TwoCycleStates p q) := mean + potential (step s) - potential s
  have within (s : TwoCycleStates p q) : (potential s).natAbs ≤ bound := by
    obtain ⟨side, phase⟩ := s
    cases side
    · change (f phase.val).natAbs ≤ fBound + gBound
      exact Nat.le_trans (fWithin _ phase.isLt) (Nat.le_add_right _ _)
    · change (g phase.val).natAbs ≤ fBound + gBound
      exact Nat.le_trans (gWithin _ phase.isLt) (Nat.le_add_left _ _)
  have lReturn : clockOrbit step l p = l := by
    dsimp only [step, l]
    rw [clockOrbit_two_cycles]
    simp [cyclePeriod, cycleStart]
  have rReturn : clockOrbit step r q = r := by
    dsimp only [step, r]
    rw [clockOrbit_two_cycles]
    simp [cyclePeriod, cycleStart]
  have lZero : potential l = 0 := fZero
  have rZero : potential r = 0 := gZero
  refine ⟨step, charge, l, r, mean, ?_, lReturn, rReturn, ?_, ?_, ?_⟩
  · intro state
    have cur := within state
    have next := within (step state)
    dsimp only [charge, mean]
    omega
  · rw [show charge = _ by rfl, clockPrefixCharge_with_baseline, lReturn]
    omega
  · rw [show charge = _ by rfl, clockPrefixCharge_with_baseline, rReturn]
    omega
  · intro k
    unfold clockPrefixGap
    change clockPrefixCharge step (fun s => mean + potential (step s) - potential s) l k -
      clockPrefixCharge step (fun s => mean + potential (step s) - potential s) r k = _
    rw [clockPrefixCharge_with_baseline, clockPrefixCharge_with_baseline, lZero, rZero]
    dsimp only [step, l, r]
    rw [clockOrbit_two_cycles, clockOrbit_two_cycles]
    change (↑k : Int)*mean + f (k%p) - 0 - ((↑k : Int)*mean + g (k%q) - 0) = f k - g k
    rw [← period_reduces_to_remainder _ p fPeriod k,
      ← period_reduces_to_remainder _ q gPeriod k]
    omega

/-- Every common-origin phase distance is attained by two finite cycles with
positive charges and the same mean charge. -/
theorem commonOrigin_graph_attained_by_positive_clocks
    (p q : Nat) (hp : 0 < p) (hq : 0 < q) (tick cap : Nat) :
    let edge := CommonOriginEdge p q hp hq
    let start := commonOriginPhase p q hp (leftAt p q hp tick)
    let finish := commonOriginPhase p q hp (rightAt p q hq tick)
    ∃ n, Walk edge start n finish ∧ (∀ m, Walk edge start m finish → n ≤ m) ∧
      ∃ (step : TwoCycleStates p q → TwoCycleStates p q)
        (charge : TwoCycleStates p q → Int) (l r : TwoCycleStates p q) (mean : Int),
        (∀ state, 0 < charge state) ∧
        clockOrbit step l p = l ∧ clockOrbit step r q = r ∧
        clockPrefixCharge step charge l p = (↑p : Int)*mean ∧
        clockPrefixCharge step charge r q = (↑q : Int)*mean ∧
        (∀ k, k < p+q-Nat.gcd p q → (clockPrefixGap step charge l r k).natAbs ≤ cap) ∧
        (clockPrefixGap step charge l r tick).natAbs = n*cap := by
  obtain ⟨n, path, shortest, _, f, g, fZero, gZero, fPeriod, gPeriod, bounded, sharp⟩ :=
    exact_gap_with_common_origin p q hp hq tick cap
  obtain ⟨step, charge, l, r, mean, positive, lReturn, rReturn, lMean, rMean, gap⟩ :=
    positiveCycle_witness p q hp hq f g fZero gZero fPeriod gPeriod
  exact ⟨n, path, shortest, step, charge, l, r, mean, positive, lReturn, rReturn, lMean, rMean,
    fun k hk => (gap k).symm ▸ bounded k hk, (gap tick).symm ▸ sharp⟩



end Omega.Computability.ArchiveTables.ArchivePhaseGraph
