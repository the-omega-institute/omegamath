/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import OmegaMath.Computability.ArchiveClockCommonOrigin
import all OmegaMath.Computability.ArchiveClockCommonOrigin
import all OmegaMath.Computability.ArchiveClockObservedPhaseGraph
import all OmegaMath.Computability.ArchiveClockExactCycleCutoff
import Init.Omega

/-! Omega original.

Each observed phase comparison may have its own integer error allowance.
After identifying the common initial charge, the smallest sum of allowances
along an observed walk is the sharp bound on a future cost gap.
-/

public section
namespace Omega.Computability.ArchiveTables.ArchivePhaseGraph

inductive WeightedWalk {V : Type} (edge : V → V → Nat → Prop) (start : V) : Nat → V → Prop
| nil : WeightedWalk edge start 0 start
| snoc {n : Nat} {x y : V} {weight : Nat} : WeightedWalk edge start n x → edge x y weight → WeightedWalk edge start (n + weight) y

private theorem weightedWalk_gap_le {V : Type} {edge : V → V → Nat → Prop}
    (value : V → Int) (localBound : ∀ x y weight, edge x y weight →
      (value x - value y).natAbs ≤ weight) {start finish : V} {n : Nat}
    (path : WeightedWalk edge start n finish) : (value start - value finish).natAbs ≤ n := by
  induction path with
  | nil => simp
  | @snoc n x y weight path link ih =>
    have eq : value start - value y = (value start - value x) + (value x - value y) := by omega
    rw [eq]
    exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add ih (localBound x y weight link))

theorem exact_weighted_gap {V : Type} (edge : V → V → Nat → Prop)
    (symm : ∀ x y w, edge x y w → edge y x w) (start finish : V)
    (connected : ∃ cost, WeightedWalk edge start cost finish) :
    ∃ minCost, WeightedWalk edge start minCost finish ∧
      (∀ cost, WeightedWalk edge start cost finish → minCost ≤ cost) ∧
      (∀ value : V → Int, (∀ x y w, edge x y w → (value x - value y).natAbs ≤ w) →
        (value start - value finish).natAbs ≤ minCost) ∧
      (∃ value : V → Int, (∀ x y w, edge x y w → (value x - value y).natAbs ≤ w) ∧
        (value start - value finish).natAbs = minCost) := by
  classical
  let reachable (x : V) := ∃ cost, WeightedWalk edge start cost x
  have optimal (x : V) (reaches : reachable x) :
      ∃ best, WeightedWalk edge start best x ∧ ∀ cost, WeightedWalk edge start cost x → best ≤ cost := by
    obtain ⟨witness, path⟩ := reaches
    exact leastWitness _ witness path
  let dist (x : V) := if reaches : reachable x then Classical.choose (optimal x reaches) else 0
  have best (x : V) (reaches : reachable x) :
      WeightedWalk edge start (dist x) x ∧
      ∀ cost, WeightedWalk edge start cost x → dist x ≤ cost := by
    simpa only [dist, dite_eq_left reaches] using Classical.choose_spec (optimal x reaches)
  have startZero : dist start = 0 :=
    Nat.eq_zero_of_le_zero ((best start ⟨0, .nil⟩).2 0 .nil)
  have finishBest := best finish connected
  refine ⟨dist finish, finishBest.1, finishBest.2, ?_, ?_⟩
  · intro value bounded
    exact weightedWalk_gap_le value bounded finishBest.1
  · refine ⟨fun x => (dist x : Int), ?_, by simp [startZero]⟩
    intro x y w link
    by_cases xLive : reachable x
    · have there : WeightedWalk edge start (dist x + w) y := .snoc (best x xLive).1 link
      have yLive : reachable y := ⟨_, there⟩
      have back : WeightedWalk edge start (dist y + w) x := .snoc (best y yLive).1 (symm x y w link)
      have yClose := (best y yLive).2 _ there
      have xClose := (best x xLive).2 _ back
      change ((dist x : Int) - (dist y : Int)).natAbs ≤ w
      omega
    · have yUnreachable : ¬ reachable y := by
        rintro ⟨cost, path⟩
        exact xLive ⟨cost + w, .snoc path (symm x y w link)⟩
      simp [dist, xLive, yUnreachable]

def WeightedOriginEdge (p q : Nat) (hp : 0 < p) (hq : 0 < q) (cap : Nat → Nat)
    (x y : Phase p q) (weight : Nat) : Prop :=
  ∃ k, k < p + q - Nat.gcd p q ∧ weight = cap k ∧
    let left := commonOriginPhase p q hp (leftAt p q hp k)
    let right := commonOriginPhase p q hp (rightAt p q hq k)
    ((x = left ∧ y = right) ∨ (y = left ∧ x = right))

private theorem weightedOriginEdge_symm (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (cap : Nat → Nat) (x y : Phase p q) (w : Nat) :
    WeightedOriginEdge p q hp hq cap x y w → WeightedOriginEdge p q hp hq cap y x w := by
  rintro ⟨k, early, weight, xy | yx⟩
  · exact ⟨k, early, weight, Or.inr xy⟩
  · exact ⟨k, early, weight, Or.inl yx⟩

private theorem add_observation_weights (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (cap : Nat → Nat) {start finish : Phase p q} {n : Nat}
    (path : Walk (ObservedEdge p q hp hq) start n finish) :
    ∃ cost, WeightedWalk (WeightedOriginEdge p q hp hq cap)
      (commonOriginPhase p q hp start) cost (commonOriginPhase p q hp finish) := by
  induction path with
  | nil => exact ⟨0, .nil⟩
  | @snoc n x y path link ih =>
    obtain ⟨total, previous⟩ := ih
    obtain ⟨k, early, xy | yx⟩ := link
    · obtain ⟨rfl, rfl⟩ := xy
      exact ⟨total + cap k, .snoc previous ⟨k, early, rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
    · obtain ⟨rfl, rfl⟩ := yx
      exact ⟨total + cap k, .snoc previous ⟨k, early, rfl, Or.inr ⟨rfl, rfl⟩⟩⟩

theorem weighted_origin_gap_exact (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (tick : Nat) (cap : Nat → Nat) :
    let edge := WeightedOriginEdge p q hp hq cap
    let start := commonOriginPhase p q hp (leftAt p q hp tick)
    let finish := commonOriginPhase p q hp (rightAt p q hq tick)
    ∃ n, WeightedWalk edge start n finish ∧ (∀ m, WeightedWalk edge start m finish → n ≤ m) ∧
      (∀ f g : Nat → Int, f 0 = g 0 →
        (∀ k, f (k+p) = f k) → (∀ k, g (k+q) = g k) →
        (∀ k, k < p+q-Nat.gcd p q → (f k-g k).natAbs ≤ cap k) →
        (f tick-g tick).natAbs ≤ n) ∧
      (∃ f g : Nat → Int, f 0 = 0 ∧ g 0 = 0 ∧
        (∀ k, f (k+p) = f k) ∧ (∀ k, g (k+q) = g k) ∧
        (∀ k, k < p+q-Nat.gcd p q → (f k-g k).natAbs ≤ cap k) ∧
        (f tick-g tick).natAbs = n) := by
  let start := commonOriginPhase p q hp (leftAt p q hp tick)
  let finish := commonOriginPhase p q hp (rightAt p q hq tick)
  obtain ⟨_, raw⟩ := observedPhase_pair_connected p q hp hq tick
  obtain ⟨n, path, minimal, upper, value, limited, maximum⟩ :=
    exact_weighted_gap (WeightedOriginEdge p q hp hq cap)
      (weightedOriginEdge_symm p q hp hq cap)
      start finish (add_observation_weights p q hp hq cap raw)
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
    have bounded (x y : Phase p q) (w : Nat) (link : WeightedOriginEdge p q hp hq cap x y w) :
        (labels x - labels y).natAbs ≤ w := by
      obtain ⟨k, early, rfl, direction | direction⟩ := link
      · obtain ⟨rfl, rfl⟩ := direction
        simpa only [anchor, left, right] using tested k early
      · obtain ⟨rfl, rfl⟩ := direction
        rw [anchor, anchor, left, right, ← Int.natAbs_neg, Int.neg_sub]
        exact tested k early
    simpa only [start, finish, anchor, left, right] using upper labels bounded
  · let base := value (leftAt p q hp 0)
    let f (k : Nat) := value (commonOriginPhase p q hp (leftAt p q hp k)) - base
    let g (k : Nat) := value (commonOriginPhase p q hp (rightAt p q hq k)) - base
    refine ⟨f, g, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [f, base, commonOriginPhase, leftAt]
    · simp [g, base, commonOriginPhase, leftAt, rightAt]
    · intro k
      simp [f, leftAt, Nat.add_mod_right]
    · intro k
      simp [g, rightAt, Nat.add_mod_right]
    · intro k early
      have bound := limited
        (commonOriginPhase p q hp (leftAt p q hp k)) (commonOriginPhase p q hp (rightAt p q hq k))
        (cap k) ⟨k, early, rfl, Or.inl ⟨rfl, rfl⟩⟩
      have eq : f k-g k = value (commonOriginPhase p q hp (leftAt p q hp k)) -
          value (commonOriginPhase p q hp (rightAt p q hq k)) := by
        dsimp only [f, g]
        omega
      rwa [eq]
    · have eq : f tick-g tick = value start - value finish := by
        dsimp only [f, g, start, finish]
        omega
      rwa [eq]

/-- Weighted observation tolerances give the exact gap for positive finite
cycles with a common starting charge and a common mean. -/
theorem weighted_origin_gap_attained_by_positive_clocks
    (p q : Nat) (hp : 0 < p) (hq : 0 < q) (tick : Nat) (cap : Nat → Nat) :
    let edge := WeightedOriginEdge p q hp hq cap
    let start := commonOriginPhase p q hp (leftAt p q hp tick)
    let finish := commonOriginPhase p q hp (rightAt p q hq tick)
    ∃ n, WeightedWalk edge start n finish ∧ (∀ m, WeightedWalk edge start m finish → n ≤ m) ∧
      ∃ (step : TwoCycleStates p q → TwoCycleStates p q)
        (charge : TwoCycleStates p q → Int) (l r : TwoCycleStates p q) (mean : Int),
        (∀ state, 0 < charge state) ∧
        clockOrbit step l p = l ∧ clockOrbit step r q = r ∧
        clockPrefixCharge step charge l p = (↑p : Int)*mean ∧
        clockPrefixCharge step charge r q = (↑q : Int)*mean ∧
        (∀ k, k < p+q-Nat.gcd p q → (clockPrefixGap step charge l r k).natAbs ≤ cap k) ∧
        (clockPrefixGap step charge l r tick).natAbs = n := by
  obtain ⟨n, path, shortest, _, f, g, fZero, gZero, fPeriod, gPeriod, bounded, sharp⟩ :=
    weighted_origin_gap_exact p q hp hq tick cap
  obtain ⟨step, charge, l, r, mean, positive, lReturn, rReturn, lMean, rMean, gap⟩ :=
    positiveCycle_witness p q hp hq f g fZero gZero fPeriod gPeriod
  exact ⟨n, path, shortest, step, charge, l, r, mean, positive, lReturn, rReturn, lMean, rMean,
    fun k hk => (gap k).symm ▸ bounded k hk, (gap tick).symm ▸ sharp⟩

private theorem scale_weighted_walk (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (cap : Nat → Nat) (scale : Nat) {start finish : Phase p q} {n : Nat}
    (path : WeightedWalk (WeightedOriginEdge p q hp hq cap) start n finish) :
    WeightedWalk (WeightedOriginEdge p q hp hq (fun k => scale * cap k))
      start (scale * n) finish := by
  induction path with
  | nil => simpa only [Nat.mul_zero] using WeightedWalk.nil
  | @snoc n x y w path link ih =>
    obtain ⟨k, early, rfl, direction⟩ := link
    rw [Nat.mul_add]
    exact .snoc ih ⟨k, early, rfl, direction⟩

private theorem scaled_prefix_periodic {S : Type u} (step : S → S) (charge : S → Int)
    (x : S) (period scale : Nat) (base : Int)
    (returns : clockOrbit step x period = x)
    (rate : (scale : Int) * clockPrefixCharge step charge x period = (period : Int) * base)
    (k : Nat) :
    (scale : Int) * clockPrefixCharge step charge x (k + period) - (↑(k + period) : Int) * base =
      (scale : Int) * clockPrefixCharge step charge x k - (k : Int) * base := by
  have delta := archivePrefix_period_charge step charge x 0 period k
    (by simpa [clockOrbit] using returns)
  simp only [Nat.zero_add, clockPrefixCharge, Int.sub_zero] at delta
  have diff := congrArg (fun z : Int => (scale : Int) * z) delta
  rw [Int.mul_sub, rate] at diff
  rw [← Int.ofNat_add_ofNat, Int.add_mul]
  omega

/-- For equal means, different error allowances at different observations
give the sum of allowances along a minimum-weight observation walk. -/
theorem weighted_origin_graph_bound_for_clocks {S : Type u}
    (p q : Nat) (hp : 0 < p) (hq : 0 < q) (tick : Nat) (cap : Nat → Nat) :
    let edge := WeightedOriginEdge p q hp hq cap
    let start := commonOriginPhase p q hp (leftAt p q hp tick)
    let finish := commonOriginPhase p q hp (rightAt p q hq tick)
    ∃ n, WeightedWalk edge start n finish ∧ (∀ m, WeightedWalk edge start m finish → n ≤ m) ∧
      (∀ (step : S → S) (charge : S → Int) (l r : S),
        clockOrbit step l p = l → clockOrbit step r q = r →
        (↑q : Int) * clockPrefixCharge step charge l p =
          (↑p : Int) * clockPrefixCharge step charge r q →
        (∀ k, k < p + q - Nat.gcd p q → (clockPrefixGap step charge l r k).natAbs ≤ cap k) →
        (clockPrefixGap step charge l r tick).natAbs ≤ n) := by
  obtain ⟨n, path, shortest, _, _⟩ := weighted_origin_gap_exact p q hp hq tick cap
  obtain ⟨scaledCost, _, shortestScaled, upper, _⟩ :=
    weighted_origin_gap_exact p q hp hq tick (fun k => p * cap k)
  have costLe := shortestScaled _ (scale_weighted_walk p q hp hq cap p path)
  refine ⟨n, path, shortest, ?_⟩
  intro step charge l r lBack rBack equalMean tested
  let base := clockPrefixCharge step charge l p
  let scaled (start : S) (k : Nat) :=
    (p : Int) * clockPrefixCharge step charge start k - (k : Int) * base
  have leftReturn (k : Nat) : scaled l (k+p) = scaled l k :=
    scaled_prefix_periodic step charge l p p base lBack rfl k
  have rightReturn (k : Nat) : scaled r (k+q) = scaled r k :=
    scaled_prefix_periodic step charge r q p base rBack equalMean.symm k
  have gap (k : Nat) :
      (scaled l k - scaled r k).natAbs = p * (clockPrefixGap step charge l r k).natAbs := by
    have eq : scaled l k - scaled r k = (p : Int) * clockPrefixGap step charge l r k := by
      dsimp only [scaled, clockPrefixGap]
      rw [Int.mul_sub]
      omega
    rw [eq, Int.natAbs_mul, Int.natAbs_natCast]
  have initial : scaled l 0 = scaled r 0 := by simp [scaled, clockPrefixCharge]
  have early (k : Nat) (hk : k < p+q-Nat.gcd p q) :
      (scaled l k - scaled r k).natAbs ≤ p * cap k := by
    rw [gap]
    exact Nat.mul_le_mul_left p (tested k hk)
  have bound := upper (scaled l) (scaled r) initial leftReturn rightReturn early
  rw [gap] at bound
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans bound costLe) hp


end Omega.Computability.ArchiveTables.ArchivePhaseGraph
