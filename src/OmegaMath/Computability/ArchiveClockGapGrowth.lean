/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import OmegaMath.Computability.ArchiveClockFixedRate
import all OmegaMath.Computability.ArchiveClockFixedRate
import all OmegaMath.Computability.ArchiveClockFractionalMean
import Init.Omega

/-! Omega original.

A same-tick walk has to cross between the two cycles. The number of
cycle edges is a multiple of the common period divisor. These facts
bound the growth of the exact gap with the common mean. A walk through
the shared origin attains the bound when the other observations are loose.
-/

public section
namespace Omega.Computability.ArchiveTables.ArchivePhaseGraph

private theorem SimpleWeightedWalk.countedWithCrossing {V S : Type}
    {edge fixed growing : V → V → Nat → Prop}
    {start finish : V} {n offset : Nat} {seen : List V}
    (path : SimpleWeightedWalk edge start n finish seen) (side : V → S)
    (labels : ∀ a b w, edge a b w → fixed a b w ∨
      ∃ price, growing a b price ∧ w = price + offset)
    (staysOnSide : ∀ a b w, growing a b w → side a = side b) :
    ∃ w k, CountedWalk fixed growing start w k finish ∧ n = w + k * offset ∧
      k < seen.length ∧ (side start ≠ side finish → k + 1 < seen.length) := by
  induction path with
  | nil => exact ⟨0, 0, .nil, by simp, by simp, fun different => (different rfl).elim⟩
  | @snoc n a b w seen _ link _ previous =>
    obtain ⟨cost, count, prior, price, countBound, crossingBound⟩ := previous
    rcases labels a b w link with fixedLink | shiftedLink
    · exact ⟨cost + w, count, .constant prior fixedLink, by omega, by simp; omega,
        fun _ => by simpa using countBound⟩
    · obtain ⟨base, growingLink, rfl⟩ := shiftedLink
      have same := staysOnSide a b base growingLink
      refine ⟨cost + base, count + 1, .growing prior growingLink,
        by rw [Nat.add_mul, Nat.one_mul]; omega, by simpa using countBound, ?_⟩
      intro different
      have priorDifferent : side start ≠ side a := fun equal => different (equal.trans same)
      have bound := crossingBound priorDifferent
      simp only [List.length_cons]
      omega

/-- A numerator increase of `shift` increases the exact same-tick gap by at
most `shift` times the largest multiple of the period gcd below `p + q - 1`,
divided by the common denominator. -/
theorem rationalGap_excess_sharp_upper (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (d e shift : Nat) (hd : 0 < d) (pd : d ∣ p) (qd : d ∣ q)
    (obs : Nat → Nat) (tick low high : Nat) :
    let a := rightAt p q hq tick
    let b := leftAt p q hp tick
    let edge (excess : Nat) := RateLimitedEdge p q hp hq obs
      (fixedRateSlack d (d + excess)) (fixedRateSlack d (d + excess))
    let g := p.gcd q
    WeightedWalk (edge e) a low b →
    (∀ w, WeightedWalk (edge (e + shift)) a w b → high ≤ w) →
    high ≤ low + (((p + q - 2) / g) * g / d) * shift := by
  dsimp only
  intro route minimum
  let a := rightAt p q hq tick
  let b := leftAt p q hp tick
  let cap := fun k => d * obs k
  let fixed := ObservationOnlyEdge p q hp hq cap
  let growth := BaselineStepEdge p q hp hq 1 1
  let g := p.gcd q
  let most := ((p + q - 2) / g) * g
  let side : Phase p q → Bool := Sum.isLeft
  have scaled := (rational_clock_walk_scaled p q hp hq d e hd pd qd obs tick).1 _ route
  have uniform (u : Nat) :
      RateLimitedEdge p q hp hq cap (fun _ => u) (fun _ => u) = ShiftedEdge fixed growth u := by
    have converted := rateLimited_eq_shifted p q hp hq cap 1 1 u (by omega) (by omega)
    have unit : fixedRateSlack 1 (1 + 1 * u) = (fun _ => u) := by
      rw [Nat.one_mul]
      exact funext (unit_slack u)
    simpa only [unit] using converted
  change WeightedWalk (RateLimitedEdge p q hp hq cap (fun _ => e) (fun _ => e)) a (d * low) b at scaled
  rw [uniform] at scaled
  obtain ⟨weight, seen, simple, cheap⟩ := scaled.removeCycles
  have stays (x y : Phase p q) (w : Nat) (link : growth x y w) : side x = side y := by
    rcases link with ⟨k, _, rfl, rfl, _⟩ | ⟨k, _, rfl, rfl, _⟩ <;> rfl
  obtain ⟨base, count, walk, rfl, _, crossed⟩ :=
    simple.countedWithCrossing side (fun _ _ _ h => h) stays
  have different : side a ≠ side b := Bool.noConfusion
  have small := crossed different
  let cover : List (Phase p q) := (List.finRange p).map Sum.inl ++ (List.finRange q).map Sum.inr
  have covers (x : Phase p q) : x ∈ cover := by
    cases x with
    | inl i => exact List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
    | inr j => exact List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
  have lengthBound := simple.distinct.length_le_of_subset (fun x _ => covers x)
  have coverSize : cover.length = p + q := by simp [cover]
  rw [coverSize] at lengthBound
  have countBound : count ≤ most := by
    obtain ⟨k, rfl⟩ := query_step_count_gcd p q hp hq cap tick walk
    have le : k * g ≤ p + q - 2 := by
      change g * k + 1 < seen.length at small
      rw [Nat.mul_comm k g]
      omega
    have factor := (Nat.le_div_iff_mul_le (Nat.gcd_pos_of_pos_left q hp)).2 le
    exact Nat.mul_comm g k ▸ Nat.mul_le_mul_right g factor
  obtain ⟨blocks, rfl⟩ := scaled_query_step_count_divisible p q hp hq d hd pd qd obs tick walk
  have blockBound : blocks ≤ most / d := by
    rw [Nat.le_div_iff_mul_le hd, Nat.mul_comm blocks d]
    exact countBound
  have higher := walk.evaluate (e + shift)
  rw [← uniform] at higher
  obtain ⟨cost, elevated, price⟩ :=
    (rational_clock_walk_scaled p q hp hq d (e + shift) hd pd qd obs tick).2 _ higher
  have scaledMin := Nat.mul_le_mul_left d (minimum _ elevated)
  have stepBound := Nat.mul_le_mul_left d (Nat.mul_le_mul_right shift blockBound)
  apply Nat.le_of_mul_le_mul_left (c := d) _ hd
  change d * high ≤ d * (low + (most / d) * shift)
  rw [Nat.mul_add]
  rw [Nat.mul_add] at price
  simp only [Nat.mul_assoc] at price cheap
  omega

private theorem exists_tick_of_common_residue (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (left : Fin p) (right : Fin q) (same : left.val % p.gcd q = right.val % p.gcd q) :
    ∃ t : Nat, t % p = left.val ∧ t % q = right.val := by
  let P : Int := p
  let Q : Int := q
  let r : Int := left.val
  have rSmall : r < P := by
    change (left.val : Int) < (p : Int)
    exact_mod_cast left.isLt
  have rNonneg : 0 ≤ r := by exact Int.natCast_nonneg _
  have rMod : r % P = r := Int.emod_eq_of_lt rNonneg rSmall
  let valid : Phase p q → Prop
    | .inl i => ∃ z : Int, z % P = ((i.val : Int) - r) % P ∧ z % Q = 0
    | .inr j => ∃ z : Int, z % P = r ∧ z % Q = j.val
  have move (k : Nat) : valid (leftAt p q hp k) ↔ valid (rightAt p q hq k) := by
    change (∃ z : Int, z % P = (((k : Int) % P) - r) % P ∧ z % Q = 0) ↔
      (∃ z : Int, z % P = r ∧ z % Q = (k : Int) % Q)
    constructor
    · rintro ⟨z, leftEq, rightEq⟩
      refine ⟨(k : Int) - z, ?_, ?_⟩
      · rw [Int.sub_emod, leftEq, Int.sub_emod_emod]
        have simplify : (k : Int) % P - ((k : Int) % P - r) = r := by omega
        rw [simplify, rMod]
      · rw [Int.sub_emod, rightEq, Int.sub_zero, Int.emod_emod]
    · rintro ⟨z, leftEq, rightEq⟩
      refine ⟨(k : Int) - z, ?_, ?_⟩
      · rw [Int.sub_emod, leftEq]
      · rw [Int.sub_emod, rightEq, Int.sub_self, Int.zero_emod]
  obtain ⟨_, path⟩ := (observation_components_iff p q hp hq (.inl left) (.inr right)).2 same
  have reached {n b} (route : Walk (ObservedEdge p q hp hq) (.inl left) n b) : valid b := by
    induction route with
    | nil =>
      exact ⟨0, by simp [r], Int.zero_emod _⟩
    | snoc _ edge previous =>
      obtain ⟨k, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := edge
      · exact (move k).1 previous
      · exact (move k).2 previous
  obtain ⟨z, leftEq, rightEq⟩ := reached path
  let common : Int := (p * q : Nat)
  have commonNe : common ≠ 0 := by
    intro zero
    have product : p * q = 0 := Int.ofNat_inj.mp zero
    exact (Nat.ne_of_gt (Nat.mul_pos hp hq)) product
  let t := (z % common).toNat
  have tInt : (t : Int) = z % common := Int.toNat_of_nonneg (Int.emod_nonneg _ commonNe)
  have pDiv : P ∣ common := Int.ofNat_dvd.mpr (Nat.dvd_mul_right p q)
  have qDiv : Q ∣ common := Int.ofNat_dvd.mpr (Nat.dvd_mul_left q p)
  refine ⟨t, Int.ofNat_inj.mp ?_, Int.ofNat_inj.mp ?_⟩
  · change (t : Int) % P = r
    rw [tInt, Int.emod_emod_of_dvd _ pDiv]
    exact leftEq
  · change (t : Int) % Q = (right.val : Int)
    rw [tInt, Int.emod_emod_of_dvd _ qDiv]
    exact rightEq

private theorem tick_attains_origin_count (p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    ∃ tick, ((p + q - 2) / p.gcd q) * p.gcd q ≤ tick % q + (p - tick % p) % p := by
  by_cases pOne : p = 1
  · subst p
    refine ⟨q - 1, ?_⟩
    simp [Nat.mod_eq_of_lt (show q - 1 < q by omega)]
    omega
  by_cases qOne : q = 1
  · subst q
    refine ⟨1, ?_⟩
    simp [Nat.mod_eq_of_lt (show 1 < p by omega), Nat.mod_eq_of_lt (show p - 1 < p by omega)]
  let g := p.gcd q
  let cut := max 2 g
  let i : Fin p := ⟨1, by omega⟩
  have gq := Nat.gcd_le_right p hq
  have cutFits : cut ≤ q := Nat.max_le.mpr ⟨by omega, gq⟩
  have cutTwo : 2 ≤ cut := Nat.le_max_left _ _
  let j : Fin q := ⟨q - cut + 1, by omega⟩
  have gPos := Nat.gcd_pos_of_pos_left q hp
  have same : i.val % g = j.val % g := by
    by_cases gOne : g = 1
    · simp [gOne, Nat.mod_one]
    have cutG : cut = g := Nat.max_eq_right (by omega)
    have divisible := Nat.dvd_sub (Nat.gcd_dvd_right p q) (Nat.dvd_refl g)
    change 1 % g = (q - cut + 1) % g
    rw [cutG, Nat.add_comm, ← Nat.add_mod_mod 1 (q - g) g,
      Nat.mod_eq_zero_of_dvd divisible, Nat.add_zero]
  obtain ⟨tick, left, right⟩ := exists_tick_of_common_residue p q hp hq i j same
  refine ⟨tick, ?_⟩
  rw [left, right]
  change ((p + q - 2) / g) * g ≤ q - cut + 1 + (p - 1) % p
  rw [Nat.mod_eq_of_lt (show p - 1 < p by omega)]
  have basic := Nat.div_mul_le_self (p + q - 2) g
  by_cases gOne : g = 1
  · have cutEq : cut = 2 := by simp [cut, gOne]
    omega
  have cutEq : cut = g := Nat.max_eq_right (by omega)
  have div := Nat.dvd_sub (Nat.dvd_add (Nat.gcd_dvd_left p q) (Nat.gcd_dvd_right p q))
    (Nat.dvd_mul_left g ((p + q - 2) / g))
  have spare : 0 < p + q - (p + q - 2) / g * g := by omega
  have gap := Nat.le_of_dvd spare div
  omega

private def backwardRank (period start target : Nat) : Int :=
  ((start : Int) - (target : Int)) % (period : Int)

private theorem backwardRank_range (period start target : Nat) (h : 0 < period) :
    0 ≤ backwardRank period start target ∧ backwardRank period start target < (period : Int) :=
  ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩

private theorem backwardRank_period (period start target : Nat) :
    backwardRank period start (target + period) = backwardRank period start target := by
  unfold backwardRank
  rw [← Int.ofNat_add_ofNat]
  have same : ((target : Int) + (period : Int)) % (period : Int) =
      (target : Int) % (period : Int) := by
    rw [Int.add_emod, Int.emod_self, Int.add_zero, Int.emod_emod]
  rw [Int.sub_emod, same, ← Int.sub_emod]

private theorem backwardRank_step (p start k : Nat) (hp : 0 < p) :
    backwardRank p start k - backwardRank p start (k + 1) ≤ 1 := by
  have next := backwardRank_range p start (k + 1) hp
  have interval : ((backwardRank p start (k + 1) + 1) % (p : Int)) ≤
      backwardRank p start (k + 1) + 1 := by
    have value : 0 ≤ backwardRank p start (k + 1) + 1 := by omega
    have quotient := Int.ediv_nonneg (b := (p : Int)) value (by omega)
    have product := Int.mul_nonneg (a := (p : Int)) (by omega) quotient
    rw [Int.emod_def]
    omega
  have eq : backwardRank p start k = (backwardRank p start (k + 1) + 1) % (p : Int) := by
    unfold backwardRank
    rw [Int.emod_add_emod]
    congr 1
    omega
  omega

private theorem backwardRank_from_zero (period target : Nat) (inside : target < period) :
    backwardRank period 0 target = (((period - target) % period : Nat) : Int) := by
  change (0 - (target : Int)) % (period : Int) = ((period - target : Nat) : Int) % (period : Int)
  rw [Int.ofNat_sub (Nat.le_of_lt inside), Int.emod_eq_emod_iff_emod_sub_eq_zero]
  have difference : (0 - (target : Int)) - ((period : Int) - (target : Int)) = -(period : Int) :=
    by omega
  rw [difference]
  simp

private theorem unitGap_lower (p q : Nat) (hp : 0 < p) (hq : 0 < q) (tick cost : Nat)
    (bound : ∀ f g, RateLimitedCorrections p q (fun _ => p + q) (fun _ => 1) (fun _ => 1) f g →
      phaseCorrection f g (leftAt p q hp tick) - phaseCorrection f g (rightAt p q hq tick) ≤
        (cost : Int)) :
    tick % q + (p - tick % p) % p ≤ cost := by
  let j := tick % q
  let f (k : Nat) := (j : Int) + backwardRank p 0 k
  let g (k : Nat) := backwardRank q j k
  have jSmall : (j : Int) < (q : Int) := by
    change ((tick % q : Nat) : Int) < (q : Int)
    exact_mod_cast (Nat.mod_lt tick hq)
  have origin : f 0 = g 0 := by
    simp [f, g, backwardRank, Int.emod_eq_of_lt (Int.natCast_nonneg _) jSmall]
  have bounded (k : Nat) : (f k - g k).natAbs ≤ p + q := by
    have leftBounds := backwardRank_range p 0 k hp
    have rightBounds := backwardRank_range q j k hq
    dsimp only [f, g]
    omega
  have fStep (k : Nat) : f k - f (k + 1) ≤ 1 := by
    have bound := backwardRank_step p 0 k hp
    dsimp only [f]
    omega
  have gStep (k : Nat) : g k - g (k + 1) ≤ 1 := backwardRank_step q j k hq
  have fPeriod (k : Nat) : f (k + p) = f k := by simp [f, backwardRank_period]
  have gPeriod (k : Nat) : g (k + q) = g k := backwardRank_period q j k
  have limit := bound f g ⟨origin, fPeriod, gPeriod, fun k _ => bounded k,
    fun k _ => fStep k, fun k _ => gStep k⟩
  change f (tick % p) - g (tick % q) ≤ (cost : Int) at limit
  have rightZero : g (tick % q) = 0 := by simp [g, backwardRank, j]
  rw [rightZero, Int.sub_zero] at limit
  dsimp only [f] at limit
  rw [backwardRank_from_zero p _ (Nat.mod_lt tick hp)] at limit
  omega

private theorem integerMean_slack (d extra : Nat) (hd : 0 < d) :
    fixedRateSlack d (d + d * extra) = fun _ => extra := by
  funext k
  rw [fixedRateSlack_shift d d extra k hd (Nat.le_refl d)]
  have baseline (n : Nat) : fractionalFloor d d n = (n : Int) := by
    unfold fractionalFloor
    rw [Nat.mul_comm n d, Nat.mul_div_cancel_left _ hd]
  unfold fixedRateSlack fractionalPulse
  rw [baseline, baseline]
  omega

private theorem zeroClock_walk (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (obs : Nat → Nat) (tick : Nat) :
    WeightedWalk (RateLimitedEdge p q hp hq obs (fun _ => 0) (fun _ => 0))
      (rightAt p q hq tick) 0 (leftAt p q hp tick) := by
  let edge := RateLimitedEdge p q hp hq obs (fun _ => 0) (fun _ => 0)
  let zero (a b : Phase p q) (w : Nat) := edge a b w ∧ w = 0
  have leftStep (k : Nat) (hk : k < p) :
      ∃ w, zero (leftAt p q hp (k + 1)) (leftAt p q hp k) w :=
    ⟨0, Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk, rfl, rfl, rfl⟩))), rfl⟩
  have rightStep (k : Nat) (hk : k < q) :
      ∃ w, zero (rightAt p q hq (k + 1)) (rightAt p q hq k) w :=
    ⟨0, Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hk, rfl, rfl, rfl⟩))), rfl⟩
  have leftCloses : leftAt p q hp p = leftAt p q hp 0 := by simp [leftAt]
  have rightCloses : rightAt p q hq q = rightAt p q hq 0 := by simp [rightAt]
  have leftAtMod : leftAt p q hp (tick % p) = leftAt p q hp tick := by simp [leftAt]
  have rightAtMod : rightAt p q hq (tick % q) = rightAt p q hq tick := by simp [rightAt]
  obtain ⟨x, inbound⟩ := ring_walk_any zero (rightAt p q hq) q rightCloses rightStep
    (tick % q) 0 (Nat.le_of_lt (Nat.mod_lt _ hq)) (Nat.zero_le _)
  obtain ⟨y, outbound⟩ := ring_walk_any zero (leftAt p q hp) p leftCloses leftStep
    0 (tick % p) (Nat.zero_le _) (Nat.le_of_lt (Nat.mod_lt _ hp))
  have link : zero (rightAt p q hq 0) (leftAt p q hp 0) 0 :=
    ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)), rfl⟩
  have assembled := (WeightedWalk.snoc inbound link).append outbound
  rw [rightAtMod, leftAtMod] at assembled
  have zeroCost {a b w} (path : WeightedWalk zero a w b) : w = 0 := by
    induction path with
    | nil => rfl
    | snoc _ step prior => rw [prior, step.2]
  have cost := zeroCost assembled
  rw [cost] at assembled
  exact assembled.mapVertices id (fun _ _ _ step => step.1)

/-- For every admissible pair of periods, the change from mean one to mean
two attains the uniform bound at some tick with constant observation allowance. -/
theorem rationalGap_excess_sharp_attained (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (d : Nat) (hd : 0 < d) (pd : d ∣ p) (qd : d ∣ q) :
    let obs := fun _ : Nat => p + q
    let edge (extra : Nat) := RateLimitedEdge p q hp hq obs
      (fixedRateSlack d (d + extra)) (fixedRateSlack d (d + extra))
    let g := p.gcd q
    let count := ((p + q - 2) / g) * g
    ∃ tick, let a := rightAt p q hq tick
      let b := leftAt p q hp tick
      WeightedWalk (edge 0) a 0 b ∧
      WeightedWalk (edge d) a count b ∧ (∀ w, WeightedWalk (edge d) a w b → count ≤ w) := by
  dsimp only
  let obs := fun _ : Nat => p + q
  let slack (extra : Nat) := fixedRateSlack d (d + extra)
  have zero : slack 0 = fun _ => 0 := by simpa only [slack, Nat.mul_zero] using integerMean_slack d 0 hd
  have unit : slack d = fun _ => 1 := by simpa only [slack, Nat.mul_one] using integerMean_slack d 1 hd
  obtain ⟨tick, chosen⟩ := tick_attains_origin_count p q hp hq
  have low := zeroClock_walk p q hp hq obs tick
  have lower : WeightedWalk (RateLimitedEdge p q hp hq obs (slack 0) (slack 0))
      (rightAt p q hq tick) 0 (leftAt p q hp tick) := by
    rw [zero]
    exact low
  obtain ⟨cost, route, shortest, bounds, _⟩ :=
    rate_limited_corrections_exact p q hp hq obs (slack d) (slack d)
      (rightAt p q hq tick) (leftAt p q hp tick)
  let count := ((p + q - 2) / p.gcd q) * p.gcd q
  have divisible : d ∣ count := Nat.dvd_mul_left_of_dvd (Nat.dvd_gcd pd qd) _
  have upper := rationalGap_excess_sharp_upper p q hp hq d 0 d hd pd qd obs tick 0 cost lower
    (by simpa only [Nat.zero_add, slack] using shortest)
  change cost ≤ 0 + count / d * d at upper
  rw [Nat.div_mul_cancel divisible, Nat.zero_add] at upper
  have costLower : count ≤ cost := by
    rw [unit] at bounds
    exact Nat.le_trans chosen (unitGap_lower p q hp hq tick cost bounds)
  have exactCost : cost = count := Nat.le_antisymm upper costLower
  simp only [exactCost] at route shortest
  exact ⟨tick, lower, route, shortest⟩

end Omega.Computability.ArchiveTables.ArchivePhaseGraph
