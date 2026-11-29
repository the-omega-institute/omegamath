/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import OmegaMath.Computability.ArchiveClockObservationWeights
import all OmegaMath.Computability.ArchiveClockObservationWeights
import all OmegaMath.Computability.ArchiveClockOneActionPeriod
import Init.Omega

/-! Omega original.

A periodic train of nonnegative integer increments adds a prescribed rational
part to both mean charges. The increments cancel in their cumulative gap.
-/

public section
namespace Omega.Computability.ArchiveTables.ArchivePhaseGraph

private def fractionalFloor (d t k : Nat) : Int := (↑(k * t / d) : Int)

private def fractionalPulse (d t k : Nat) : Int :=
  fractionalFloor d t (k + 1) - fractionalFloor d t k

private theorem fractionalFloor_add (d t k m : Nat) (positive : 0 < d) :
    fractionalFloor d t (k + d * m) = fractionalFloor d t k + (↑(m * t) : Int) := by
  unfold fractionalFloor
  rw [Nat.add_mul, Nat.mul_assoc, Nat.add_mul_div_left _ _ positive, ← Int.ofNat_add_ofNat]

private theorem fractionalPulse_nonnegative (d t k : Nat) :
    0 ≤ fractionalPulse d t k := by
  have divLe : k * t / d ≤ (k + 1) * t / d :=
    Nat.div_le_div_right (Nat.mul_le_mul_right t (Nat.le_succ k))
  unfold fractionalPulse fractionalFloor
  omega

private theorem fractionalPulse_periodic (d t k : Nat) (positive : 0 < d) :
    fractionalPulse d t (k + d) = fractionalPulse d t k := by
  unfold fractionalPulse
  have next := fractionalFloor_add d t (k + 1) 1 positive
  have current := fractionalFloor_add d t k 1 positive
  simp only [Nat.mul_one, Nat.one_mul] at next current
  rw [show k + d + 1 = k + 1 + d by omega, next, current]
  omega

private def fractionalStep {S : Type u} (step : S → S) (d : Nat) (positive : 0 < d)
    (state : S × Fin d) : S × Fin d :=
  (step state.1, ⟨(state.2.val + 1) % d, Nat.mod_lt _ positive⟩)

private def fractionalCharge {S : Type u} (charge : S → Int) (d t : Nat)
    (state : S × Fin d) : Int :=
  charge state.1 + fractionalPulse d t state.2.val

private theorem fractionalOrbit {S : Type u} (step : S → S) (d : Nat) (positive : 0 < d)
    (start : S) (k : Nat) :
    clockOrbit (fractionalStep step d positive) (start, ⟨0, positive⟩) k =
      (clockOrbit step start k, ⟨k % d, Nat.mod_lt _ positive⟩) := by
  induction k with
  | zero => simp [clockOrbit]
  | succ k ih =>
    simp only [clockOrbit, ih, fractionalStep, Nat.mod_add_mod]

private theorem fractionalPrefixCharge {S : Type u}
    (step : S → S) (charge : S → Int) (d t : Nat) (positive : 0 < d)
    (start : S) (k : Nat) :
    clockPrefixCharge (fractionalStep step d positive) (fractionalCharge charge d t)
      (start, ⟨0, positive⟩) k = clockPrefixCharge step charge start k + fractionalFloor d t k := by
  induction k with
  | zero => simp [clockPrefixCharge, fractionalFloor]
  | succ k ih =>
    have phase :=
      period_reduces_to_remainder (fractionalPulse d t) d
        (fun k => fractionalPulse_periodic d t k positive) k
    simp only [clockPrefixCharge, ih, fractionalOrbit, fractionalCharge, ← phase]
    unfold fractionalPulse
    omega

private theorem fractional_cycle_mean {S : Type u} (step : S → S) (charge : S → Int)
    (d t period : Nat) (positive : 0 < d) (divides : d ∣ period) (start : S)
    (mean : Int) (oldMean : clockPrefixCharge step charge start period = (period : Int) * mean) :
    (d : Int) * clockPrefixCharge (fractionalStep step d positive) (fractionalCharge charge d t)
      (start, ⟨0, positive⟩) period =
      (period : Int) * ((d : Int) * mean + (t : Int)) := by
  obtain ⟨factor, periodEq⟩ := divides
  have quotient : fractionalFloor d t period = (↑(factor * t) : Int) := by
    rw [periodEq]
    unfold fractionalFloor
    rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ positive]
  rw [fractionalPrefixCharge, oldMean, quotient, Int.mul_add]
  simp only [Int.mul_left_comm (d : Int) (period : Int)]
  rw [Int.mul_add]
  have extra : (d : Int) * (↑(factor * t) : Int) = (period : Int) * (t : Int) := by
    rw [periodEq, ← Int.ofNat_mul_ofNat, ← Int.ofNat_mul_ofNat, Int.mul_assoc]
  rw [extra]

/-- Any common fractional part with denominator dividing both cycle lengths
can be added to the mean without changing the sharp observed gap. -/
theorem weighted_origin_gap_attained_with_fractional_part
    (p q : Nat) (hp : 0 < p) (hq : 0 < q) (d t : Nat) (positive : 0 < d)
    (pDiv : d ∣ p) (qDiv : d ∣ q) (tick : Nat) (cap : Nat → Nat) :
    let edge := WeightedOriginEdge p q hp hq cap
    let start := commonOriginPhase p q hp (leftAt p q hp tick)
    let finish := commonOriginPhase p q hp (rightAt p q hq tick)
    let State := TwoCycleStates p q × Fin d
    ∃ n, WeightedWalk edge start n finish ∧ (∀ m, WeightedWalk edge start m finish → n ≤ m) ∧
      ∃ (step : State → State) (charge : State → Int) (l r : State) (mean : Int),
        (∀ state, 0 < charge state) ∧
        clockOrbit step l p = l ∧ clockOrbit step r q = r ∧
        (d : Int) * clockPrefixCharge step charge l p = (p : Int) * ((d : Int) * mean + (t : Int)) ∧
        (d : Int) * clockPrefixCharge step charge r q = (q : Int) * ((d : Int) * mean + (t : Int)) ∧
        (∀ k, k < p + q - Nat.gcd p q → (clockPrefixGap step charge l r k).natAbs ≤ cap k) ∧
        (clockPrefixGap step charge l r tick).natAbs = n := by
  obtain ⟨n, path, shortest, step, charge, l, r, mean, pos, lBack, rBack, lMean, rMean,
    bounded, sharp⟩ := weighted_origin_gap_attained_by_positive_clocks p q hp hq tick cap
  have sameGap (k : Nat) :
      clockPrefixGap (fractionalStep step d positive) (fractionalCharge charge d t)
        (l, ⟨0, positive⟩) (r, ⟨0, positive⟩) k = clockPrefixGap step charge l r k := by
    simp only [clockPrefixGap, fractionalPrefixCharge]
    omega
  refine ⟨n, path, shortest, fractionalStep step d positive, fractionalCharge charge d t,
    (l, ⟨0, positive⟩), (r, ⟨0, positive⟩), mean, ?_, ?_, ?_,
    fractional_cycle_mean step charge d t p positive pDiv l mean lMean,
    fractional_cycle_mean step charge d t q positive qDiv r mean rMean, ?_, ?_⟩
  · intro state
    have base := pos state.1
    have pulse := fractionalPulse_nonnegative d t state.2.val
    unfold fractionalCharge
    omega
  · rw [fractionalOrbit, lBack]
    simp [Nat.mod_eq_zero_of_dvd pDiv]
  · rw [fractionalOrbit, rBack]
    simp [Nat.mod_eq_zero_of_dvd qDiv]
  · intro k hk
    rw [sameGap]
    exact bounded k hk
  · rw [sameGap]
    exact sharp


end Omega.Computability.ArchiveTables.ArchivePhaseGraph
