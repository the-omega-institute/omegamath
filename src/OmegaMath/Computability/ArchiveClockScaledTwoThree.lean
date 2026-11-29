/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
import all OmegaMath.Computability.ArchiveClockOneActionPeriod
public import OmegaMath.Computability.ArchiveClockExactCycleCutoff
import all OmegaMath.Computability.ArchiveClockExactCycleCutoff
import Init.Omega

/-! Omega original.

For periods `2*d` and `3*d`, four blocks of observed charge gaps suffice
to control all lengths at three times the observed radius. The last
position of a joint period can attain the enlarged radius.
-/

public section

namespace Omega.Computability.ArchiveTables

universe u

private theorem period_of_scaled_two_three
    (x y : Nat → Int) (d : Nat) (a b : Int)
    (hx : ∀ k, x (k + 2*d) = x k + a)
    (hy : ∀ k, y (k + 3*d) = y k + b) (hmean : 3*a = 2*b) (k : Nat) :
    x (k + 6*d) - y (k + 6*d) = x k - y k := by
  have hx₁ := hx k
  have hx₂ := hx (k + 2*d)
  have hx₃ := hx (k + 4*d)
  have hy₁ := hy k
  have hy₂ := hy (k + 3*d)
  rw [show k + 2*d + 2*d = k + 4*d by omega] at hx₂
  rw [show k + 4*d + 2*d = k + 6*d by omega] at hx₃
  rw [show k + 3*d + 3*d = k + 6*d by omega] at hy₂
  omega

private theorem period_reduces_to_remainder {α : Type} (f : Nat → α) (p : Nat)
    (hp : ∀ k, f (k + p) = f k) (k : Nat) :
    f k = f (k % p) := by
  have repeated (q : Nat) : f (k % p + p*q) = f (k % p) := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, hp, ih]
  calc
    f k = f (k % p + p * (k / p)) := congrArg f (Nat.mod_add_div k p).symm
    _ = f (k % p) := repeated (k / p)

/-- Bounds on the first four blocks of two equal-mean trajectories with periods
`2*d` and `3*d` bound every subsequent gap by three times the prefix bound. -/
private theorem archiveClock_two_three_radius_from_four_blocks
    (x y : Nat → Int) (d : Nat) (a b r : Int) (hd : 0 < d)
    (hx : ∀ k, x (k + 2*d) = x k + a)
    (hy : ∀ k, y (k + 3*d) = y k + b) (hmean : 3*a = 2*b)
    (hprefix : ∀ k, k < 4*d → -(2*r) ≤ x k - y k ∧ x k - y k ≤ 2*r) :
    ∀ k, -(6*r) ≤ x k - y k ∧ x k - y k ≤ 6*r := by
  have hlocal : ∀ k, k < 6*d → -(6*r) ≤ x k - y k ∧ x k - y k ≤ 6*r := by
    intro k hk
    by_cases h₄ : k < 4*d
    · have := hprefix k h₄
      omega
    by_cases h₅ : k < 5*d
    · let j := k - 4*d
      have hj : j < d := by dsimp [j]; omega
      have hk' : k = j + 4*d := by dsimp [j]; omega
      have hx₁ := hx j
      have hx₂ := hx (j + 2*d)
      have hx₃ := hx (j + d)
      have hy₁ := hy j
      have hy₂ := hy (j + d)
      rw [show j + 2*d + 2*d = j + 4*d by omega] at hx₂
      rw [show j + d + 2*d = j + 3*d by omega] at hx₃
      rw [show j + d + 3*d = j + 4*d by omega] at hy₂
      have h₀ := hprefix j (by omega)
      have h₁ := hprefix (j + d) (by omega)
      have h₃ := hprefix (j + 3*d) (by omega)
      rw [hk']
      omega
    · let j := k - 5*d
      have hj : j < d := by dsimp [j]; omega
      have hk' : k = j + 5*d := by dsimp [j]; omega
      have hx₁ := hx j
      have hx₂ := hx (j + 3*d)
      have hy₁ := hy j
      have hy₂ := hy (j + 2*d)
      rw [show j + 3*d + 2*d = j + 5*d by omega] at hx₂
      rw [show j + 2*d + 3*d = j + 5*d by omega] at hy₂
      have h₀ := hprefix j (by omega)
      have h₂ := hprefix (j + 2*d) (by omega)
      have h₃ := hprefix (j + 3*d) (by omega)
      rw [hk']
      omega
  intro k
  let gap (j : Nat) := x j - y j
  have periodic := period_of_scaled_two_three x y d a b hx hy hmean
  have reduction := period_reduces_to_remainder gap (6*d) periodic k
  have hmod := hlocal (k % (6*d)) (Nat.mod_lt _ (by omega))
  change gap k = gap (k % (6*d)) at reduction
  change -(6*r) ≤ gap k ∧ gap k ≤ 6*r
  rw [reduction]
  exact hmod

private def twoCorrection (d : Nat) (r : Int) (k : Nat) : Int :=
  if k % d = d - 1 ∧ k / d % 2 = 1 then 4*r else 0

private def threeCorrection (d : Nat) (r : Int) (k : Nat) : Int :=
  if k % d = d - 1 then
    if k / d % 3 = 2 then -(2*r) else 2*r
  else 0

private theorem clockPrefixCharge_with_baseline
    {S : Type} (step : S → S) (potential : S → Int) (baseline : Int) (start : S) (n : Nat) :
    clockPrefixCharge step (fun state => baseline + potential (step state) - potential state) start n =
      (↑n : Int)*baseline + potential (clockOrbit step start n) - potential start := by
  induction n with
  | zero => simp [clockPrefixCharge, clockOrbit]
  | succ n ih =>
    simp only [clockPrefixCharge, clockOrbit, ih, ← Int.ofNat_add_ofNat, Int.add_mul]
    omega

/-- The factor of three is attained by positive-charge finite cycles. The first
gap above twice the radius occurs at the last phase of the joint period. -/
theorem archiveClock_two_three_finite_radius_factor_sharp (d : Nat) (r : Int)
    (hd : 2 ≤ d) (hr : 0 ≤ r) :
    let State := TwoCycleStates (2*d) (3*d)
    ∃ (step : State → State) (charge : State → Int) (left right : State),
      (∀ s, 0 < charge s) ∧
      clockOrbit step left (2*d) = left ∧ clockOrbit step right (3*d) = right ∧
      clockPrefixCharge step charge left (2*d) = (↑(2*d) : Int) * (4*r+1) ∧
      clockPrefixCharge step charge right (3*d) = (↑(3*d) : Int) * (4*r+1) ∧
      (∀ k, k < 6*d - 1 → -(2*r) ≤ clockPrefixGap step charge left right k ∧
        clockPrefixGap step charge left right k ≤ 2*r) ∧
      clockPrefixGap step charge left right (6*d - 1) = 6*r := by
  let p := 2*d
  let q := 3*d
  have hp : 1 < p := by dsimp [p]; omega
  have hq : 1 < q := by dsimp [q]; omega
  let positive := cyclePositive p q hp hq
  let step := cycleStep p q positive
  let left := cycleStart p q positive false
  let right := cycleStart p q positive true
  let potential (s : TwoCycleStates p q) :=
    if s.1 then threeCorrection d r s.2.val else twoCorrection d r s.2.val
  let baseline := 4*r+1
  let charge (s : TwoCycleStates p q) := baseline + potential (step s) - potential s
  have leftReturn : clockOrbit step left p = left := by
    dsimp only [step, left]
    rw [clockOrbit_two_cycles]
    simp [cyclePeriod, cycleStart]
  have rightReturn : clockOrbit step right q = right := by
    dsimp only [step, right]
    rw [clockOrbit_two_cycles]
    simp [cyclePeriod, cycleStart]
  have bounds (s : TwoCycleStates p q) :
      (if s.1 then -(2*r) else 0) ≤ potential s ∧
      potential s ≤ (if s.1 then 2*r else 4*r) := by
    obtain ⟨side, phase⟩ := s
    cases side <;> simp only [potential, Bool.false_eq_true, ite_false, ite_true]
    · unfold twoCorrection
      split <;> omega
    · unfold threeCorrection
      split
      · split <;> omega
      · omega
  have startLeft : potential left = 0 := by simp [potential, left, cycleStart, twoCorrection]
  have startRight : potential right = 0 := by
    have first : 0 ≠ d - 1 := by omega
    simp [potential, right, cycleStart, threeCorrection, first]
  have leftPeriod (k : Nat) : twoCorrection d r (k+p) = twoCorrection d r k := by
    unfold twoCorrection p
    have hdpos : 0 < d := by omega
    rw [Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ hdpos]
    rw [show (k / d + 2) % 2 = k / d % 2 by omega]
  have rightPeriod (k : Nat) : threeCorrection d r (k+q) = threeCorrection d r k := by
    unfold threeCorrection q
    have hdpos : 0 < d := by omega
    rw [Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ hdpos]
    rw [show (k / d + 3) % 3 = k / d % 3 by omega]
  have gap (k : Nat) :
      clockPrefixGap step charge left right k = twoCorrection d r k - threeCorrection d r k := by
    unfold clockPrefixGap
    change clockPrefixCharge step (fun s => baseline + potential (step s) - potential s) left k -
      clockPrefixCharge step (fun s => baseline + potential (step s) - potential s) right k = _
    rw [clockPrefixCharge_with_baseline, clockPrefixCharge_with_baseline, startLeft, startRight]
    dsimp only [step, left, right]
    rw [clockOrbit_two_cycles, clockOrbit_two_cycles]
    simp only [potential, cyclePeriod, Bool.false_eq_true, ite_false, ite_true, Int.sub_zero]
    rw [← period_reduces_to_remainder _ p leftPeriod k,
      ← period_reduces_to_remainder _ q rightPeriod k]
    omega
  refine ⟨step, charge, left, right, ?_, leftReturn, rightReturn, ?_, ?_, ?_, ?_⟩
  · intro s
    have hs := bounds s
    have hn := bounds (step s)
    have same : (step s).1 = s.1 := rfl
    rw [same] at hn
    dsimp only [charge, baseline]
    by_cases side : s.1 = true
    · simp only [side, ite_true] at hs hn
      omega
    · simp [side] at hs hn
      omega
  · change clockPrefixCharge step (fun s => baseline + potential (step s) - potential s)
       left p = (↑p : Int) * baseline
    rw [clockPrefixCharge_with_baseline, leftReturn]
    omega
  · change clockPrefixCharge step (fun s => baseline + potential (step s) - potential s)
       right q = (↑q : Int) * baseline
    rw [clockPrefixCharge_with_baseline, rightReturn]
    omega
  · intro k hk
    rw [gap]
    by_cases hz : k % d = d - 1
    · have hdpos : 0 < d := by omega
      have hq₆ : k / d < 6 := (Nat.div_lt_iff_lt_mul hdpos).2 (by omega)
      have hq_ne : k / d ≠ 5 := by
        intro heq
        have hs := Nat.mod_add_div k d
        rw [hz, heq] at hs
        omega
      have hq_nonnegative := Nat.zero_le (k / d)
      have cases : k / d = 0 ∨ k / d = 1 ∨ k / d = 2 ∨ k / d = 3 ∨ k / d = 4 := by
        omega
      rcases cases with h | h | h | h | h <;>
        simp [twoCorrection, threeCorrection, hz, h] <;> omega
    · simp [twoCorrection, threeCorrection, hz]
      omega
  · rw [gap]
    have hdpos : 0 < d := by omega
    have hquot : (6*d - 1) / d = 5 :=
      (Nat.div_eq_iff hdpos).2 (by constructor <;> omega)
    have hrem : (6*d - 1) % d = d - 1 := by
      have hs := Nat.mod_add_div (6*d - 1) d
      rw [hquot] at hs
      omega
    simp [twoCorrection, threeCorrection, hquot, hrem]
    omega

/-- For equal mean cycle charges, a radius bound through the first four blocks
from a common cycle-entry boundary controls every length at triple radius. -/
theorem archiveClock_two_three_radius_of_window {S : Type u}
    (step : S → S) (charge : S → Int) (left right : S)
    (tail d : Nat) (r : Int) (hd : 0 < d)
    (leftReturns : clockOrbit step left (tail+2*d) = clockOrbit step left tail)
    (rightReturns : clockOrbit step right (tail+3*d) = clockOrbit step right tail)
    (equalMean : 3*(clockPrefixCharge step charge left (tail+2*d) -
         clockPrefixCharge step charge left tail) =
      2*(clockPrefixCharge step charge right (tail+3*d) -
         clockPrefixCharge step charge right tail))
    (tested : ∀ k, k < tail+4*d → -(2*r) ≤ clockPrefixGap step charge left right k ∧
      clockPrefixGap step charge left right k ≤ 2*r) :
    ∀ k, -(6*r) ≤ clockPrefixGap step charge left right k ∧
      clockPrefixGap step charge left right k ≤ 6*r := by
  let x (k : Nat) := clockPrefixCharge step charge left (tail+k)
  let y (k : Nat) := clockPrefixCharge step charge right (tail+k)
  have hleft (k : Nat) : x (k+2*d) = x k + (x (2*d) - x 0) := by
    have delta := archivePrefix_period_charge step charge left tail (2*d) k leftReturns
    dsimp [x]
    omega
  have hright (k : Nat) : y (k+3*d) = y k + (y (3*d) - y 0) := by
    have delta := archivePrefix_period_charge step charge right tail (3*d) k rightReturns
    dsimp [y]
    omega
  have hmean : 3*(x (2*d) - x 0) = 2*(y (3*d) - y 0) := by
    simpa [x, y] using equalMean
  have testedGap (k : Nat) (hk : k < 4*d) :
      -(2*r) ≤ x k - y k ∧ x k - y k ≤ 2*r :=
    tested (tail+k) (by omega)
  intro k
  by_cases before : k < tail
  · have := tested k (by omega)
    omega
  have derived :=
    archiveClock_two_three_radius_from_four_blocks x y d _ _ r hd hleft hright hmean
      testedGap (k-tail)
  have atTime : tail+(k-tail) = k := by omega
  simpa only [x, y, atTime, clockPrefixGap] using derived

end Omega.Computability.ArchiveTables
