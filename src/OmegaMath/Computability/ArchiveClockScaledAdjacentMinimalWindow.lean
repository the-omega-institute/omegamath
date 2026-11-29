/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import OmegaMath.Computability.ArchiveClockScaledTwoThree
import all OmegaMath.Computability.ArchiveClockScaledTwoThree
import all OmegaMath.Computability.ArchiveClockOneActionPeriod
import Init.Omega

/-! Omega original.

The scaled adjacent-period observation window cannot omit its final tick.
Two positive-charge cycles can match all earlier readings and carry any
specified nonnegative charge gap at that tick.
-/

public section

namespace Omega.Computability.ArchiveTables

private def terminalPhase (d period phase : Nat) (cap : Int) (k : Nat) : Int :=
  if k % d = d - 1 ∧ k / d % period = phase then cap else 0

private theorem terminalPhase_repeat (d period phase : Nat) (cap : Int) (hd : 0 < d) (k : Nat) :
    terminalPhase d period phase cap (k + period * d) = terminalPhase d period phase cap k := by
  simp only [terminalPhase, Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ hd,
    Nat.add_mod_right]

private theorem primitiveTerminalPhases_same (p k : Nat) (hp : 1 < p) (hk : k < 2*p-1) :
    k % p = p-1 ↔ k % (p+1) = p-1 := by
  by_cases below : k < p
  · rw [Nat.mod_eq_of_lt below, Nat.mod_eq_of_lt (by omega : k < p+1)]
  by_cases middle : k = p
  · subst k
    rw [Nat.mod_self, Nat.mod_eq_of_lt (Nat.lt_succ_self p)]
    omega
  · let j := k-(p+1)
    have pos : k = p+1+j := by dsimp [j]; omega
    have lt : j+1 < p-1 := by omega
    rw [pos]
    have lm : (p+1+j)%p = j+1 := by
      rw [show p+1+j = p+(j+1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have rm : (p+1+j)%(p+1) = j := by
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : j<p+1)]
    rw [lm, rm]
    omega

/-- If the last tick of the observation window is omitted, two periodic
corrections can agree exactly on all observed ticks and have arbitrary gap
at that tick. -/
private theorem scaledAdjacentPeriods_shorter_window_fails (p d amplitude : Nat)
    (hp : 1 < p) (hd : 0 < d) :
    ∃ left right : Nat → Int, left 0 = 0 ∧ right 0 = 0 ∧
      (∀ k, left (k+p*d) = left k) ∧ (∀ k, right (k+(p+1)*d) = right k) ∧
      (∀ k, 0 ≤ left k ∧ left k ≤ (↑amplitude : Int) ∧ 0 ≤ right k ∧ right k ≤ (↑amplitude : Int)) ∧
      (∀ k, k < (2*p)*d-1 → left k = right k) ∧
      left ((2*p)*d-1) - right ((2*p)*d-1) = amplitude := by
  let l := terminalPhase d p (p-1) amplitude
  let r := terminalPhase d (p+1) (p-1) amplitude
  have nonzero : (0:Nat) ≠ p-1 := by omega
  have hPrimer : 2*p-1+1 = 2*p := by omega
  have position : (2*p)*d-1 = (2*p-1)*d+(d-1) := by
    have expanded : (2*p)*d = (2*p-1)*d+d := calc
      _ = ((2*p-1)+1)*d := congrArg (fun n : Nat => n*d) hPrimer.symm
      _ = _ := by rw [Nat.add_mul, Nat.one_mul]
    rw [expanded]
    omega
  have division : ((2*p-1)*d+(d-1))/d = 2*p-1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd,
      Nat.div_eq_of_lt (by omega : d-1 < d), Nat.zero_add]
  have residue : ((2*p-1)*d+(d-1))%d = d-1 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : d-1 < d)]
  refine ⟨l, r, by simp [l, terminalPhase, nonzero], by simp [r, terminalPhase, nonzero], ?_, ?_, ?_, ?_, ?_⟩
  · exact terminalPhase_repeat d p (p-1) amplitude hd
  · exact terminalPhase_repeat d (p+1) (p-1) amplitude hd
  · intro k
    have positive : 0 ≤ (↑amplitude : Int) := Int.natCast_nonneg amplitude
    dsimp only [l, r, terminalPhase]
    split <;> split <;> omega
  · intro k hk
    by_cases phase : k%d = d-1
    · have lt : k/d < 2*p := (Nat.div_lt_iff_lt_mul hd).2 (by omega)
      have q_ne : k/d ≠ 2*p-1 := by
        intro equal
        have decomp := Nat.div_add_mod k d
        rw [equal, phase, Nat.mul_comm d (2*p-1), ← position] at decomp
        omega
      have same := primitiveTerminalPhases_same p (k/d) hp (by omega)
      simp only [l, r, terminalPhase, phase, eq_self, true_and]
      simp only [same]
    · simp [l, r, terminalPhase, phase]
  · rw [position]
    dsimp only [l, r, terminalPhase]
    rw [division, residue]
    have lm : (2*p-1)%p = p-1 := by
      rw [show 2*p-1 = p+(p-1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have rm : (2*p-1)%(p+1) = p-2 := by
      rw [show 2*p-1 = p+1+(p-2) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [lm, rm]
    simp [show p-2 ≠ p-1 by omega]

/-- Positive-charge finite cycles give the same sharp obstruction with
actual accumulated charges. -/
theorem archiveClock_scaledAdjacentPeriods_window_necessary (p d amplitude : Nat)
    (hp : 1 < p) (hd : 0 < d) :
    let State := TwoCycleStates (p*d) ((p+1)*d)
    let baseline := (↑amplitude : Int)+1
    ∃ (step : State → State) (charge : State → Int) (left right : State),
      (∀ s, 0 < charge s) ∧
      clockOrbit step left (p*d) = left ∧ clockOrbit step right ((p+1)*d) = right ∧
      clockPrefixCharge step charge left (p*d) = (↑(p*d) : Int)*baseline ∧
      clockPrefixCharge step charge right ((p+1)*d) = (↑((p+1)*d) : Int)*baseline ∧
      (∀ k, k < (2*p)*d-1 → clockPrefixGap step charge left right k = 0) ∧
      clockPrefixGap step charge left right ((2*p)*d-1) = (↑amplitude : Int) := by
  obtain ⟨f, g, fZero, gZero, fPeriod, gPeriod, bounds, early, peak⟩ :=
    scaledAdjacentPeriods_shorter_window_fails p d amplitude hp hd
  let l := p*d
  let r := (p+1)*d
  have hl : 1 < l := calc
    1 < p := hp
    _ ≤ l := Nat.le_mul_of_pos_right _ hd
  have hr : 1 < r := calc
    1 < p+1 := by omega
    _ ≤ r := Nat.le_mul_of_pos_right _ hd
  let positive := cyclePositive l r hl hr
  let step := cycleStep l r positive
  let left := cycleStart l r positive false
  let right := cycleStart l r positive true
  let potential (s : TwoCycleStates l r) :=
    if s.1 then g s.2.val else f s.2.val
  let baseline := (↑amplitude : Int)+1
  let charge (s : TwoCycleStates l r) := baseline + potential (step s) - potential s
  have leftReturns : clockOrbit step left l = left := by
    dsimp only [step, left]
    rw [clockOrbit_two_cycles]
    simp [cyclePeriod, cycleStart]
  have rightReturns : clockOrbit step right r = right := by
    dsimp only [step, right]
    rw [clockOrbit_two_cycles]
    simp [cyclePeriod, cycleStart]
  have leftStart : potential left = 0 := by simp [potential, left, cycleStart, fZero]
  have rightStart : potential right = 0 := by simp [potential, right, cycleStart, gZero]
  have potentialBound (s : TwoCycleStates l r) :
      0 ≤ potential s ∧ potential s ≤ (↑amplitude : Int) := by
    have ⟨flo, fhi, glo, ghi⟩ := bounds s.2.val
    dsimp only [potential]
    split
    · exact ⟨glo, ghi⟩
    · exact ⟨flo, fhi⟩
  have gap (k : Nat) : clockPrefixGap step charge left right k = f k - g k := by
    unfold clockPrefixGap
    change clockPrefixCharge step (fun s => baseline + potential (step s) - potential s) left k -
      clockPrefixCharge step (fun s => baseline + potential (step s) - potential s) right k = _
    rw [clockPrefixCharge_with_baseline, clockPrefixCharge_with_baseline, leftStart, rightStart]
    dsimp only [step, left, right]
    rw [clockOrbit_two_cycles, clockOrbit_two_cycles]
    simp only [potential, cyclePeriod, Bool.false_eq_true, ite_false, ite_true, Int.sub_zero]
    rw [← period_reduces_to_remainder _ l fPeriod k,
      ← period_reduces_to_remainder _ r gPeriod k]
    omega
  refine ⟨step, charge, left, right, ?_, leftReturns, rightReturns, ?_, ?_, ?_, ?_⟩
  · intro state
    have next := (potentialBound (step state)).1
    have current := (potentialBound state).2
    dsimp only [charge, baseline]
    omega
  · change clockPrefixCharge step (fun s => baseline + potential (step s) - potential s)
      left l = (↑l : Int)*baseline
    rw [clockPrefixCharge_with_baseline, leftReturns]
    omega
  · change clockPrefixCharge step (fun s => baseline + potential (step s) - potential s)
      right r = (↑r : Int)*baseline
    rw [clockPrefixCharge_with_baseline, rightReturns]
    omega
  · intro k hk
    rw [gap, early k hk, Int.sub_self]
  · rw [gap]
    exact peak

end Omega.Computability.ArchiveTables
