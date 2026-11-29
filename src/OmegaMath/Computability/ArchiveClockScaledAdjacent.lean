/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import OmegaMath.Computability.ArchiveClockScaledTwoThree
import all OmegaMath.Computability.ArchiveClockAdjacentPeriods
import all OmegaMath.Computability.ArchiveClockScaledTwoThree
import all OmegaMath.Computability.ArchiveClockExactCycleCutoff
import all OmegaMath.Computability.ArchiveClockOneActionPeriod
import Init.Omega

/-! Omega original.

For cycle periods with adjacent reduced lengths, each residue class has a
chain of observed phase pairs. The chain gives the sharp uniform gap bound
and a finite clock attaining it.
-/

public section

namespace Omega.Computability.ArchiveTables

universe u

private def fullPhaseChain (p : Nat) (left right : Nat → Int) (k : Nat) : Int :=
  if k = 0 then right p
  else if k % 2 = 1 then left (k / 2)
  else right (k / 2 - 1)

private theorem fullPhaseChain_left (p : Nat) (left right : Nat → Int) (i : Nat) :
    fullPhaseChain p left right (2*i+1) = left i := by
  simp [fullPhaseChain, show (2*i+1)%2 = 1 by omega, show (2*i+1)/2 = i by omega]

private theorem fullPhaseChain_right (p : Nat) (left right : Nat → Int) (j : Nat) :
    fullPhaseChain p left right (2*j+2) = right j := by
  simp [fullPhaseChain]

/-- Allow a nonzero initial gap at a residue class. The first (2p) tested
edges join every phase of two trajectories with adjacent primitive periods. -/
private theorem adjacentPhase_window_controls_all_gaps (p cap : Nat) (hp : 1 < p)
    (left right : Nat → Int)
    (tested : ∀ k, k < 2*p → (left (k%p) - right (k%(p+1))).natAbs ≤ cap) :
    ∀ k, (left (k%p) - right (k%(p+1))).natAbs ≤ (2*p-1)*cap := by
  let label := fullPhaseChain p left right
  have diagonal (i : Nat) (small : i < p) : (left i - right i).natAbs ≤ cap := by
    simpa only [Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt (by omega : i < p+1)] using
      tested i (by omega)
  have crossing (i : Nat) (small : i+1 < p) : (left (i+1) - right i).natAbs ≤ cap := by
    have lm : (p+1+i)%p = i+1 := by
      rw [show p+1+i = p+(i+1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt small]
    have rm : (p+1+i)%(p+1) = i := by
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : i < p+1)]
    simpa only [lm, rm] using tested (p+1+i) (by omega)
  have closing : (right p - left 0).natAbs ≤ cap := by
    simpa only [Nat.mod_self, Nat.mod_eq_of_lt (Nat.lt_succ_self p), absolute_gap_swap] using
      tested p (by omega)
  have adjacent (k : Nat) (inside : k+1 < 2*p+1) : (label k - label (k+1)).natAbs ≤ cap := by
    by_cases zero : k = 0
    · subst k
      change (right p - fullPhaseChain p left right 1).natAbs ≤ cap
      rw [show (1:Nat) = 2*0+1 by decide, fullPhaseChain_left]
      exact closing
    by_cases odd : k%2 = 1
    · let i := k/2
      have here : k = 2*i+1 := by dsimp [i]; omega
      have next : k+1 = 2*i+2 := by omega
      have small : i < p := by omega
      change (fullPhaseChain p left right k - fullPhaseChain p left right (k+1)).natAbs ≤ cap
      rw [next, here, fullPhaseChain_left, fullPhaseChain_right]
      exact diagonal i small
    · let i := k/2-1
      have here : k = 2*i+2 := by dsimp [i]; omega
      have next : k+1 = 2*(i+1)+1 := by omega
      have small : i+1 < p := by omega
      change (fullPhaseChain p left right k - fullPhaseChain p left right (k+1)).natAbs ≤ cap
      rw [next, here, fullPhaseChain_right, fullPhaseChain_left, absolute_gap_swap]
      exact crossing i small
  intro k
  let i := k%p
  let j := k%(p+1)
  let u := 2*i+1
  let v := if j = p then 0 else 2*j+2
  have iSmall : i < p := Nat.mod_lt _ (by omega)
  have jSmall : j < p+1 := Nat.mod_lt _ (by omega)
  have uBound : 0 < u ∧ u ≤ 2*p-1 := by dsimp [u]; omega
  have vBound : v ≤ 2*p := by dsimp [v]; split <;> omega
  have atU : label u = left i := fullPhaseChain_left p left right i
  have atV : label v = right j := by
    dsimp only [v, label]
    split
    next last => rw [last]; rfl
    next before => exact fullPhaseChain_right p left right j
  change (left i - right j).natAbs ≤ _
  rw [← atU, ← atV]
  by_cases ordered : u ≤ v
  · have within : u + (v-u) < 2*p+1 := by omega
    have walk := chain_gap_le label (2*p+1) cap adjacent u (v-u) within
    rw [show u+(v-u) = v by omega] at walk
    exact Nat.le_trans walk (Nat.mul_le_mul_right cap (by omega))
  · have within : v + (u-v) < 2*p+1 := by omega
    have walk := chain_gap_le label (2*p+1) cap adjacent v (u-v) within
    rw [show v+(u-v) = u by omega] at walk
    rw [absolute_gap_swap]
    exact Nat.le_trans walk (Nat.mul_le_mul_right cap (by omega))

/-- Splitting into residues extends the phase-chain bound to scaled adjacent
periods. This lemma uses periodic corrections with the common drift removed. -/
private theorem scaledAdjacentPeriod_window_controls_all_gaps (p d cap : Nat)
    (hp : 1 < p) (hd : 0 < d) (left right : Nat → Int)
    (hleft : ∀ k, left (k+p*d) = left k)
    (hright : ∀ k, right (k+(p+1)*d) = right k)
    (tested : ∀ k, k < (2*p)*d → (left k - right k).natAbs ≤ cap) :
    ∀ k, (left k - right k).natAbs ≤ (2*p-1)*cap := by
  intro k
  let residue := k % d
  let q := k / d
  let x (n : Nat) := left (n*d+residue)
  let y (n : Nat) := right (n*d+residue)
  have ltResidue : residue < d := Nat.mod_lt k hd
  have leftPeriod (j : Nat) : x (j+p) = x j := by
    dsimp only [x]
    rw [Nat.add_mul, Nat.add_right_comm, hleft]
  have rightPeriod (j : Nat) : y (j+(p+1)) = y j := by
    dsimp only [y]
    rw [Nat.add_mul, Nat.add_right_comm, hright]
  have leftPhase (j : Nat) : x j = x (j%p) :=
    period_reduces_to_remainder x p leftPeriod j
  have rightPhase (j : Nat) : y j = y (j%(p+1)) :=
    period_reduces_to_remainder y (p+1) rightPeriod j
  have testedPhases (j : Nat) (hj : j < 2*p) :
      (x (j%p) - y (j%(p+1))).natAbs ≤ cap := by
    rw [← leftPhase, ← rightPhase]
    have ceiling : (j+1)*d ≤ (2*p)*d :=
      Nat.mul_le_mul_right d (by omega)
    rw [Nat.add_mul, Nat.one_mul] at ceiling
    exact tested (j*d+residue) (by omega)
  have all := adjacentPhase_window_controls_all_gaps p cap hp x y testedPhases q
  rw [← leftPhase, ← rightPhase] at all
  have position : q*d+residue = k := by
    dsimp only [q, residue]
    rw [Nat.mul_comm]
    exact Nat.div_add_mod k d
  simpa only [x, y, position] using all

private def leftRamp (cap i : Nat) : Int := (2*(↑i : Int)+1)*(↑cap : Int)

private def rightRamp (p cap i : Nat) : Int :=
  if i = p then 0 else (2*(↑i : Int)+2)*(↑cap : Int)

private theorem ramp_on_observed_edges (p cap k : Nat) (_hp : 1 < p) (hk : k < 2*p) :
    (leftRamp cap (k%p) - rightRamp p cap (k%(p+1))).natAbs ≤ cap := by
  by_cases below : k < p
  · rw [Nat.mod_eq_of_lt below, Nat.mod_eq_of_lt (by omega : k < p+1)]
    unfold leftRamp rightRamp
    rw [ite_eq_right (by omega)]
    have gap : (2*(↑k : Int)+1)*(↑cap : Int) - (2*(↑k : Int)+2)*(↑cap : Int) =
        -(↑cap : Int) := by
      rw [← Int.sub_mul]
      have coeff : 2*(↑k : Int)+1-(2*(↑k : Int)+2) = -1 := by omega
      rw [coeff]
      simp
    rw [gap, Int.natAbs_neg, Int.natAbs_natCast] <;> exact Nat.le_refl _
  by_cases atEnd : k = p
  · subst k
    rw [Nat.mod_self, Nat.mod_eq_of_lt (Nat.lt_succ_self p)]
    simp [leftRamp, rightRamp]
  · let i := k-(p+1)
    have ti : k = p+1+i := by dsimp [i]; omega
    have iSmall : i+1 < p := by omega
    have lm : (p+1+i)%p = i+1 := by
      rw [show p+1+i = p+(i+1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt iSmall]
    have rm : (p+1+i)%(p+1) = i := by
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : i < p+1)]
    rw [ti, lm, rm]
    unfold leftRamp rightRamp
    rw [ite_eq_right (by omega), ← Int.sub_mul]
    have coeff : 2*(↑(i+1) : Int)+1-(2*(↑i : Int)+2) = 1 := by omega
    rw [coeff]
    simp

/-- For any scale above one, the enlarged factor is attained on the last
phase of the joint period while both periodic corrections start at zero. -/
private theorem scaledAdjacentPeriod_window_factor_attained (p d cap : Nat)
    (hp : 1 < p) (hd : 1 < d) :
    ∃ left right : Nat → Int, left 0 = 0 ∧ right 0 = 0 ∧
      (∀ k, left (k+p*d) = left k) ∧ (∀ k, right (k+(p+1)*d) = right k) ∧
      (∀ k, 0 ≤ left k ∧ left k ≤ (2*(↑p : Int)+2)*(↑cap : Int) ∧
        0 ≤ right k ∧ right k ≤ (2*(↑p : Int)+2)*(↑cap : Int)) ∧
      (∀ k, k < (2*p)*d → (left k - right k).natAbs ≤ cap) ∧
      (left (p*(p+1)*d-1) - right (p*(p+1)*d-1)).natAbs = (2*p-1)*cap := by
  let left (k : Nat) :=
    if k%d = d-1 then leftRamp cap ((k/d)%p) else 0
  let right (k : Nat) :=
    if k%d = d-1 then rightRamp p cap ((k/d)%(p+1)) else 0
  have hdpos : 0 < d := by omega
  have hzero : 0 ≠ d-1 := by omega
  refine ⟨left, right, by simp [left, hzero], by simp [right, hzero], ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    simp [left, Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ hdpos]
  · intro k
    simp [right, Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ hdpos]
  · intro k
    have capNonnegative : 0 ≤ (↑cap : Int) := Int.natCast_nonneg cap
    have leftPhase : k/d%p < p := Nat.mod_lt _ (by omega)
    have rightPhase : k/d%(p+1) < p+1 := Nat.mod_lt _ (by omega)
    have rightBound : 0 ≤ rightRamp p cap (k/d%(p+1)) ∧
        rightRamp p cap (k/d%(p+1)) ≤ (2*(↑p : Int)+2)*(↑cap : Int) := by
      unfold rightRamp
      split
      · exact ⟨Int.le_refl _, Int.mul_nonneg (by omega) capNonnegative⟩
      · exact ⟨Int.mul_nonneg (by omega) capNonnegative,
          Int.mul_le_mul_of_nonneg_right (by omega) capNonnegative⟩
    by_cases phase : k%d = d-1
    · simp only [left, right, phase, ite_true, leftRamp]
      exact ⟨Int.mul_nonneg (by omega) capNonnegative,
        Int.mul_le_mul_of_nonneg_right (by omega) capNonnegative, rightBound⟩
    · simp only [left, right, phase, ite_false]
      exact ⟨Int.le_refl _, Int.mul_nonneg (by omega) capNonnegative,
        Int.le_refl _, Int.mul_nonneg (by omega) capNonnegative⟩
  · intro k hk
    by_cases phase : k%d = d-1
    · have qlt : k/d < 2*p := (Nat.div_lt_iff_lt_mul hdpos).2 hk
      simpa [left, right, phase] using ramp_on_observed_edges p cap (k/d) hp qlt
    · simp [left, right, phase]
  · let n := p*(p+1)-1
    have nPlus : n+1 = p*(p+1) := by
      have positive := Nat.mul_pos (by omega : 0 < p) (by omega : 0 < p+1)
      dsimp only [n]
      omega
    have position : p*(p+1)*d-1 = n*d+(d-1) := by
      rw [← nPlus, Nat.add_mul, Nat.one_mul]
      omega
    have division : (n*d+(d-1))/d = n := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hdpos,
        Nat.div_eq_of_lt (by omega : d-1 < d), Nat.zero_add]
    have residue : (n*d+(d-1))%d = d-1 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : d-1 < d)]
    have nLeft : n = p*p+(p-1) := by
      have eq : p*(p+1) = p*p+p := by rw [Nat.mul_succ]
      omega
    have nRight : n = (p-1)*(p+1)+p := by
      have eq := Nat.add_mul (p-1) 1 (p+1)
      rw [show p-1+1 = p by omega, Nat.one_mul] at eq
      omega
    have lastLeft : n%p = p-1 := by
      rw [nLeft, Nat.add_comm, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by omega : p-1 < p)]
    have lastRight : n%(p+1) = p := by
      rw [nRight, Nat.add_comm, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by omega : p < p+1)]
    rw [position]
    dsimp only [left, right]
    rw [residue, division, lastLeft, lastRight]
    simp only [eq_self, ite_true, leftRamp, rightRamp, Int.sub_zero]
    have coeff : 2*(↑(p-1) : Int)+1 = (↑(2*p-1) : Int) := by omega
    rw [coeff, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]

/-- Two actual trajectories with common entry boundary and equal mean charge.
The bound allows different costs before the shared cycle-entry boundary. -/
theorem archiveClock_scaledAdjacentPeriods_window {S : Type u}
    (step : S → S) (charge : S → Int) (left right : S)
    (tail p d cap : Nat) (hp : 1 < p) (hd : 0 < d)
    (leftReturns : clockOrbit step left (tail+p*d) = clockOrbit step left tail)
    (rightReturns : clockOrbit step right (tail+(p+1)*d) = clockOrbit step right tail)
    (equalMean : (↑(p+1) : Int) * (clockPrefixCharge step charge left (tail+p*d) -
        clockPrefixCharge step charge left tail) =
      (↑p : Int) * (clockPrefixCharge step charge right (tail+(p+1)*d) -
        clockPrefixCharge step charge right tail))
    (tested : ∀ k, k < tail+(2*p)*d →
      (clockPrefixGap step charge left right k).natAbs ≤ cap) :
    ∀ k, (clockPrefixGap step charge left right k).natAbs ≤ (2*p-1)*cap := by
  let a := clockPrefixCharge step charge left (tail+p*d) -
    clockPrefixCharge step charge left tail
  let b := clockPrefixCharge step charge right (tail+(p+1)*d) -
    clockPrefixCharge step charge right tail
  let mean := b-a
  change (↑(p+1) : Int)*a = (↑p : Int)*b at equalMean
  rw [← Int.ofNat_add_one_out, Int.add_mul, Int.one_mul] at equalMean
  have leftMean : a = (↑p : Int)*mean := by
    dsimp only [mean]
    rw [Int.mul_sub]
    omega
  have rightMean : b = (↑(p+1) : Int)*mean := by
    dsimp only [mean]
    rw [← Int.ofNat_add_one_out, Int.add_mul, Int.one_mul, Int.mul_sub]
    omega
  let corrected (start : S) (k : Nat) :=
    clockPrefixCharge step charge start (tail+k) - (↑(k/d) : Int)*mean
  have correctionRepeats (start : S) (period : Nat)
      (returns : clockOrbit step start (tail+period*d) = clockOrbit step start tail)
      (cycleCost : clockPrefixCharge step charge start (tail+period*d) -
        clockPrefixCharge step charge start tail = (↑period : Int)*mean)
      (k : Nat) : corrected start (k+period*d) = corrected start k := by
    have delta := archivePrefix_period_charge step charge start tail (period*d) k returns
    rw [cycleCost] at delta
    dsimp only [corrected]
    rw [Nat.add_mul_div_right _ _ hd, ← Int.ofNat_add_ofNat, Int.add_mul]
    omega
  have compare (k : Nat) : corrected left k - corrected right k =
      clockPrefixGap step charge left right (tail+k) := by
    dsimp only [corrected, clockPrefixGap]
    omega
  have beforeReturn (k : Nat) (window : k < (2*p)*d) :
      (corrected left k - corrected right k).natAbs ≤ cap := by
    rw [compare]
    exact tested _ (by omega)
  have total := scaledAdjacentPeriod_window_controls_all_gaps p d cap hp hd
    (corrected left) (corrected right)
    (correctionRepeats left p leftReturns leftMean)
    (correctionRepeats right (p+1) rightReturns rightMean) beforeReturn
  intro k
  by_cases before : k < tail
  · have h := tested k (by omega)
    have enough := Nat.mul_le_mul_right cap (show 1 ≤ 2*p-1 by omega)
    rw [Nat.one_mul] at enough
    exact Nat.le_trans h enough
  · have h := total (k-tail)
    rw [compare, show tail+(k-tail) = k by omega] at h
    exact h

/-- Finite cycles realize the sharp factor with strictly positive equal-mean charges. -/
theorem archiveClock_scaledAdjacentPeriods_finite_sharp (p d cap : Nat)
    (hp : 1 < p) (hd : 1 < d) :
    let State := TwoCycleStates (p*d) ((p+1)*d)
    let baseline := (2*(↑p : Int)+2)*(↑cap : Int)+1
    ∃ (step : State → State) (charge : State → Int) (left right : State),
      (∀ s, 0 < charge s) ∧
      clockOrbit step left (p*d) = left ∧ clockOrbit step right ((p+1)*d) = right ∧
      clockPrefixCharge step charge left (p*d) = (↑(p*d) : Int)*baseline ∧
      clockPrefixCharge step charge right ((p+1)*d) = (↑((p+1)*d) : Int)*baseline ∧
      (∀ k, k < (2*p)*d → (clockPrefixGap step charge left right k).natAbs ≤ cap) ∧
      (clockPrefixGap step charge left right (p*(p+1)*d-1)).natAbs = (2*p-1)*cap := by
  obtain ⟨f, g, fZero, gZero, fPeriod, gPeriod, bounds, early, peak⟩ :=
    scaledAdjacentPeriod_window_factor_attained p d cap hp hd
  let l := p*d
  let r := (p+1)*d
  have hl : 1 < l := calc
    1 < d := hd
    _ ≤ l := Nat.le_mul_of_pos_left _ (by omega)
  have hr : 1 < r := calc
    1 < d := hd
    _ ≤ r := Nat.le_mul_of_pos_left _ (by omega)
  let positive := cyclePositive l r hl hr
  let step := cycleStep l r positive
  let left := cycleStart l r positive false
  let right := cycleStart l r positive true
  let potential (s : TwoCycleStates l r) :=
    if s.1 then g s.2.val else f s.2.val
  let baseline := (2*(↑p : Int)+2)*(↑cap : Int)+1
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
      0 ≤ potential s ∧ potential s ≤ (2*(↑p : Int)+2)*(↑cap : Int) := by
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
    rw [gap]
    exact early k hk
  · rw [gap]
    exact peak

end Omega.Computability.ArchiveTables
