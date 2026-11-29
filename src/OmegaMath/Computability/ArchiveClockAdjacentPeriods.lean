/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import OmegaMath.Computability.ArchiveClockOneActionPeriod
import all OmegaMath.Computability.ArchiveClockOneActionPeriod
import all OmegaMath.Computability.ArchiveClockUniformRadius
import Init.Omega
import Init.Data.Int.Order
import Init.Data.Nat.Lemmas

/-! Omega original.

For two one-action clocks on cycles of lengths p and p+1, the first
2p-1 steps control every later cost gap with a sharp factor of 2p-2.
-/

public section
namespace Omega.Computability.ArchiveTables

private def phaseChain (p : Nat) (left right : Nat → Int) (k : Nat) : Int :=
  if k = 0 then right p else if k % 2 = 0 then left (k/2) else right (k/2)

private theorem phaseChain_even (p : Nat) (left right : Nat → Int) (i : Nat) (nonzero : 0 < i) :
    phaseChain p left right (2*i) = left i := by
  have nz : 2*i ≠ 0 := by omega
  have even : (2*i)%2 = 0 := by omega
  simp only [phaseChain, nz, even, ite_false, ite_true, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

private theorem phaseChain_odd (p : Nat) (left right : Nat → Int) (i : Nat) :
    phaseChain p left right (2*i+1) = right i := by
  have nz : 2*i+1 ≠ 0 := by omega
  have odd : (2*i+1)%2 ≠ 0 := by omega
  have half : (2*i+1)/2 = i := by omega
  simp only [phaseChain, nz, odd, ite_false, half]

private theorem absolute_gap_swap (a b : Int) : (a-b).natAbs = (b-a).natAbs := by
  rw [← Int.natAbs_neg (b-a)]
  congr 1
  omega

private theorem chain_gap_le (label : Nat → Int) (extent cap : Nat)
    (adjacent : ∀ k, k+1 < extent → (label k - label (k+1)).natAbs ≤ cap)
    (i n : Nat) (within : i+n < extent) : (label i - label (i+n)).natAbs ≤ n*cap := by
  induction n with
  | zero => simp
  | succ n ih =>
    have first := ih (by omega)
    have last := adjacent (i+n) (by omega)
    have parts : label i - label (i+(n+1)) =
        (label i - label (i+n)) + (label (i+n) - label ((i+n)+1)) := by
      have assoc : i+(n+1) = (i+n)+1 := by omega
      rw [assoc]
      omega
    rw [parts, Nat.succ_mul]
    exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add first last)

private theorem adjacentPeriod_window_controls_all_gaps
    (p cap : Nat) (pLong : 1 < p) (left right : Nat → Int) (sameOrigin : left 0 = right 0)
    (tested : ∀ n, n < 2*p → (left (n%p) - right (n%(p+1))).natAbs ≤ cap) :
    ∀ n, (left (n%p) - right (n%(p+1))).natAbs ≤ (2*p-2)*cap := by
  let label := phaseChain p left right
  have diagonal (i : Nat) (small : i < p) : (left i - right i).natAbs ≤ cap := by
    have check := tested i (by omega)
    simpa only [Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt (by omega : i < p+1)] using check
  have crossing (i : Nat) (small : i+1 < p) : (left (i+1) - right i).natAbs ≤ cap := by
    have two : p+1+i < 2*p := by omega
    have lm : (p+1+i)%p = i+1 := by
      rw [show p+1+i = p+(i+1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt small]
    have rm : (p+1+i)%(p+1) = i := by
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : i < p+1)]
    simpa only [lm, rm] using tested (p+1+i) two
  have closing : (right p - right 0).natAbs ≤ cap := by
    have check := tested p (by omega)
    simpa only [Nat.mod_self, Nat.mod_eq_of_lt (Nat.lt_succ_self p), sameOrigin, absolute_gap_swap] using check
  have adjacent (k : Nat) (inside : k+1 < 2*p) : (label k - label (k+1)).natAbs ≤ cap := by
    by_cases zero : k = 0
    · subst k
      change (right p - phaseChain p left right 1).natAbs ≤ cap
      rw [show (1:Nat) = 2*0+1 by decide, phaseChain_odd]
      exact closing
    · let i := k/2
      by_cases even : k%2 = 0
      · have step : k = 2*i := by dsimp [i]; omega
        have next : k+1 = 2*i+1 := by omega
        change (phaseChain p left right k - phaseChain p left right (k+1)).natAbs ≤ cap
        rw [next, step, phaseChain_even _ _ _ _ (by omega), phaseChain_odd]
        exact diagonal i (by omega)
      · have step : k = 2*i+1 := by dsimp [i]; omega
        have next : k+1 = 2*(i+1) := by omega
        change (phaseChain p left right k - phaseChain p left right (k+1)).natAbs ≤ cap
        rw [next, step, phaseChain_even _ _ _ _ (by omega), phaseChain_odd, absolute_gap_swap]
        exact crossing i (by omega)
  intro n
  let i := n%p
  let j := n%(p+1)
  let u := if i = 0 then 1 else 2*i
  let v := if j = p then 0 else 2*j+1
  have iSmall : i < p := Nat.mod_lt _ (by omega)
  have jSmall : j < p+1 := Nat.mod_lt _ (by omega)
  have iPos : 0 < u := by dsimp only [u]; split <;> omega
  have iBound : u ≤ 2*p-2 := by dsimp only [u]; split <;> omega
  have jBound : v < 2*p := by dsimp only [v]; split <;> omega
  have atU : label u = left i := by
    dsimp only [u, label]
    split
    next zero => rw [zero, sameOrigin]; exact phaseChain_odd p left right 0
    next nonzero => exact phaseChain_even p left right i (by omega)
  have atV : label v = right j := by
    dsimp only [v, label]
    split
    next last => rw [last]; rfl
    next before => exact phaseChain_odd p left right j
  change (left i - right j).natAbs ≤ _
  rw [← atU, ← atV]
  by_cases ordered : u ≤ v
  · have within : u + (v-u) < 2*p := by omega
    have walk := chain_gap_le label (2*p) cap adjacent u (v-u) within
    rw [show u+(v-u) = v by omega] at walk
    exact Nat.le_trans walk (Nat.mul_le_mul_right cap (by omega))
  · have within : v + (u-v) < 2*p := by omega
    have walk := chain_gap_le label (2*p) cap adjacent v (u-v) within
    rw [show v+(u-v) = u by omega] at walk
    rw [absolute_gap_swap]
    exact Nat.le_trans walk (Nat.mul_le_mul_right cap (by omega))

private def adjacentPeriodSharpLeft (cap i : Nat) : Int :=
  (↑(2*i-1) : Int) * ↑cap

private def adjacentPeriodSharpRight (p cap j : Nat) : Int :=
  if j = p then 0 else (↑(2*j) : Int) * ↑cap

private theorem adjacentPeriod_window_factor_attained (p cap : Nat) (pLong : 1 < p) :
    ∃ left right : Nat → Int, left 0 = right 0 ∧
      (∀ n, n < 2*p → (left (n%p) - right (n%(p+1))).natAbs ≤ cap) ∧
      (left ((2*p)%p) - right ((2*p)%(p+1))).natAbs = (2*p-2)*cap := by
  let left := adjacentPeriodSharpLeft cap
  let right := adjacentPeriodSharpRight p cap
  have zeroLeft : left 0 = 0 := by simp [left, adjacentPeriodSharpLeft]
  have zeroRight : right 0 = 0 := by
    have notZero : 0 ≠ p := by omega
    simp [right, adjacentPeriodSharpRight, notZero]
  refine ⟨left, right, zeroLeft.trans zeroRight.symm, ?_, ?_⟩
  · intro n tested
    by_cases early : n < p
    · rw [Nat.mod_eq_of_lt early, Nat.mod_eq_of_lt (by omega : n < p+1)]
      by_cases zero : n = 0
      · subst n; simp [zeroLeft, zeroRight]
      · have notLast : n ≠ p := by omega
        have diff : (↑(2*n-1) : Int) - ↑(2*n) = -1 := by omega
        simp only [left, right, adjacentPeriodSharpLeft, adjacentPeriodSharpRight, notLast, ite_false]
        rw [← Int.sub_mul, diff, Int.neg_one_mul, Int.natAbs_neg]
        simp
    · let i := n-p
      have shift : n = p+i := by dsimp only [i]; omega
      have lm : n%p = i := by rw [shift, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      by_cases zero : i = 0
      · have nm : n = p := by omega
        rw [lm, zero, zeroLeft, nm, Nat.mod_eq_of_lt (by omega : p < p+1)]
        simp [right, adjacentPeriodSharpRight]
      · have rightShift : n = p+1+(i-1) := by omega
        have rm : n%(p+1) = i-1 := by
          rw [rightShift, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have notLast : i-1 ≠ p := by omega
        have diff : (↑(2*i-1) : Int) - ↑(2*(i-1)) = 1 := by omega
        rw [lm, rm]
        simp only [left, right, adjacentPeriodSharpLeft, adjacentPeriodSharpRight, notLast, ite_false]
        rw [← Int.sub_mul, diff, Int.one_mul]
        simp
  · have lm : (2*p)%p = 0 := Nat.mul_mod_left _ _
    have rm : (2*p)%(p+1) = p-1 := by
      rw [show 2*p = p+1+(p-1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have below : p-1 ≠ p := by omega
    rw [lm, rm, zeroLeft]
    simp only [right, adjacentPeriodSharpRight, below, ite_false, Int.zero_sub, Int.natAbs_neg,
      Int.natAbs_mul, Int.natAbs_natCast]
    rw [show 2*(p-1) = 2*p-2 by omega]

universe u
variable {S : Type u}

private theorem orbit_add (step : S → S) (start : S) (m n : Nat) :
    clockOrbit step start (m+n) = clockOrbit step (clockOrbit step start m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change step (clockOrbit step start (m+n)) = step (clockOrbit step (clockOrbit step start m) n)
    rw [ih]

private theorem prefixCharge_add (step : S → S) (charge : S → Int) (start : S) (m n : Nat) :
    clockPrefixCharge step charge start (m+n) =
      clockPrefixCharge step charge start m + clockPrefixCharge step charge (clockOrbit step start m) n := by
  induction n with
  | zero => simp [clockPrefixCharge]
  | succ n ih =>
    change clockPrefixCharge step charge start (m+n) + charge (clockOrbit step start (m+n)) =
      clockPrefixCharge step charge start m +
        (clockPrefixCharge step charge (clockOrbit step start m) n +
          charge (clockOrbit step (clockOrbit step start m) n))
    rw [ih, orbit_add, Int.add_assoc]

private theorem prefixCharge_sub_mean (step : S → S) (charge : S → Int) (mean : Int)
    (start : S) (n : Nat) :
    clockPrefixCharge step (fun state => charge state - mean) start n =
      clockPrefixCharge step charge start n - (↑n : Int)*mean := by
  induction n with
  | zero => simp [clockPrefixCharge]
  | succ n ih =>
    change clockPrefixCharge step (fun state => charge state - mean) start n +
        (charge (clockOrbit step start n) - mean) =
      (clockPrefixCharge step charge start n + charge (clockOrbit step start n)) -
        (↑(n+1) : Int)*mean
    rw [ih, ← Int.ofNat_add_one_out, Int.add_mul, Int.one_mul]
    omega

private theorem prefixCharge_eq_mod (step : S → S) (charge : S → Int) (start : S)
    (period : Nat) (returns : clockOrbit step start period = start)
    (zeroCharge : clockPrefixCharge step charge start period = 0) (n : Nat) :
    clockPrefixCharge step charge start n = clockPrefixCharge step charge start (n%period) := by
  have repeats (k : Nat) : clockPrefixCharge step charge start (period+k) =
      clockPrefixCharge step charge start k := by
    rw [prefixCharge_add, returns, zeroCharge, Int.zero_add]
  have multiple (r q : Nat) :
      clockPrefixCharge step charge start (r+period*q) = clockPrefixCharge step charge start r := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, Nat.add_comm (r+period*q) period, repeats, ih]
  exact (congrArg (clockPrefixCharge step charge start) (Nat.mod_add_div n period).symm).trans
    (multiple (n%period) (n/period))

private theorem archiveClockAdjacentPeriods_window_controls_all_gaps (p cap : Nat) (pLong : 1 < p)
    (step : S → S) (charge : S → Int) (left right : S)
    (leftReturns : clockOrbit step left p = left)
    (rightReturns : clockOrbit step right (p+1) = right)
    (equalMean : (↑(p+1) : Int) * clockPrefixCharge step charge left p =
      (↑p : Int) * clockPrefixCharge step charge right (p+1))
    (tested : ∀ n, n < 2*p → (clockPrefixGap step charge left right n).natAbs ≤ cap) :
    ∀ n, (clockPrefixGap step charge left right n).natAbs ≤ (2*p-2)*cap := by
  let a := clockPrefixCharge step charge left p
  let b := clockPrefixCharge step charge right (p+1)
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
  let shifted := fun state => charge state - mean
  let l := clockPrefixCharge step shifted left
  let r := clockPrefixCharge step shifted right
  have lZero : l p = 0 := by
    dsimp only [l, shifted]
    rw [prefixCharge_sub_mean]
    exact Int.sub_eq_zero_of_eq leftMean
  have rZero : r (p+1) = 0 := by
    dsimp only [r, shifted]
    rw [prefixCharge_sub_mean]
    exact Int.sub_eq_zero_of_eq rightMean
  have phase (n : Nat) : clockPrefixGap step charge left right n = l (n%p) - r (n%(p+1)) := by
    have nl := prefixCharge_eq_mod step shifted left p leftReturns lZero n
    have nr := prefixCharge_eq_mod step shifted right (p+1) rightReturns rZero n
    change l n = l (n%p) at nl
    change r n = r (n%(p+1)) at nr
    rw [← nl, ← nr]
    simp only [l, r, shifted, prefixCharge_sub_mean, clockPrefixGap]
    omega
  intro n
  rw [phase]
  apply adjacentPeriod_window_controls_all_gaps p cap pLong l r rfl
  intro k hk
  rw [← phase]
  exact tested k hk

private theorem archiveClockAdjacentPeriods_window_factor_attained (p cap : Nat) (pLong : 1 < p) :
    ∃ (step : TwoCycleStates p (p+1) → TwoCycleStates p (p+1))
      (charge : TwoCycleStates p (p+1) → Int) (left right : TwoCycleStates p (p+1)),
      clockOrbit step left p = left ∧ clockOrbit step right (p+1) = right ∧
      clockPrefixCharge step charge left p = 0 ∧ clockPrefixCharge step charge right (p+1) = 0 ∧
      (∀ n, n < 2*p → (clockPrefixGap step charge left right n).natAbs ≤ cap) ∧
      (clockPrefixGap step charge left right (2*p)).natAbs = (2*p-2)*cap := by
  obtain ⟨leftLabel, rightLabel, sameOrigin, short, large⟩ :=
    adjacentPeriod_window_factor_attained p cap pLong
  let positive := cyclePositive p (p+1) pLong (by omega)
  let step := cycleStep p (p+1) positive
  let left := cycleStart p (p+1) positive false
  let right := cycleStart p (p+1) positive true
  let potential (x : TwoCycleStates p (p+1)) := if x.1 then rightLabel x.2.val else leftLabel x.2.val
  let charge (x : TwoCycleStates p (p+1)) := potential (step x) - potential x
  have lReturn : clockOrbit step left p = left := by
    dsimp only [step, left]
    rw [clockOrbit_two_cycles p (p+1) positive false p]
    simp only [cyclePeriod, Bool.false_eq_true, ite_false, Nat.mod_self, cycleStart]
  have rReturn : clockOrbit step right (p+1) = right := by
    dsimp only [step, right]
    rw [clockOrbit_two_cycles p (p+1) positive true (p+1)]
    simp only [cyclePeriod, ite_true, Nat.mod_self, cycleStart]
  have equivalent (n : Nat) :
      clockPrefixGap step charge left right n = leftLabel (n%p) - rightLabel (n%(p+1)) := by
    rw [clockPrefixGap, clockPrefixCharge_potential step potential left n,
      clockPrefixCharge_potential step potential right n]
    dsimp only [step, left, right]
    rw [clockOrbit_two_cycles p (p+1) positive false n,
      clockOrbit_two_cycles p (p+1) positive true n]
    simp only [potential, cycleStart, cyclePeriod, Bool.false_eq_true, ite_false, ite_true]
    omega
  refine ⟨step, charge, left, right, lReturn, rReturn, ?_, ?_, ?_, ?_⟩
  · rw [clockPrefixCharge_potential step potential left p, lReturn, Int.sub_self]
  · rw [clockPrefixCharge_potential step potential right (p+1), rReturn, Int.sub_self]
  · intro n before
    rw [equivalent]
    exact short n before
  · rw [equivalent]
    exact large

private theorem twoStarts_allowed (left right : S) (i : Nat) (state : S)
    (present : archiveStartAt [left,right] i = some state) : state = left ∨ state = right := by
  cases i with
  | zero => exact Or.inl (Option.some.inj present).symm
  | succ i =>
    cases i with
    | zero => exact Or.inr (Option.some.inj present).symm
    | succ i => cases present

private theorem oneActionTwoStarts_iff_absGap (step : S → S) (charge : S → Int)
    (left right : S) (radius : Nat) :
    HasUniformArchiveDecoder (oneActionStep step) (oneActionCost charge) matchesUnit
      [left,right] radius ↔
    ∀ n, (clockPrefixGap step charge left right n).natAbs ≤ radius+radius := by
  rw [decoder_iff_all_pair_gaps]
  constructor
  · intro valid n
    let archive : List (PProd Unit Unit) := List.replicate n ⟨(), ()⟩
    let a := clockPrefixCharge step charge left n
    let b := clockPrefixCharge step charge right n
    have xa : replayArchiveClock (oneActionStep step) (oneActionCost charge) matchesUnit archive left =
        some a := by rw [replayArchiveClock_oneAction, List.length_replicate]
    have xb : replayArchiveClock (oneActionStep step) (oneActionCost charge) matchesUnit archive right =
        some b := by rw [replayArchiveClock_oneAction, List.length_replicate]
    have bound := valid 0 1 left right rfl rfl archive a b xa xb
    change a-b ≤ (↑(radius+radius) : Int) ∧ b-a ≤ (↑(radius+radius) : Int) at bound
    change (a-b).natAbs ≤ radius+radius
    apply Int.ofNat_le.mp
    by_cases nonneg : 0 ≤ a-b
    · change (↑(a-b).natAbs : Int) ≤ _
      rw [Int.natAbs_of_nonneg nonneg]
      exact bound.1
    · change (↑(a-b).natAbs : Int) ≤ _
      rw [absolute_gap_swap, Int.natAbs_of_nonneg (by omega : 0 ≤ b-a)]
      exact bound.2
  · intro valid i j x y hx hy archive a b xa xb
    have small (n : Nat) : (clockPrefixCharge step charge x n - clockPrefixCharge step charge y n).natAbs ≤
        radius+radius := by
      rcases twoStarts_allowed left right i x hx with isLeft | isRight <;>
        rcases twoStarts_allowed left right j y hy with alsoLeft | alsoRight
      · simp [isLeft, alsoLeft]
      · rw [isLeft, alsoRight]; exact valid n
      · rw [isRight, alsoLeft, absolute_gap_swap]; exact valid n
      · simp [isRight, alsoRight]
    rw [replayArchiveClock_oneAction] at xa xb
    have cost := small archive.length
    rw [Option.some.inj xa, Option.some.inj xb] at cost
    change a-b ≤ Int.ofNat (radius+radius) ∧ b-a ≤ Int.ofNat (radius+radius)
    have upper : a-b ≤ Int.ofNat (radius+radius) :=
      Int.le_trans Int.le_natAbs (Int.ofNat_le.mpr cost)
    have lower : b-a ≤ Int.ofNat (radius+radius) := by
      rw [absolute_gap_swap] at cost
      exact Int.le_trans Int.le_natAbs (Int.ofNat_le.mpr cost)
    exact ⟨upper, lower⟩

/-- With equal mean charges on the two cycles, a radius valid through step
`2*p-1` gives a uniform decoder at radius `(2*p-2)*radius`. -/
theorem archiveClockAdjacentPeriods_radius_of_window (p radius : Nat) (pLong : 1 < p)
    (step : S → S) (charge : S → Int) (left right : S)
    (leftReturns : clockOrbit step left p = left)
    (rightReturns : clockOrbit step right (p+1) = right)
    (equalMean : (↑(p+1) : Int) * clockPrefixCharge step charge left p =
      (↑p : Int) * clockPrefixCharge step charge right (p+1))
    (tested : ∀ n, n < 2*p → (clockPrefixGap step charge left right n).natAbs ≤ radius+radius) :
    HasUniformArchiveDecoder (oneActionStep step) (oneActionCost charge) matchesUnit
      [left,right] ((2*p-2)*radius) := by
  apply (oneActionTwoStarts_iff_absGap step charge left right _).mpr
  intro n
  rw [← Nat.mul_add]
  exact archiveClockAdjacentPeriods_window_controls_all_gaps p (radius+radius) pLong
    step charge left right leftReturns rightReturns equalMean tested n

/-- Finite disjoint cycles attaining the factor, with a zero charge on each
full cycle and the stated least uniform radius. -/
theorem archiveClockAdjacentPeriods_radius_factor_sharp (p radius : Nat) (pLong : 1 < p) :
    ∃ (step : TwoCycleStates p (p+1) → TwoCycleStates p (p+1))
      (charge : TwoCycleStates p (p+1) → Int) (left right : TwoCycleStates p (p+1)),
      clockOrbit step left p = left ∧ clockOrbit step right (p+1) = right ∧
      clockPrefixCharge step charge left p = 0 ∧ clockPrefixCharge step charge right (p+1) = 0 ∧
      (∀ n, n < 2*p → (clockPrefixGap step charge left right n).natAbs ≤ radius+radius) ∧
      ∀ r, HasUniformArchiveDecoder (oneActionStep step) (oneActionCost charge) matchesUnit [left,right] r ↔
        (2*p-2)*radius ≤ r := by
  obtain ⟨step, charge, left, right, lReturn, rReturn, lZero, rZero, shortWindow, sharp⟩ :=
    archiveClockAdjacentPeriods_window_factor_attained p (radius+radius) pLong
  refine ⟨step, charge, left, right, lReturn, rReturn, lZero, rZero, shortWindow, ?_⟩
  have mean : (↑(p+1) : Int) * clockPrefixCharge step charge left p =
      (↑p : Int) * clockPrefixCharge step charge right (p+1) := by
    rw [lZero, rZero, Int.mul_zero, Int.mul_zero]
  intro r
  rw [oneActionTwoStarts_iff_absGap]
  constructor
  · intro valid
    have hit := valid (2*p)
    rw [sharp, Nat.mul_add] at hit
    omega
  · intro enough n
    have valid := archiveClockAdjacentPeriods_window_controls_all_gaps p (radius+radius)
      pLong step charge left right lReturn rReturn mean shortWindow n
    rw [Nat.mul_add] at valid
    omega

end Omega.Computability.ArchiveTables
