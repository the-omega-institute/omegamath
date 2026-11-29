/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
import all OmegaMath.Computability.ArchiveClockOneActionPeriod
public import OmegaMath.Computability.ArchiveClockExactCycleCutoff
import Init.Omega

/-! Omega original.

Matching initial delays shift the first distinguishing replay by the delay
length. The delayed examples attain the exact and positive-radius bounds.
-/

public section
namespace Omega.Computability.ArchiveTables

universe u
variable {S : Type u}

/-- The finite countdown states for two starts, followed by the original states. -/
abbrev DelayedState (steps : Nat) (S : Type u) := Sum (Bool × Fin steps) S

private def delayStep (steps : Nat) (initial : Bool → S) (step : S → S) :
    DelayedState steps S → DelayedState steps S
  | .inr state => .inr (step state)
  | .inl (side, remaining) =>
    if remaining.val = 0 then .inr (initial side)
    else .inl (side, ⟨remaining.val-1, by omega⟩)

private def delayCharge (steps : Nat) (charge : S → Int) : DelayedState steps S → Int
  | .inl _ => 0
  | .inr state => charge state

private def delayStart (steps : Nat) (initial : Bool → S) (side : Bool) : DelayedState steps S :=
  if positive : 0 < steps then .inl (side, ⟨steps-1, by omega⟩) else .inr (initial side)

private theorem delayOrbit_inr (steps : Nat) (initial : Bool → S) (step : S → S) (state : S)
    (n : Nat) :
    clockOrbit (delayStep steps initial step) (.inr state) n = .inr (clockOrbit step state n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [clockOrbit, ih, delayStep]

private theorem delayPrefix_inr (steps : Nat) (initial : Bool → S) (step : S → S)
    (charge : S → Int) (state : S) (n : Nat) :
    clockPrefixCharge (delayStep steps initial step) (delayCharge steps charge) (.inr state) n =
      clockPrefixCharge step charge state n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [clockPrefixCharge, ih, delayOrbit_inr, delayCharge]

private theorem delayPrefix_inl (steps : Nat) (initial : Bool → S) (step : S → S)
    (charge : S → Int) (side : Bool) (remaining n : Nat) (within : remaining < steps) :
    clockPrefixCharge (delayStep steps initial step) (delayCharge steps charge)
      (.inl (side, ⟨remaining,within⟩)) n =
      clockPrefixCharge step charge (initial side) (n-(remaining+1)) := by
  induction remaining generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [clockPrefixCharge_shift]
      simp only [delayCharge, delayStep, ite_true, Int.zero_add, delayPrefix_inr,
        Nat.add_sub_cancel]
  | succ remaining ih =>
    cases n with
    | zero => simp only [Nat.zero_sub, clockPrefixCharge]
    | succ n =>
      rw [clockPrefixCharge_shift]
      simp only [delayCharge, delayStep, Nat.succ_ne_zero, ite_false, Int.zero_add,
        Nat.succ_sub_succ_eq_sub]
      exact ih n (by omega)

private theorem delayPrefix_start (steps : Nat) (initial : Bool → S) (step : S → S)
    (charge : S → Int) (side : Bool) (n : Nat) :
    clockPrefixCharge (delayStep steps initial step) (delayCharge steps charge)
        (delayStart steps initial side) n =
      clockPrefixCharge step charge (initial side) (n-steps) := by
  by_cases positive : 0 < steps
  · unfold delayStart
    rw [dite_eq_left positive, delayPrefix_inl, show steps-1+1 = steps by omega]
  · have empty : steps = 0 := by omega
    subst steps
    simp only [delayStart, Nat.lt_irrefl, dite_false, Nat.sub_zero, delayPrefix_inr]

private theorem delayOrbit_inl (steps : Nat) (initial : Bool → S) (step : S → S)
    (side : Bool) (remaining : Nat) (within : remaining < steps) :
    clockOrbit (delayStep steps initial step)
      (.inl (side, ⟨remaining,within⟩)) (remaining+1) = .inr (initial side) := by
  induction remaining with
  | zero => rfl
  | succ remaining ih =>
    rw [← clockOrbit_shift]
    simp only [delayStep, Nat.succ_ne_zero, ite_false, Nat.succ_sub_one]
    exact ih (by omega)

private theorem clockOrbit_add_delay (step : S → S) (start : S) (a b : Nat) :
    clockOrbit step start (a+b) = clockOrbit step (clockOrbit step start a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change step (clockOrbit step start (a+b)) = step (clockOrbit step (clockOrbit step start a) b)
    rw [ih]

private theorem delayOrbit_start (steps : Nat) (initial : Bool → S) (step : S → S)
    (side : Bool) (n : Nat) :
    clockOrbit (delayStep steps initial step) (delayStart steps initial side) (steps+n) =
      .inr (clockOrbit step (initial side) n) := by
  rw [clockOrbit_add_delay]
  have joins : clockOrbit (delayStep steps initial step) (delayStart steps initial side) steps =
      .inr (initial side) := by
    by_cases positive : 0 < steps
    · unfold delayStart
      rw [dite_eq_left positive]
      simpa only [show steps-1+1 = steps by omega] using
        delayOrbit_inl steps initial step side (steps-1) (by omega)
    · have empty : steps = 0 := by omega
      subst steps
      rfl
  rw [joins, delayOrbit_inr]

/-- The first unequal charges on two finite cycles can be shifted by any
common tail length while retaining nonnegative charges and equal cycle means. -/
theorem archiveClock_exactCycleCutoff_afterDelay_attained (tail p q : Nat)
    (pPos : 0 < p) (qPos : 0 < q) (separates : 1 < max p q) :
    let cut := p+q-Nat.gcd p q-1
    let State := DelayedState tail (TwoCycleStates p q)
    ∃ (step : State → State) (charge : State → Int) (left right : State),
      (∀ s, 0 ≤ charge s) ∧
      clockOrbit step left (tail+p) = clockOrbit step left tail ∧
      clockOrbit step right (tail+q) = clockOrbit step right tail ∧
      clockPrefixCharge step charge left tail = 0 ∧
      clockPrefixCharge step charge right tail = 0 ∧
      clockPrefixCharge step charge left (tail+p) = Int.ofNat p ∧
      clockPrefixCharge step charge right (tail+q) = Int.ofNat q ∧
      (∀ n, n < tail+cut → clockPrefixCharge step charge left n = clockPrefixCharge step charge right n) ∧
      clockPrefixCharge step charge left (tail+cut) ≠ clockPrefixCharge step charge right (tail+cut) := by
  obtain ⟨advance, cost, l, r, nonnegative, lReturn, rReturn, lCycle, rCycle, early, mismatch⟩ :=
    archiveClock_exactCycleCutoff_attained p q pPos qPos separates
  let cut := p+q-Nat.gcd p q-1
  let seed (side : Bool) := if side then r else l
  let step := delayStep tail seed advance
  let charge := delayCharge tail cost
  let left := delayStart tail seed false
  let right := delayStart tail seed true
  have readL (n : Nat) : clockPrefixCharge step charge left n =
      clockPrefixCharge advance cost l (n-tail) :=
    delayPrefix_start tail seed advance cost false n
  have readR (n : Nat) : clockPrefixCharge step charge right n =
      clockPrefixCharge advance cost r (n-tail) :=
    delayPrefix_start tail seed advance cost true n
  refine ⟨step, charge, left, right, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro state
    cases state with
    | inl => exact Int.le_refl 0
    | inr state => exact nonnegative state
  · have start := delayOrbit_start tail seed advance false 0
    simp only [Nat.add_zero] at start
    rw [start, delayOrbit_start, show seed false = l by rfl, lReturn]
    rfl
  · have start := delayOrbit_start tail seed advance true 0
    simp only [Nat.add_zero] at start
    rw [start, delayOrbit_start, show seed true = r by rfl, rReturn]
    rfl
  · rw [readL, Nat.sub_self]
    rfl
  · rw [readR, Nat.sub_self]
    rfl
  · rw [readL, Nat.add_sub_cancel_left]
    exact lCycle
  · rw [readR, Nat.add_sub_cancel_left]
    exact rCycle
  · intro n before
    rw [readL, readR]
    by_cases zero : n ≤ tail
    · rw [Nat.sub_eq_zero_of_le zero]
      rfl
    · exact early _ (by omega)
  · rw [readL, readR, Nat.add_sub_cancel_left]
    exact mismatch

private theorem prefixCharge_scale (step : S → S) (charge : S → Int) (scale : Int)
    (state : S) (n : Nat) :
    clockPrefixCharge step (fun x => scale * charge x) state n =
      scale * clockPrefixCharge step charge state n := by
  induction n with
  | zero => simp [clockPrefixCharge]
  | succ n ih => simp only [clockPrefixCharge, ih, Int.mul_add]

/-- For positive radius and periods above one, the first gap that exceeds
twice the radius can occur one step before the first joint return. -/
theorem archiveClock_positiveRadiusAfterDelay_cutoff_attained (tail p q radius : Nat)
    (pLong : 1 < p) (qLong : 1 < q) (positive : 0 < radius) :
    let period := Nat.lcm p q
    let cut := tail+period-1
    let State := DelayedState tail (TwoCycleStates p q)
    ∃ (step : State → State) (charge : State → Int) (left right : State),
      clockOrbit step left (tail+p) = clockOrbit step left tail ∧
      clockOrbit step right (tail+q) = clockOrbit step right tail ∧
      clockPrefixGap step charge left right tail = 0 ∧
      clockPrefixGap step charge left right (tail+period) = 0 ∧
      (∀ n, n < cut → (clockPrefixGap step charge left right n).natAbs ≤ radius+radius) ∧
      (clockPrefixGap step charge left right cut).natAbs = 4*radius ∧
      radius+radius < (clockPrefixGap step charge left right cut).natAbs := by
  obtain ⟨advance, cost, l, r, lReturn, rReturn, returnsZero, peak, early⟩ :=
    archiveClockTwoCycles_cutoff_sharp p q pLong qLong
  let period := Nat.lcm p q
  let cut := tail+period-1
  have pPos : 0 < period := Nat.lcm_pos (by omega) (by omega)
  let starts (side : Bool) := if side then r else l
  let scaled (s : TwoCycleStates p q) := (↑radius : Int)*cost s
  let step := delayStep tail starts advance
  let charge := delayCharge tail scaled
  let left := delayStart tail starts false
  let right := delayStart tail starts true
  have gap (n : Nat) : clockPrefixGap step charge left right n =
      (↑radius : Int)*clockPrefixGap advance cost l r (n-tail) := by
    unfold clockPrefixGap
    rw [show clockPrefixCharge step charge left n =
        clockPrefixCharge advance scaled l (n-tail) from delayPrefix_start _ _ _ _ false n,
      show clockPrefixCharge step charge right n =
        clockPrefixCharge advance scaled r (n-tail) from delayPrefix_start _ _ _ _ true n]
    unfold scaled
    rw [prefixCharge_scale, prefixCharge_scale, Int.mul_sub]
  change ∃ (step : DelayedState tail (TwoCycleStates p q) → DelayedState tail (TwoCycleStates p q))
      (charge : DelayedState tail (TwoCycleStates p q) → Int)
      (left right : DelayedState tail (TwoCycleStates p q)), _ ∧ _ ∧ _ ∧ _ ∧
      (∀ n, n < cut → _) ∧ _ ∧ _
  have peakAbs : (clockPrefixGap step charge left right cut).natAbs = 4*radius := by
    have atPeak : cut-tail = period-1 := by dsimp only [cut]; omega
    rw [gap, atPeak, peak, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_comm radius 4
  refine ⟨step, charge, left, right, ?_, ?_, ?_, ?_, ?_, peakAbs, ?_⟩
  · have start := delayOrbit_start tail starts advance false 0
    simp only [Nat.add_zero] at start
    rw [start, delayOrbit_start, show starts false = l by rfl, lReturn]
    rfl
  · have start := delayOrbit_start tail starts advance true 0
    simp only [Nat.add_zero] at start
    rw [start, delayOrbit_start, show starts true = r by rfl, rReturn]
    rfl
  · rw [gap, Nat.sub_self]
    simp [clockPrefixGap, clockPrefixCharge]
  · rw [gap, Nat.add_sub_cancel_left, returnsZero, Int.mul_zero]
  · intro n before
    rw [gap]
    by_cases initial : n ≤ tail
    · rw [Nat.sub_eq_zero_of_le initial]
      simp [clockPrefixGap, clockPrefixCharge]
    · obtain ⟨nonnegative, atMost⟩ := early (n-tail) (by omega)
      have absolute : (clockPrefixGap advance cost l r (n-tail)).natAbs ≤ 2 := by
        apply Int.ofNat_le.mp
        change (↑(clockPrefixGap advance cost l r (n-tail)).natAbs : Int) ≤ 2
        rw [Int.natAbs_of_nonneg nonnegative]
        exact atMost
      rw [Int.natAbs_mul, Int.natAbs_natCast, show radius+radius = radius*2 by omega]
      exact Nat.mul_le_mul_left _ absolute
  · rw [peakAbs]
    omega

end Omega.Computability.ArchiveTables
