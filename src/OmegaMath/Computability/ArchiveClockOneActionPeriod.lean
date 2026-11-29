/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import OmegaMath.Computability.ArchiveClockUniformRadius
import all OmegaMath.Computability.ArchiveClockUniformRadius
import Init.Data.Nat.Lcm
import Init.Omega
import OmegaBuild.Commands

compile_only_with_mathlib

/-! Omega original.

For an everywhere-legal action with a constant reading, an archive is determined
by its length. Check one joint period after both starts enter their cycles.
-/

public section
namespace Omega.Computability.ArchiveTables

universe u
variable {S : Type u}

/-- State after a given number of applications of the action. -/
@[expose] def clockOrbit (step : S → S) (start : S) : Nat → S
  | 0 => start
  | n+1 => step (clockOrbit step start n)

/-- Accumulated charge of the given number of actions. -/
@[expose] def clockPrefixCharge (step : S → S) (charge : S → Int) (start : S) : Nat → Int
  | 0 => 0
  | n+1 => clockPrefixCharge step charge start n + charge (clockOrbit step start n)

private theorem clockOrbit_period_at (step : S → S) (start : S)
    (tail period : Nat)
    (returns : clockOrbit step start (tail+period) = clockOrbit step start tail)
    (offset : Nat) :
    clockOrbit step start (tail + offset + period) = clockOrbit step start (tail + offset) := by
  induction offset with
  | zero => exact returns
  | succ offset ih =>
    rw [show tail + (offset+1) + period = (tail + offset + period)+1 by omega,
      show tail + (offset+1) = (tail + offset)+1 by omega]
    simp only [clockOrbit, ih]

private theorem clockOrbit_period_at_multiple (step : S → S) (start : S)
    (tail period : Nat)
    (returns : clockOrbit step start (tail+period) = clockOrbit step start tail)
    (offset multiple : Nat) :
    clockOrbit step start (tail + offset + period*multiple) = clockOrbit step start (tail + offset) := by
  induction multiple with
  | zero => simp only [Nat.mul_zero, Nat.add_zero]
  | succ multiple ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, Nat.add_assoc tail offset]
    rw [clockOrbit_period_at step start tail period returns]
    simpa only [← Nat.add_assoc] using ih

private theorem clockOrbit_period_at_dvd (step : S → S) (start : S)
    (tail period boundary joint : Nat)
    (returns : clockOrbit step start (tail+period) = clockOrbit step start tail)
    (late : tail ≤ boundary) (multiple : period ∣ joint) :
    clockOrbit step start (boundary + joint) = clockOrbit step start boundary := by
  obtain ⟨q, rfl⟩ := multiple
  have boundaryEq : tail + (boundary-tail) = boundary := by omega
  simpa only [boundaryEq] using
    clockOrbit_period_at_multiple step start tail period returns (boundary-tail) q

/-- Signed difference of the two accumulated charges at the same length. -/
@[expose] def clockPrefixGap (step : S → S) (charge : S → Int) (left right : S) (n : Nat) : Int :=
  clockPrefixCharge step charge left n - clockPrefixCharge step charge right n

private theorem clockPrefixGap_period_delta (step : S → S) (charge : S → Int) (left right : S)
    (tail period : Nat)
    (leftReturns : clockOrbit step left (tail+period) = clockOrbit step left tail)
    (rightReturns : clockOrbit step right (tail+period) = clockOrbit step right tail)
    (offset : Nat) :
    clockPrefixGap step charge left right (tail + offset + period) -
        clockPrefixGap step charge left right (tail + offset) =
      clockPrefixGap step charge left right (tail + period) -
        clockPrefixGap step charge left right tail := by
  induction offset with
  | zero => rfl
  | succ offset ih =>
    rw [show tail + (offset+1) + period = (tail+offset+period)+1 by omega,
      show tail + (offset+1) = (tail+offset)+1 by omega]
    have l := clockOrbit_period_at step left tail period leftReturns offset
    have r := clockOrbit_period_at step right tail period rightReturns offset
    simp only [clockPrefixGap, clockPrefixCharge, l, r] at ih ⊢
    omega

private theorem clockPrefixGap_period_at (step : S → S) (charge : S → Int) (left right : S)
    (tail period : Nat)
    (leftReturns : clockOrbit step left (tail+period) = clockOrbit step left tail)
    (rightReturns : clockOrbit step right (tail+period) = clockOrbit step right tail)
    (zeroReturn : clockPrefixGap step charge left right (tail+period) =
      clockPrefixGap step charge left right tail) (offset : Nat) :
    clockPrefixGap step charge left right (tail + offset + period) =
      clockPrefixGap step charge left right (tail + offset) := by
  have delta := clockPrefixGap_period_delta step charge left right tail period
    leftReturns rightReturns offset
  omega

private theorem clockPrefixGap_period_at_multiple (step : S → S) (charge : S → Int) (left right : S)
    (tail period : Nat)
    (leftReturns : clockOrbit step left (tail+period) = clockOrbit step left tail)
    (rightReturns : clockOrbit step right (tail+period) = clockOrbit step right tail)
    (zeroReturn : clockPrefixGap step charge left right (tail+period) =
      clockPrefixGap step charge left right tail) (offset multiple : Nat) :
    clockPrefixGap step charge left right (tail + offset + period*multiple) =
      clockPrefixGap step charge left right (tail + offset) := by
  induction multiple with
  | zero => simp only [Nat.mul_zero, Nat.add_zero]
  | succ multiple ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, Nat.add_assoc tail offset]
    rw [clockPrefixGap_period_at step charge left right tail period leftReturns rightReturns zeroReturn]
    simpa only [← Nat.add_assoc] using ih

private theorem oneAction_gap_attained_before_joint_return
    (step : S → S) (charge : S → Int) (left right : S) (leftTail rightTail leftPeriod rightPeriod : Nat)
    (leftPositive : 0 < leftPeriod) (rightPositive : 0 < rightPeriod)
    (leftReturns : clockOrbit step left (leftTail + leftPeriod) = clockOrbit step left leftTail)
    (rightReturns : clockOrbit step right (rightTail + rightPeriod) = clockOrbit step right rightTail)
    (zeroReturn : let tail := max leftTail rightTail
      let period := Nat.lcm leftPeriod rightPeriod
      clockPrefixGap step charge left right (tail + period) = clockPrefixGap step charge left right tail)
    (n : Nat) :
    ∃ k, k ≤ n ∧ k < max leftTail rightTail + Nat.lcm leftPeriod rightPeriod ∧
      clockPrefixGap step charge left right n = clockPrefixGap step charge left right k := by
  let tail := max leftTail rightTail
  let period := Nat.lcm leftPeriod rightPeriod
  change ∃ k, k ≤ n ∧ k < tail+period ∧ _ = _
  have positive : 0 < period := Nat.lcm_pos leftPositive rightPositive
  by_cases early : n < tail
  · exact ⟨n, Nat.le_refl _, by omega, rfl⟩
  have leftJoint := clockOrbit_period_at_dvd step left leftTail leftPeriod tail period
    leftReturns (Nat.le_max_left _ _) (Nat.dvd_lcm_left _ _)
  have rightJoint := clockOrbit_period_at_dvd step right rightTail rightPeriod tail period
    rightReturns (Nat.le_max_right _ _) (Nat.dvd_lcm_right _ _)
  let offset := (n-tail) % period
  let cycles := (n-tail) / period
  have shorter : offset < period := Nat.mod_lt _ positive
  have modDiv : offset + period * cycles = n-tail := Nat.mod_add_div _ _
  have exactly : n = tail + offset + period*cycles := by omega
  refine ⟨tail+offset, by omega, by omega, ?_⟩
  exact (congrArg (clockPrefixGap step charge left right) exactly).trans
    (clockPrefixGap_period_at_multiple step charge left right tail period
      leftJoint rightJoint zeroReturn offset cycles)

private theorem clockPrefixCharge_potential (step : S → S) (potential : S → Int) (start : S)
    (n : Nat) :
    clockPrefixCharge step (fun state => potential (step state) - potential state) start n =
      potential (clockOrbit step start n) - potential start := by
  induction n with
  | zero => simp [clockPrefixCharge, clockOrbit]
  | succ n ih =>
    simp only [clockPrefixCharge, clockOrbit, ih]
    omega

/-- A finite disjoint union of cycles, with the side identifying the period. -/
abbrev TwoCycleStates (p q : Nat) := Σ side : Bool, Fin (if side then q else p)

private def cyclePeriod (p q : Nat) (side : Bool) : Nat := if side then q else p

private theorem cyclePositive (p q : Nat) (pLong : 1 < p) (qLong : 1 < q) (side : Bool) :
    0 < cyclePeriod p q side := by
  cases side <;> simp only [cyclePeriod, Bool.false_eq_true, ite_false, ite_true] <;> omega

private def cycleStart (p q : Nat) (positive : ∀ side, 0 < cyclePeriod p q side)
    (side : Bool) : TwoCycleStates p q :=
  ⟨side, ⟨0, positive side⟩⟩

private def cycleStep (p q : Nat) (positive : ∀ side, 0 < cyclePeriod p q side)
    (x : TwoCycleStates p q) : TwoCycleStates p q :=
  ⟨x.1, ⟨(x.2.val+1) % cyclePeriod p q x.1, Nat.mod_lt _ (positive x.1)⟩⟩

private def cyclePotential (p q : Nat) (x : TwoCycleStates p q) : Int :=
  if (x.2.val+1) % cyclePeriod p q x.1 = 0 then (if x.1 then -2 else 2) else 0

private def cycleCharge (p q : Nat) (positive : ∀ side, 0 < cyclePeriod p q side)
    (x : TwoCycleStates p q) : Int :=
  cyclePotential p q (cycleStep p q positive x) - cyclePotential p q x

private def cycleGap (p q : Nat) (pLong : 1 < p) (qLong : 1 < q) :=
  let positive := cyclePositive p q pLong qLong
  clockPrefixGap (cycleStep p q positive) (cycleCharge p q positive)
    (cycleStart p q positive false) (cycleStart p q positive true)

private theorem clockOrbit_two_cycles (p q : Nat) (positive : ∀ side, 0 < cyclePeriod p q side)
    (side : Bool) (n : Nat) :
    clockOrbit (cycleStep p q positive) (cycleStart p q positive side) n =
      (⟨side, ⟨n % cyclePeriod p q side, Nat.mod_lt _ (positive side)⟩⟩ : TwoCycleStates p q) := by
  induction n with
  | zero => simp [clockOrbit, cycleStart]
  | succ n ih =>
    change cycleStep p q positive (clockOrbit (cycleStep p q positive)
      (cycleStart p q positive side) n) = _
    rw [ih]
    simp only [cycleStep, Nat.mod_add_mod]

private theorem cycleChargeGap (p q n : Nat) (pLong : 1 < p) (qLong : 1 < q) :
    cycleGap p q pLong qLong n =
      (if (n+1) % p = 0 then 2 else 0) + (if (n+1) % q = 0 then 2 else 0) := by
  let positive := cyclePositive p q pLong qLong
  let tick := cycleStep p q positive
  change clockPrefixGap tick (cycleCharge p q positive) (cycleStart p q positive false)
    (cycleStart p q positive true) n = _
  unfold cycleCharge
  rw [clockPrefixGap,
    clockPrefixCharge_potential tick (cyclePotential p q) (cycleStart p q positive false) n,
    clockPrefixCharge_potential tick (cyclePotential p q) (cycleStart p q positive true) n]
  unfold tick
  rw [clockOrbit_two_cycles p q positive false n, clockOrbit_two_cycles p q positive true n]
  have pAtStart : 1 % p = 1 := Nat.mod_eq_of_lt pLong
  have qAtStart : 1 % q = 1 := Nat.mod_eq_of_lt qLong
  simp only [cyclePotential, cycleStart, cyclePeriod, Nat.mod_add_mod,
    Bool.false_eq_true, ite_false, ite_true, pAtStart, qAtStart, Nat.one_ne_zero, Int.sub_zero]
  split <;> split <;> omega

private theorem twoCycles_gap_gt_two_iff (p q n : Nat) (pLong : 1 < p) (qLong : 1 < q) :
    2 < cycleGap p q pLong qLong n ↔
      Nat.lcm p q ∣ (n+1) := by
  rw [cycleChargeGap p q n pLong qLong]
  constructor
  · intro point
    apply Nat.lcm_dvd
    · by_cases h : (n+1) % p = 0
      · exact Nat.dvd_iff_mod_eq_zero.mpr h
      · simp only [h, ite_false] at point
        split at point <;> omega
    · by_cases h : (n+1) % q = 0
      · exact Nat.dvd_iff_mod_eq_zero.mpr h
      · simp only [h, ite_false] at point
        split at point <;> omega
  · intro both
    have left := Nat.dvd_trans (Nat.dvd_lcm_left p q) both
    have right := Nat.dvd_trans (Nat.dvd_lcm_right p q) both
    simp only [Nat.dvd_iff_mod_eq_zero.mp left, Nat.dvd_iff_mod_eq_zero.mp right, ite_true]
    decide

/-- Two disjoint finite cycles can first exceed a signed gap of two one step before
their joint return. The gap is four at that step and zero at the joint return. -/
theorem archiveClockTwoCycles_cutoff_sharp (p q : Nat) (pLong : 1 < p) (qLong : 1 < q) :
    ∃ (step : TwoCycleStates p q → TwoCycleStates p q) (charge : TwoCycleStates p q → Int)
      (left right : TwoCycleStates p q),
      clockOrbit step left p = left ∧ clockOrbit step right q = right ∧
      clockPrefixGap step charge left right (Nat.lcm p q) = 0 ∧
      clockPrefixGap step charge left right (Nat.lcm p q - 1) = 4 ∧
      ∀ n, n < Nat.lcm p q - 1 →
        0 ≤ clockPrefixGap step charge left right n ∧ clockPrefixGap step charge left right n ≤ 2 := by
  let positive := cyclePositive p q pLong qLong
  let step := cycleStep p q positive
  let charge := cycleCharge p q positive
  let left := cycleStart p q positive false
  let right := cycleStart p q positive true
  refine ⟨step, charge, left, right, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [step, left]
    rw [clockOrbit_two_cycles p q positive false p]
    simp only [cyclePeriod, Bool.false_eq_true, ite_false, Nat.mod_self, cycleStart]
  · dsimp only [step, right]
    rw [clockOrbit_two_cycles p q positive true q]
    simp only [cyclePeriod, ite_true, Nat.mod_self, cycleStart]
  · change cycleGap p q pLong qLong (Nat.lcm p q) = 0
    rw [cycleChargeGap]
    have leftMod := Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_lcm_left p q)
    have rightMod := Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_lcm_right p q)
    have lp : (Nat.lcm p q + 1) % p = 1 := by
      rw [← Nat.mod_add_mod, leftMod, Nat.zero_add, Nat.mod_eq_of_lt pLong]
    have rq : (Nat.lcm p q + 1) % q = 1 := by
      rw [← Nat.mod_add_mod, rightMod, Nat.zero_add, Nat.mod_eq_of_lt qLong]
    simp only [lp, rq, Nat.one_ne_zero, ite_false, Int.zero_add]
  · change cycleGap p q pLong qLong (Nat.lcm p q - 1) = 4
    rw [cycleChargeGap]
    have positivePeriod : 0 < Nat.lcm p q := Nat.lcm_pos (by omega) (by omega)
    rw [show Nat.lcm p q - 1 + 1 = Nat.lcm p q by omega]
    simp only [Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_lcm_left p q),
      Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_lcm_right p q), ite_true]
    decide
  · intro n early
    change 0 ≤ cycleGap p q pLong qLong n ∧ cycleGap p q pLong qLong n ≤ 2
    constructor
    · rw [cycleChargeGap]
      split <;> split <;> decide
    · apply Int.le_of_not_gt
      intro tooLarge
      have divides := (twoCycles_gap_gt_two_iff p q n pLong qLong).mp tooLarge
      have enough := Nat.le_of_dvd (Nat.succ_pos n) divides
      omega

private theorem clockOrbit_shift (step : S → S) (start : S) (n : Nat) :
    clockOrbit step (step start) n = clockOrbit step start (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [clockOrbit, ih]

private theorem clockPrefixCharge_shift (step : S → S) (charge : S → Int) (start : S) (n : Nat) :
    clockPrefixCharge step charge start (n+1) =
      charge start + clockPrefixCharge step charge (step start) n := by
  induction n with
  | zero => simp [clockPrefixCharge, clockOrbit]
  | succ n ih =>
    change clockPrefixCharge step charge start (n+1) + charge (clockOrbit step start (n+1)) =
      charge start + (clockPrefixCharge step charge (step start) n +
        charge (clockOrbit step (step start) n))
    rw [ih, clockOrbit_shift, Int.add_assoc]

/-- Represent a total action with a constant reading in the archive-clock interface. -/
@[expose] def oneActionStep (step : S → S) (state : S) (_ : Unit) : Option (PProd S Unit) :=
  some ⟨step state, ()⟩

/-- Represent a state-dependent charge for the sole action. -/
@[expose] def oneActionCost (charge : S → Int) (state : S) (_ : Unit) : Int := charge state

/-- The two unit readings agree. -/
@[expose] def matchesUnit (_ _ : Unit) : Bool := true

private theorem replayArchiveClock_oneAction (step : S → S) (charge : S → Int)
    (archive : List (PProd Unit Unit)) (start : S) :
    replayArchiveClock (oneActionStep step) (oneActionCost charge) matchesUnit archive start =
      some (clockPrefixCharge step charge start archive.length) := by
  induction archive generalizing start with
  | nil => rfl
  | cons entry rest ih =>
    change Option.map ((charge start).add)
      (replayArchiveClock (oneActionStep step) (oneActionCost charge) matchesUnit rest (step start)) =
        some (clockPrefixCharge step charge start (rest.length+1))
    rw [ih, clockPrefixCharge_shift]
    rfl

/-- A zero-charge joint return permits every signed replay gap to be witnessed
within the tails and the first joint period, with a strict bound on the length. -/
theorem oneAction_replay_gap_before_joint_return
    (step : S → S) (charge : S → Int) (left right : S) (leftTail rightTail leftPeriod rightPeriod : Nat)
    (leftPositive : 0 < leftPeriod) (rightPositive : 0 < rightPeriod)
    (leftReturns : clockOrbit step left (leftTail + leftPeriod) = clockOrbit step left leftTail)
    (rightReturns : clockOrbit step right (rightTail + rightPeriod) = clockOrbit step right rightTail)
    (zeroReturn : let tail := max leftTail rightTail
      let period := Nat.lcm leftPeriod rightPeriod
      clockPrefixGap step charge left right (tail + period) = clockPrefixGap step charge left right tail)
    (archive : List (PProd Unit Unit)) (a b : Int)
    (leftRun : replayArchiveClock (oneActionStep step) (oneActionCost charge) matchesUnit archive left = some a)
    (rightRun : replayArchiveClock (oneActionStep step) (oneActionCost charge) matchesUnit archive right = some b) :
    ∃ (shorter : List (PProd Unit Unit)) (c d : Int), shorter.length ≤ archive.length ∧
      shorter.length < max leftTail rightTail + Nat.lcm leftPeriod rightPeriod ∧
      replayArchiveClock (oneActionStep step) (oneActionCost charge) matchesUnit shorter left = some c ∧
      replayArchiveClock (oneActionStep step) (oneActionCost charge) matchesUnit shorter right = some d ∧
      a - b = c - d := by
  obtain ⟨k, noLonger, short, equalGap⟩ :=
    oneAction_gap_attained_before_joint_return step charge left right leftTail rightTail leftPeriod rightPeriod
      leftPositive rightPositive leftReturns rightReturns zeroReturn archive.length
  let shorter : List (PProd Unit Unit) := List.replicate k ⟨(), ()⟩
  let c := clockPrefixCharge step charge left k
  let d := clockPrefixCharge step charge right k
  have length : shorter.length = k := List.length_replicate
  rw [replayArchiveClock_oneAction] at leftRun rightRun
  refine ⟨shorter, c, d, by simpa only [length] using noLonger, by simpa only [length] using short, ?_, ?_, ?_⟩
  · rw [replayArchiveClock_oneAction, length]
  · rw [replayArchiveClock_oneAction, length]
  · rw [← Option.some.inj leftRun, ← Option.some.inj rightRun]
    exact equalGap

private theorem clockCount_succ (n : Nat) : Int.ofNat (n+1) = Int.ofNat n + 1 := rfl

private theorem clockPrefixGap_joint_return_zero_of_bounded
    (step : S → S) (charge : S → Int) (left right : S) (tail period : Nat)
    (leftReturns : clockOrbit step left (tail+period) = clockOrbit step left tail)
    (rightReturns : clockOrbit step right (tail+period) = clockOrbit step right tail)
    (cap : Int)
    (bounded : ∀ n, -cap ≤ clockPrefixGap step charge left right n ∧
      clockPrefixGap step charge left right n ≤ cap) :
    clockPrefixGap step charge left right (tail+period) = clockPrefixGap step charge left right tail := by
  let gap := clockPrefixGap step charge left right
  let initial := gap tail
  let delta := gap (tail+period) - initial
  change gap (tail+period) = initial
  have atTail : -cap ≤ initial ∧ initial ≤ cap := bounded tail
  have repeatDelta (k : Nat) :
      gap (tail+period*(k+1)) - gap (tail+period*k) = delta := by
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact clockPrefixGap_period_delta step charge left right tail period leftReturns rightReturns (period*k)
  have rises (positive : 0 < delta) (k : Nat) : initial + Int.ofNat k ≤ gap (tail+period*k) := by
    induction k with
    | zero => simp [initial]
    | succ k ih =>
      have next := repeatDelta k
      rw [clockCount_succ]
      omega
  have falls (negative : delta < 0) (k : Nat) : gap (tail+period*k) ≤ initial - Int.ofNat k := by
    induction k with
    | zero => simp [initial]
    | succ k ih =>
      have next := repeatDelta k
      rw [clockCount_succ]
      omega
  have couldNotRise : ¬ 0 < delta := by
    intro positive
    let k := (cap-initial).toNat + 1
    have tooHigh := rises positive k
    have ceiling := (bounded (tail+period*k)).2
    change gap (tail+period*k) ≤ cap at ceiling
    have enough : cap - initial < Int.ofNat k := by
      have count : Int.ofNat (cap-initial).toNat = cap-initial :=
        Int.toNat_of_nonneg (by omega)
      dsimp only [k]
      rw [clockCount_succ, count]
      omega
    omega
  have couldNotFall : ¬ delta < 0 := by
    intro negative
    let k := (initial+cap).toNat + 1
    have tooLow := falls negative k
    have floor := (bounded (tail+period*k)).1
    change -cap ≤ gap (tail+period*k) at floor
    have enough : initial + cap < Int.ofNat k := by
      have count : Int.ofNat (initial+cap).toNat = initial+cap :=
        Int.toNat_of_nonneg (by omega)
      dsimp only [k]
      rw [clockCount_succ, count]
      omega
    omega
  omega

/-- A uniform decoder exists at radius `radius` exactly when every pair
has zero joint return charge and all earlier gaps are bounded by twice the radius. -/
theorem oneActionUniformRadius_iff_joint_window
    (step : S → S) (charge : S → Int) (starts : List S) (tail period : S → Nat)
    (positive : ∀ i x, archiveStartAt starts i = some x → 0 < period x)
    (returns : ∀ i x, archiveStartAt starts i = some x →
      clockOrbit step x (tail x + period x) = clockOrbit step x (tail x))
    (radius : Nat) :
    HasUniformArchiveDecoder (oneActionStep step) (oneActionCost charge) matchesUnit starts radius ↔
      ForArchiveStartPairs starts (fun x y =>
        let jointTail := max (tail x) (tail y)
        let jointPeriod := Nat.lcm (period x) (period y)
        let cap : Int := Int.ofNat (radius + radius)
        let gap := clockPrefixGap step charge x y
        gap (jointTail+jointPeriod) = gap jointTail ∧
          ∀ n, n < jointTail+jointPeriod → -cap ≤ gap n ∧ gap n ≤ cap) := by
  rw [decoder_iff_all_pair_gaps]
  let cap : Int := Int.ofNat (radius + radius)
  constructor
  · intro accepted i j x y hx hy
    let gap := clockPrefixGap step charge x y
    have every (n : Nat) : -cap ≤ gap n ∧ gap n ≤ cap := by
      let archive : List (PProd Unit Unit) := List.replicate n ⟨(), ()⟩
      have left : replayArchiveClock (oneActionStep step) (oneActionCost charge)
          matchesUnit archive x = some (clockPrefixCharge step charge x n) := by
        rw [replayArchiveClock_oneAction, List.length_replicate]
      have right : replayArchiveClock (oneActionStep step) (oneActionCost charge)
          matchesUnit archive y = some (clockPrefixCharge step charge y n) := by
        rw [replayArchiveClock_oneAction, List.length_replicate]
      have bounds := accepted i j x y hx hy archive _ _ left right
      change gap n ≤ cap ∧ clockPrefixCharge step charge y n - clockPrefixCharge step charge x n ≤ cap
        at bounds
      dsimp only [gap, clockPrefixGap] at bounds ⊢
      omega
    refine ⟨?_, fun n _ => every n⟩
    let jointTail := max (tail x) (tail y)
    let jointPeriod := Nat.lcm (period x) (period y)
    exact clockPrefixGap_joint_return_zero_of_bounded step charge x y jointTail jointPeriod
      (clockOrbit_period_at_dvd step x _ _ _ _ (returns i x hx)
        (Nat.le_max_left _ _) (Nat.dvd_lcm_left _ _))
      (clockOrbit_period_at_dvd step y _ _ _ _ (returns j y hy)
        (Nat.le_max_right _ _) (Nat.dvd_lcm_right _ _))
      cap every
  · intro checked i j x y hx hy archive a b left right
    obtain ⟨zero, within⟩ := checked i j x y hx hy
    obtain ⟨k, _, short, equalGap⟩ := oneAction_gap_attained_before_joint_return step charge x y
      (tail x) (tail y) (period x) (period y) (positive i x hx) (positive j y hy)
      (returns i x hx) (returns j y hy)
      zero archive.length
    rw [replayArchiveClock_oneAction] at left right
    have leftCost := Option.some.inj left
    have rightCost := Option.some.inj right
    have bounds := within k short
    change a - b ≤ cap ∧ b - a ≤ cap
    change clockPrefixGap step charge x y archive.length = clockPrefixGap step charge x y k at equalGap
    change -cap ≤ clockPrefixGap step charge x y k ∧ clockPrefixGap step charge x y k ≤ cap at bounds
    rw [← equalGap] at bounds
    unfold clockPrefixGap at bounds
    rw [leftCost, rightCost] at bounds
    omega

end Omega.Computability.ArchiveTables
