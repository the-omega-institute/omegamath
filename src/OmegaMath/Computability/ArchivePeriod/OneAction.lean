/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Computability.ArchiveClockUniformRadius
import all OmegaMath.Computability.ArchiveClockUniformRadius
public import OmegaMath.Arithmetic.EventuallyPeriodic
public import OmegaMath.Arithmetic.Lcm
public import OmegaInit.Data.Nat.MinMax
import OmegaInit.Data.Nat.Dvd
import OmegaInit.Data.Nat.Lemmas

/-! Omega original.

For an everywhere-legal action with a constant reading, an archive is determined
by its length. Check one joint period after both starts enter their cycles.
-/

noncomputable section
@[expose] public section

namespace Omega.Computability.ArchivePeriod
open Omega
open Omega.Arithmetic (lcm PeriodicFrom)

universe u
variable {S : Type u}

/-! ### Orbits and accumulated charges -/

/-- State after a given number of applications of the action. -/
def clockOrbit (step : S → S) (start : S) (n : Nat) : S :=
  Nat.rec (motive := fun _ => S) start (fun _ state => step state) n

/-- Accumulated charge of the given number of actions. -/
def clockPrefixCharge (step : S → S) (charge : S → Int) (start : S) (n : Nat) : Int :=
  Nat.rec (motive := fun _ => Int) Int.zero
    (fun k total => total.add (charge (clockOrbit step start k))) n

/-- Signed difference of the two accumulated charges at the same length. -/
def clockPrefixGap (step : S → S) (charge : S → Int) (left right : S) (n : Nat) : Int :=
  (clockPrefixCharge step charge left n).sub (clockPrefixCharge step charge right n)

/-- An orbit that returns to an earlier state is periodic from there on. -/
theorem clockOrbit_periodic {step : S → S} {start : S} {tail period : Nat}
    (returns : Eq (clockOrbit step start (tail.add period)) (clockOrbit step start tail)) :
    PeriodicFrom (clockOrbit step start) tail period :=
  Arithmetic.from_tail
    (P := fun n => Eq (clockOrbit step start (n.add period)) (clockOrbit step start n)) returns
    (fun n _ ih => (congrArg (clockOrbit step start) (Nat.succ_add n period)).trans
      (congrArg step ih))

private theorem gap_succ (step : S → S) (charge : S → Int) (left right : S) (n : Nat) :
    Eq (clockPrefixGap step charge left right n.succ)
      ((clockPrefixGap step charge left right n).add
        ((charge (clockOrbit step left n)).sub (charge (clockOrbit step right n)))) :=
  let a := clockPrefixCharge step charge left n
  let b := clockPrefixCharge step charge right n
  let x := charge (clockOrbit step left n)
  let y := charge (clockOrbit step right n)
  (congrArg (a.add x).add (Int.neg_add (a := b) (b := y))).trans
    (Int.add_add_add_comm a x b.neg y.neg)

/-- Once both orbits are periodic, one more period changes the gap by a fixed amount. -/
theorem clockPrefixGap_add_period {step : S → S} (charge : S → Int) {left right : S}
    {tail period : Nat} (hl : PeriodicFrom (clockOrbit step left) tail period)
    (hr : PeriodicFrom (clockOrbit step right) tail period) : ∀ n, Nat.le tail n →
    let gap := clockPrefixGap step charge left right
    Eq (gap (n.add period)) ((gap n).add ((gap (tail.add period)).sub (gap tail))) :=
  let gap := clockPrefixGap step charge left right
  let delta := (gap (tail.add period)).sub (gap tail)
  Arithmetic.from_tail (P := fun n => Eq (gap (n.add period)) ((gap n).add delta))
    ((Int.add_comm (gap tail) delta).trans (Int.sub_add_cancel _ _)).symm
    (fun n late ih =>
      have same := Eq.map₂ (fun x y => (charge x).sub (charge y)) (hl n late) (hr n late)
      (congrArg gap (Nat.succ_add n period)).trans
        ((gap_succ step charge left right (n.add period)).trans
          ((Eq.map₂ Int.add ih same).trans
            ((Int.add_right_comm (gap n) delta _).trans
              (congrArg (fun z : Int => z.add delta) (gap_succ step charge left right n).symm)))))

private theorem gap_periodic {step : S → S} {charge : S → Int} {left right : S}
    {tail period : Nat} (hl : PeriodicFrom (clockOrbit step left) tail period)
    (hr : PeriodicFrom (clockOrbit step right) tail period)
    (zeroReturn : Eq (clockPrefixGap step charge left right (tail.add period))
      (clockPrefixGap step charge left right tail)) :
    PeriodicFrom (clockPrefixGap step charge left right) tail period :=
  fun n late => (clockPrefixGap_add_period charge hl hr n late).trans
    ((congrArg (clockPrefixGap step charge left right n).add (Int.sub_eq_zero.mpr zeroReturn)).trans
      (Int.add_zero _))

/-- A gap that stays between two bounds returns to its value after one joint period. -/
theorem clockPrefixGap_return_of_bounded {step : S → S} {charge : S → Int} {left right : S}
    {tail period : Nat} (hl : PeriodicFrom (clockOrbit step left) tail period)
    (hr : PeriodicFrom (clockOrbit step right) tail period) {low high : Int}
    (above : ∀ n, low.le (clockPrefixGap step charge left right n))
    (below : ∀ n, (clockPrefixGap step charge left right n).le high) :
    Eq (clockPrefixGap step charge left right (tail.add period))
      (clockPrefixGap step charge left right tail) :=
  Int.sub_eq_zero.mp (Arithmetic.increment_eq_zero_of_bounded
    (g := fun k => clockPrefixGap step charge left right (tail.add (period.mul k)))
    (fun k => (congrArg (clockPrefixGap step charge left right)
        (Nat.add_assoc tail (period.mul k) period).symm).trans
      (clockPrefixGap_add_period charge hl hr _ (Nat.le_add_right tail _)))
    (fun _ => above _) (fun _ => below _))

private theorem joint_left {step : S → S} {start : S} {tail period : Nat}
    (returns : Eq (clockOrbit step start (tail.add period)) (clockOrbit step start tail))
    (otherTail otherPeriod : Nat) :
    PeriodicFrom (clockOrbit step start) (Nat.max tail otherTail) (lcm period otherPeriod) :=
  (clockOrbit_periodic returns).multiple (Nat.le_max_left _ _) (Arithmetic.dvd_lcm_left _ _)

private theorem joint_right {step : S → S} {start : S} {tail period : Nat}
    (returns : Eq (clockOrbit step start (tail.add period)) (clockOrbit step start tail))
    (otherTail otherPeriod : Nat) :
    PeriodicFrom (clockOrbit step start) (Nat.max otherTail tail) (lcm otherPeriod period) :=
  (clockOrbit_periodic returns).multiple (Nat.le_max_right _ _) (Arithmetic.dvd_lcm_right _ _)

/-! ### Replays of a single action with a constant reading -/

/-- Represent a total action with a constant reading in the archive-clock interface. -/
def oneActionStep (step : S → S) (state : S) (_ : Unit) : Option (PProd S Unit) :=
  Option.some ⟨step state, Unit.unit⟩

/-- Represent a state-dependent charge for the sole action. -/
def oneActionCost (charge : S → Int) (state : S) (_ : Unit) : Int := charge state

/-- The two unit readings agree. -/
def matchesUnit (_ _ : Unit) : Bool := Bool.true

private theorem clockOrbit_shift (step : S → S) (start : S) (n : Nat) :
    Eq (clockOrbit step (step start) n) (clockOrbit step start n.succ) :=
  Nat.rec (motive := fun n => Eq (clockOrbit step (step start) n) (clockOrbit step start n.succ))
    rfl (fun _ ih => congrArg step ih) n

private theorem clockPrefixCharge_shift (step : S → S) (charge : S → Int) (start : S) (n : Nat) :
    Eq (clockPrefixCharge step charge start n.succ)
      ((charge start).add (clockPrefixCharge step charge (step start) n)) :=
  Nat.rec (motive := fun n => Eq (clockPrefixCharge step charge start n.succ)
      ((charge start).add (clockPrefixCharge step charge (step start) n)))
    ((Int.zero_add (charge start)).trans (Int.add_zero (charge start)).symm)
    (fun n ih => (Eq.map₂ Int.add ih (congrArg charge (clockOrbit_shift step start n).symm)).trans
      (Int.add_assoc _ _ _)) n

/-- A record of the sole action always replays, and its cost depends only on its length. -/
theorem replayArchiveClock_oneAction (step : S → S) (charge : S → Int)
    (archive : List (PProd Unit Unit)) : ∀ start : S,
    Eq (replayArchiveClock (oneActionStep step) (oneActionCost charge) matchesUnit archive start)
      (Option.some (clockPrefixCharge step charge start archive.length)) :=
  List.rec (motive := fun archive => ∀ start : S,
      Eq (replayArchiveClock (oneActionStep step) (oneActionCost charge) matchesUnit archive start)
        (Option.some (clockPrefixCharge step charge start archive.length)))
    (fun _ => rfl)
    (fun _ rest ih start => (congrArg (Option.map (charge start).add) (ih (step start))).trans
      (congrArg Option.some (clockPrefixCharge_shift step charge start rest.length).symm)) archive

/-- The record of a given number of actions. -/
def oneActionArchive (n : Nat) : List (PProd Unit Unit) :=
  Nat.rec (motive := fun _ => List (PProd Unit Unit)) List.nil
    (fun _ rest => List.cons ⟨Unit.unit, Unit.unit⟩ rest) n

/-- The record of `n` actions has length `n`. -/
theorem length_oneActionArchive (n : Nat) : Eq (oneActionArchive n).length n :=
  Nat.rec (motive := fun n => Eq (oneActionArchive n).length n) rfl
    (fun _ ih => congrArg Nat.succ ih) n

private theorem replay_oneActionArchive (step : S → S) (charge : S → Int) (n : Nat) (start : S) :
    Eq (replayArchiveClock (oneActionStep step) (oneActionCost charge) matchesUnit
        (oneActionArchive n) start)
      (Option.some (clockPrefixCharge step charge start n)) :=
  (replayArchiveClock_oneAction step charge (oneActionArchive n) start).trans
    (congrArg (fun m => Option.some (clockPrefixCharge step charge start m))
      (length_oneActionArchive n))

private theorem some_injective {A : Type u} {a b : A} (h : Eq (Option.some a) (Option.some b)) :
    Eq a b :=
  congrArg (fun o : Option A => o.getD a) h

private theorem replay_gap {step : S → S} {charge : S → Int} {left right : S}
    {archive : List (PProd Unit Unit)} {a b : Int}
    (leftRun : Eq (replayArchiveClock (oneActionStep step) (oneActionCost charge) matchesUnit
      archive left) (Option.some a))
    (rightRun : Eq (replayArchiveClock (oneActionStep step) (oneActionCost charge) matchesUnit
      archive right) (Option.some b)) :
    Eq (a.sub b) (clockPrefixGap step charge left right archive.length) :=
  Eq.map₂ Int.sub
    (some_injective (leftRun.symm.trans (replayArchiveClock_oneAction step charge archive left)))
    (some_injective (rightRun.symm.trans (replayArchiveClock_oneAction step charge archive right)))

/-- A zero-charge joint return permits every signed replay gap to be witnessed
within the tails and the first joint period, with a strict bound on the length. -/
theorem oneAction_replay_gap_before_joint_return
    (step : S → S) (charge : S → Int) (left right : S)
    (leftTail rightTail leftPeriod rightPeriod : Nat)
    (leftPositive : Nat.lt Nat.zero leftPeriod) (rightPositive : Nat.lt Nat.zero rightPeriod)
    (leftReturns : Eq (clockOrbit step left (leftTail.add leftPeriod))
      (clockOrbit step left leftTail))
    (rightReturns : Eq (clockOrbit step right (rightTail.add rightPeriod))
      (clockOrbit step right rightTail))
    (zeroReturn : let tail := Nat.max leftTail rightTail
      let period := lcm leftPeriod rightPeriod
      Eq (clockPrefixGap step charge left right (tail.add period))
        (clockPrefixGap step charge left right tail))
    (archive : List (PProd Unit Unit)) (a b : Int)
    (leftRun : Eq (replayArchiveClock (oneActionStep step) (oneActionCost charge) matchesUnit
      archive left) (Option.some a))
    (rightRun : Eq (replayArchiveClock (oneActionStep step) (oneActionCost charge) matchesUnit
      archive right) (Option.some b)) :
    Exists (fun shorter : List (PProd Unit Unit) => Exists (fun c : Int => Exists (fun d : Int =>
      And (Nat.le shorter.length archive.length)
      (And (Nat.lt shorter.length
        ((Nat.max leftTail rightTail).add (lcm leftPeriod rightPeriod)))
      (And (Eq (replayArchiveClock (oneActionStep step) (oneActionCost charge) matchesUnit
        shorter left) (Option.some c))
      (And (Eq (replayArchiveClock (oneActionStep step) (oneActionCost charge) matchesUnit
        shorter right) (Option.some d))
        (Eq (a.sub b) (c.sub d)))))))) :=
  ((gap_periodic (joint_left leftReturns rightTail rightPeriod)
      (joint_right rightReturns leftTail leftPeriod) zeroReturn).early_value
    (Arithmetic.lcm_pos leftPositive rightPositive) archive.length).elim (fun k found =>
      have size := (length_oneActionArchive k).symm
      Exists.intro (oneActionArchive k) (Exists.intro (clockPrefixCharge step charge left k)
        (Exists.intro (clockPrefixCharge step charge right k)
          (And.intro (Eq.subst (motive := fun n => Nat.le n archive.length) size found.left)
            (And.intro (Eq.subst (motive := fun n => Nat.lt n _) size found.right.left)
              (And.intro (replay_oneActionArchive step charge k left)
                (And.intro (replay_oneActionArchive step charge k right)
                  ((replay_gap leftRun rightRun).trans found.right.right))))))))

private theorem two_sided {x y t : Int} (h : And ((x.sub y).le t) ((y.sub x).le t)) :
    And (t.neg.le (x.sub y)) ((x.sub y).le t) :=
  have moved : Eq (t.sub (y.sub x)) ((x.sub y).sub t.neg) :=
    (congrArg t.add (Int.neg_sub y x)).trans
      ((Int.add_comm t (x.sub y)).trans (congrArg (x.sub y).add (Int.neg_neg t).symm))
  And.intro (Eq.subst (motive := Int.NonNeg) moved h.right) h.left

private theorem two_sided_back {x y t : Int} (h : And (t.neg.le (x.sub y)) ((x.sub y).le t)) :
    And ((x.sub y).le t) ((y.sub x).le t) :=
  have moved : Eq ((x.sub y).sub t.neg) (t.sub (y.sub x)) :=
    (congrArg (x.sub y).add (Int.neg_neg t)).trans
      ((Int.add_comm (x.sub y) t).trans (congrArg t.add (Int.neg_sub y x).symm))
  And.intro h.right (Eq.subst (motive := Int.NonNeg) moved h.left)

/-- A uniform decoder exists at radius `radius` exactly when every pair
has zero joint return charge and all earlier gaps are bounded by twice the radius. -/
theorem oneActionUniformRadius_iff_joint_window
    (step : S → S) (charge : S → Int) (starts : List S) (tail period : S → Nat)
    (positive : ∀ i x, Eq (archiveStartAt starts i) (Option.some x) →
      Nat.lt Nat.zero (period x))
    (returns : ∀ i x, Eq (archiveStartAt starts i) (Option.some x) →
      Eq (clockOrbit step x ((tail x).add (period x))) (clockOrbit step x (tail x)))
    (radius : Nat) :
    Iff (HasUniformArchiveDecoder (oneActionStep step) (oneActionCost charge) matchesUnit
        starts radius)
      (ForArchiveStartPairs starts (fun x y =>
        let jointTail := Nat.max (tail x) (tail y)
        let jointPeriod := lcm (period x) (period y)
        let cap : Int := Int.ofNat (radius.add radius)
        let gap := clockPrefixGap step charge x y
        And (Eq (gap (jointTail.add jointPeriod)) (gap jointTail))
          (∀ n, Nat.lt n (jointTail.add jointPeriod) →
            And (cap.neg.le (gap n)) ((gap n).le cap)))) :=
  let bridge := decoder_iff_all_pair_gaps (oneActionStep step) (oneActionCost charge) matchesUnit
    starts radius
  let cap : Int := Int.ofNat (radius.add radius)
  Iff.intro
    (fun decoder i j x y hx hy =>
      have every : ∀ n, And (cap.neg.le (clockPrefixGap step charge x y n))
          ((clockPrefixGap step charge x y n).le cap) := fun n =>
        two_sided (bridge.mp decoder i j x y hx hy (oneActionArchive n) _ _
          (replay_oneActionArchive step charge n x) (replay_oneActionArchive step charge n y))
      And.intro
        (clockPrefixGap_return_of_bounded
          (joint_left (returns i x hx) (tail y) (period y))
          (joint_right (returns j y hy) (tail x) (period x))
          (fun n => (every n).left) (fun n => (every n).right))
        (fun n _ => every n))
    (fun checked => bridge.mpr (fun i j x y hx hy archive _ _ leftRun rightRun =>
      have window := checked i j x y hx hy
      ((gap_periodic (joint_left (returns i x hx) (tail y) (period y))
          (joint_right (returns j y hy) (tail x) (period x)) window.left).early_value
        (Arithmetic.lcm_pos (positive i x hx) (positive j y hy)) archive.length).elim
          (fun k found => two_sided_back
            (Eq.subst (motive := fun z : Int => And (cap.neg.le z) (z.le cap))
              ((replay_gap leftRun rightRun).trans found.right.right).symm
              (window.right k found.right.left)))))

/-! ### Two disjoint cycles show that the window cannot be shortened -/

/-- The period of the cycle on the given side. -/
def cyclePeriod (p q : Nat) (side : Bool) : Nat := Bool.rec p q side

/-- A finite disjoint union of cycles, with the side identifying the period. -/
abbrev TwoCycleStates (p q : Nat) := Sigma (fun side : Bool => Fin (cyclePeriod p q side))

/-- Two at the last place of a cycle of the given length and zero elsewhere. -/
private def cyclePulse (period place : Nat) : Int :=
  Nat.rec (motive := fun _ => Int) Int.two (fun _ _ => Int.zero) (place.succ.mod period)

private def cycleSign (side : Bool) (z : Int) : Int := Bool.rec z z.neg side

private def cyclePotential (p q : Nat) (x : TwoCycleStates p q) : Int :=
  cycleSign x.fst (cyclePulse (cyclePeriod p q x.fst) x.snd.val)

section TwoCycles
variable {p q : Nat} (positive : ∀ side, Nat.lt Nat.zero (cyclePeriod p q side))

private def cycleAt (side : Bool) (n : Nat) : TwoCycleStates p q :=
  ⟨side, ⟨n.mod (cyclePeriod p q side), Nat.mod_lt n (positive side)⟩⟩

private def cycleStep (x : TwoCycleStates p q) : TwoCycleStates p q :=
  cycleAt positive x.fst x.snd.val.succ

private def cycleCharge (x : TwoCycleStates p q) : Int :=
  (cyclePotential p q (cycleStep positive x)).sub (cyclePotential p q x)

private theorem cycleAt_congr (side : Bool) {m n : Nat}
    (h : Eq (m.mod (cyclePeriod p q side)) (n.mod (cyclePeriod p q side))) :
    Eq (cycleAt positive side m) (cycleAt positive side n) :=
  Eq.rec (motive := fun r e => Eq (cycleAt positive side m)
    (⟨side, ⟨r, Eq.subst (motive := fun r => Nat.lt r (cyclePeriod p q side)) e
      (Nat.mod_lt m (positive side))⟩⟩ : TwoCycleStates p q)) rfl h

private theorem mod_succ_mod (n d : Nat) : Eq ((n.mod d).succ.mod d) (n.succ.mod d) :=
  Nat.mod_add_mod n d Nat.one

private theorem cycleOrbit (side : Bool) (n : Nat) :
    Eq (clockOrbit (cycleStep positive) (cycleAt positive side Nat.zero) n)
      (cycleAt positive side n) :=
  Nat.rec (motive := fun n => Eq (clockOrbit (cycleStep positive)
      (cycleAt positive side Nat.zero) n) (cycleAt positive side n)) rfl
    (fun n ih => (congrArg (cycleStep positive) ih).trans
      (cycleAt_congr positive side (mod_succ_mod n (cyclePeriod p q side)))) n

private theorem potential_cycleAt (side : Bool) (n : Nat) :
    Eq (cyclePotential p q (cycleAt positive side n))
      (cycleSign side (cyclePulse (cyclePeriod p q side) n)) :=
  congrArg (fun r => cycleSign side (Nat.rec (motive := fun _ => Int) Int.two
    (fun _ _ => Int.zero) r)) (mod_succ_mod n (cyclePeriod p q side))

private theorem telescope {S : Type u} (step : S → S) (potential : S → Int) (start : S) (n : Nat) :
    Eq (clockPrefixCharge step (fun x => (potential (step x)).sub (potential x)) start n)
      ((potential (clockOrbit step start n)).sub (potential start)) :=
  Nat.rec (motive := fun n =>
      Eq (clockPrefixCharge step (fun x => (potential (step x)).sub (potential x)) start n)
        ((potential (clockOrbit step start n)).sub (potential start)))
    (Int.sub_self (potential start)).symm
    (fun n ih =>
      let now := potential (clockOrbit step start n)
      let next := potential (clockOrbit step start n.succ)
      (congrArg (fun z : Int => z.add (next.sub now)) ih).trans
        ((Int.add_comm _ _).trans ((Int.add_assoc next now.neg _).trans
          (congrArg next.add (Int.neg_add_cancel_left now (potential start).neg))))) n

private theorem pulse_hit {d n : Nat} (h : Arithmetic.Dvd d n.succ) : Eq (cyclePulse d n) Int.two :=
  congrArg (Nat.rec (motive := fun _ => Int) Int.two (fun _ _ => Int.zero))
    (Nat.dvd_iff_mod_eq_zero.mp h)

private theorem pulse_start {d : Nat} (long : Nat.lt Nat.one d) :
    Eq (cyclePulse d Nat.zero) Int.zero :=
  congrArg (Nat.rec (motive := fun _ => Int) Int.two (fun _ _ => Int.zero))
    (Nat.mod_eq_of_lt long)

private theorem pulse_after {d n : Nat} (long : Nat.lt Nat.one d) (h : Arithmetic.Dvd d n) :
    Eq (cyclePulse d n) Int.zero :=
  (congrArg (Nat.rec (motive := fun _ => Int) Int.two (fun _ _ => Int.zero))
    ((mod_succ_mod n d).symm.trans
      (congrArg (fun r : Nat => r.succ.mod d) (Nat.dvd_iff_mod_eq_zero.mp h)))).trans
    (pulse_start long)

private theorem pulse_cases (d n : Nat) :
    Or (And (Arithmetic.Dvd d n.succ) (Eq (cyclePulse d n) Int.two))
      (Eq (cyclePulse d n) Int.zero) :=
  Nat.rec (motive := fun r => Eq (n.succ.mod d) r →
      Or (And (Arithmetic.Dvd d n.succ) (Eq (cyclePulse d n) Int.two))
        (Eq (cyclePulse d n) Int.zero))
    (fun h => Or.inl (And.intro (Nat.dvd_iff_mod_eq_zero.mpr h)
      (pulse_hit (Nat.dvd_iff_mod_eq_zero.mpr h))))
    (fun _ _ h => Or.inr (congrArg (Nat.rec (motive := fun _ => Int) Int.two
      (fun _ _ => Int.zero)) h)) (n.succ.mod d) rfl

private theorem cycleGap (pLong : Nat.lt Nat.one p) (qLong : Nat.lt Nat.one q) (n : Nat) :
    Eq (clockPrefixGap (cycleStep positive) (cycleCharge positive)
        (cycleAt positive Bool.false Nat.zero) (cycleAt positive Bool.true Nat.zero) n)
      ((cyclePulse p n).add (cyclePulse q n)) :=
  have total : ∀ side, Eq (cyclePulse (cyclePeriod p q side) Nat.zero) Int.zero →
      Eq (clockPrefixCharge (cycleStep positive) (cycleCharge positive)
        (cycleAt positive side Nat.zero) n)
        (cycleSign side (cyclePulse (cyclePeriod p q side) n)) := fun side start =>
    (telescope (cycleStep positive) (cyclePotential p q) (cycleAt positive side Nat.zero) n).trans
      ((Eq.map₂ Int.sub
        ((congrArg (cyclePotential p q) (cycleOrbit positive side n)).trans
          (potential_cycleAt positive side n))
        ((potential_cycleAt positive side Nat.zero).trans
          ((congrArg (cycleSign side) start).trans
            (Bool.rec (motive := fun side => Eq (cycleSign side Int.zero) Int.zero)
              rfl rfl side)))).trans (Int.sub_zero _))
  (Eq.map₂ Int.sub (total Bool.false (pulse_start pLong))
    (total Bool.true (pulse_start qLong))).trans
    (congrArg (cyclePulse p n).add (Int.neg_neg (cyclePulse q n)))

end TwoCycles

/-- Two disjoint finite cycles can first exceed a signed gap of two one step before
their joint return. The gap is four at that step and zero at the joint return. -/
theorem archiveClockTwoCycles_cutoff_sharp (p q : Nat) (pLong : Nat.lt Nat.one p)
    (qLong : Nat.lt Nat.one q) :
    Exists (fun step : TwoCycleStates p q → TwoCycleStates p q =>
      Exists (fun charge : TwoCycleStates p q → Int =>
      Exists (fun left : TwoCycleStates p q => Exists (fun right : TwoCycleStates p q =>
        let gap := clockPrefixGap step charge left right
        And (Eq (clockOrbit step left p) left) (And (Eq (clockOrbit step right q) right)
          (And (Eq (gap (lcm p q)) (Int.ofNat 0))
            (And (Eq (gap ((lcm p q).sub 1)) (Int.ofNat 4))
              (∀ n, Nat.lt n ((lcm p q).sub 1) →
                And ((Int.ofNat 0).le (gap n)) ((gap n).le (Int.ofNat 2)))))))))) :=
  have pPositive : Nat.lt Nat.zero p := Nat.lt_of_succ_lt pLong
  have qPositive : Nat.lt Nat.zero q := Nat.lt_of_succ_lt qLong
  let positive : ∀ side, Nat.lt Nat.zero (cyclePeriod p q side) := fun side =>
    Bool.rec (motive := fun side => Nat.lt Nat.zero (cyclePeriod p q side))
      pPositive qPositive side
  have joint : Eq ((lcm p q).sub 1).succ (lcm p q) :=
    Nat.succ_pred_eq_of_pos (Arithmetic.lcm_pos pPositive qPositive)
  have value := cycleGap positive pLong qLong
  have closes : ∀ side, Eq (clockOrbit (cycleStep positive) (cycleAt positive side Nat.zero)
      (cyclePeriod p q side)) (cycleAt positive side Nat.zero) := fun side =>
    (cycleOrbit positive side _).trans (cycleAt_congr positive side
      ((Nat.mod_self _).trans (Nat.zero_mod _).symm))
  have within : ∀ a b : Nat, Nat.le (a.add b) 2 →
      ∀ {x y : Int}, Eq x (Int.ofNat a) → Eq y (Int.ofNat b) →
      And ((Int.ofNat 0).le (x.add y)) ((x.add y).le (Int.ofNat 2)) := fun a b small {x y} ex ey =>
    have sum : Eq (x.add y) (Int.ofNat (a.add b)) := Eq.map₂ Int.add ex ey
    Eq.subst (motive := fun z : Int => And ((Int.ofNat 0).le z) (z.le (Int.ofNat 2))) sum.symm
      (And.intro (Int.ofNat_le.mpr (Nat.zero_le _)) (Int.ofNat_le.mpr small))
  Exists.intro (cycleStep positive) (Exists.intro (cycleCharge positive)
    (Exists.intro (cycleAt positive Bool.false Nat.zero)
      (Exists.intro (cycleAt positive Bool.true Nat.zero)
        (And.intro (closes Bool.false) (And.intro (closes Bool.true)
          (And.intro
            ((value (lcm p q)).trans (Eq.map₂ Int.add
              (pulse_after pLong (Arithmetic.dvd_lcm_left p q))
              (pulse_after qLong (Arithmetic.dvd_lcm_right p q))))
            (And.intro
              ((value ((lcm p q).sub 1)).trans (Eq.map₂ Int.add
                (pulse_hit (Eq.subst (motive := Arithmetic.Dvd p) joint.symm
                  (Arithmetic.dvd_lcm_left p q)))
                (pulse_hit (Eq.subst (motive := Arithmetic.Dvd q) joint.symm
                  (Arithmetic.dvd_lcm_right p q)))))
              (fun n early =>
                Eq.subst (motive := fun z : Int =>
                    And ((Int.ofNat 0).le z) (z.le (Int.ofNat 2))) (value n).symm
                  ((pulse_cases p n).elim
                    (fun hitP => (pulse_cases q n).elim
                      (fun hitQ => False.elim (Arithmetic.lt_irrefl n
                        (Nat.lt_of_lt_of_le early (Nat.le_of_succ_le_succ
                          (Eq.subst (motive := fun m => Nat.le m n.succ) joint.symm
                            (Arithmetic.le_of_dvd_of_pos
                              (Arithmetic.lcm_dvd hitP.left hitQ.left)
                              (Nat.succ_le_succ (Nat.zero_le n))))))))
                      (fun missQ => within 2 0 (Nat.le_refl 2) hitP.right missQ))
                    (fun missP => (pulse_cases q n).elim
                      (fun hitQ => within 0 2 (Nat.le_refl 2) missP hitQ.right)
                      (fun missQ => within 0 0 (Nat.zero_le 2) missP missQ)))))))))))

end Omega.Computability.ArchivePeriod
