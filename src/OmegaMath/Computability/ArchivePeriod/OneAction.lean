/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Computability.ArchiveClockUniformRadius
import all OmegaMath.Computability.ArchiveClockUniformRadius
public import OmegaMath.Arithmetic.EventuallyPeriodic
public import OmegaMath.Arithmetic.Euclidean.Lcm
public import OmegaMath.Computability.FiniteOrbit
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
open Omega.FiniteOrbit (orbit)

universe u
variable {S : Type u}

/-! ### Orbits and accumulated charges -/

/-- Accumulated charge of the given number of actions. -/
def clockPrefixCharge (step : S → S) (charge : S → Int) (start : S) (n : Nat) : Int :=
  Nat.rec (motive := fun _ => Int) Int.zero
    (fun k total => total.add (charge (orbit step start k))) n

/-- Signed difference of the two accumulated charges at the same length. -/
def clockPrefixGap (step : S → S) (charge : S → Int) (left right : S) (n : Nat) : Int :=
  (clockPrefixCharge step charge left n).sub (clockPrefixCharge step charge right n)

/-- An orbit that returns to an earlier state is periodic from there on. -/
theorem orbit_periodic {step : S → S} {start : S} {tail period : Nat}
    (returns : Eq (orbit step start (tail.add period)) (orbit step start tail)) :
    PeriodicFrom (orbit step start) tail period :=
  fun _ late => FiniteOrbit.periodic_of_return returns late

private theorem gap_succ (step : S → S) (charge : S → Int) (left right : S) (n : Nat) :
    Eq (clockPrefixGap step charge left right n.succ)
      ((clockPrefixGap step charge left right n).add
        ((charge (orbit step left n)).sub (charge (orbit step right n)))) :=
  let a := clockPrefixCharge step charge left n
  let b := clockPrefixCharge step charge right n
  let x := charge (orbit step left n)
  let y := charge (orbit step right n)
  (congrArg (a.add x).add (Int.neg_add (a := b) (b := y))).trans
    (Int.add_add_add_comm a x b.neg y.neg)

/-- Once both orbits are periodic, one more period changes the gap by a fixed amount. -/
theorem clockPrefixGap_add_period {step : S → S} (charge : S → Int) {left right : S}
    {tail period : Nat} (hl : PeriodicFrom (orbit step left) tail period)
    (hr : PeriodicFrom (orbit step right) tail period) : ∀ n, Nat.le tail n →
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
    {tail period : Nat} (hl : PeriodicFrom (orbit step left) tail period)
    (hr : PeriodicFrom (orbit step right) tail period)
    (zeroReturn : Eq (clockPrefixGap step charge left right (tail.add period))
      (clockPrefixGap step charge left right tail)) :
    PeriodicFrom (clockPrefixGap step charge left right) tail period :=
  fun n late => (clockPrefixGap_add_period charge hl hr n late).trans
    ((congrArg (clockPrefixGap step charge left right n).add (Int.sub_eq_zero.mpr zeroReturn)).trans
      (Int.add_zero _))

/-- A gap that stays between two bounds returns to its value after one joint period. -/
theorem clockPrefixGap_return_of_bounded {step : S → S} {charge : S → Int} {left right : S}
    {tail period : Nat} (hl : PeriodicFrom (orbit step left) tail period)
    (hr : PeriodicFrom (orbit step right) tail period) {low high : Int}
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
    (returns : Eq (orbit step start (tail.add period)) (orbit step start tail))
    (otherTail otherPeriod : Nat) :
    PeriodicFrom (orbit step start) (Nat.max tail otherTail) (lcm period otherPeriod) :=
  (orbit_periodic returns).multiple (Nat.le_max_left _ _) (Arithmetic.dvd_lcm_left _ _)

private theorem joint_right {step : S → S} {start : S} {tail period : Nat}
    (returns : Eq (orbit step start (tail.add period)) (orbit step start tail))
    (otherTail otherPeriod : Nat) :
    PeriodicFrom (orbit step start) (Nat.max otherTail tail) (lcm otherPeriod period) :=
  (orbit_periodic returns).multiple (Nat.le_max_right _ _) (Arithmetic.dvd_lcm_right _ _)

/-! ### Replays of a single action with a constant reading -/

/-- Represent a total action with a constant reading in the archive-clock interface. -/
def oneActionStep (step : S → S) (state : S) (_ : Unit) : Option (PProd S Unit) :=
  Option.some ⟨step state, Unit.unit⟩

/-- Represent a state-dependent charge for the sole action. -/
def oneActionCost (charge : S → Int) (state : S) (_ : Unit) : Int := charge state

/-- The two unit readings agree. -/
def matchesUnit (_ _ : Unit) : Bool := Bool.true

/-- The first step can be separated from the rest of the orbit. -/
theorem orbit_shift (step : S → S) (start : S) (n : Nat) :
    Eq (orbit step (step start) n) (orbit step start n.succ) :=
  Nat.rec (motive := fun n => Eq (orbit step (step start) n) (orbit step start n.succ))
    rfl (fun _ ih => congrArg step ih) n

private theorem clockPrefixCharge_shift (step : S → S) (charge : S → Int) (start : S) (n : Nat) :
    Eq (clockPrefixCharge step charge start n.succ)
      ((charge start).add (clockPrefixCharge step charge (step start) n)) :=
  Nat.rec (motive := fun n => Eq (clockPrefixCharge step charge start n.succ)
      ((charge start).add (clockPrefixCharge step charge (step start) n)))
    ((Int.zero_add (charge start)).trans (Int.add_zero (charge start)).symm)
    (fun n ih => (Eq.map₂ Int.add ih (congrArg charge (orbit_shift step start n).symm)).trans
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
    (leftReturns : Eq (orbit step left (leftTail.add leftPeriod))
      (orbit step left leftTail))
    (rightReturns : Eq (orbit step right (rightTail.add rightPeriod))
      (orbit step right rightTail))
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

/-- Two one-sided bounds on the differences give a two-sided bound. -/
theorem two_sided {x y t : Int} (h : And ((x.sub y).le t) ((y.sub x).le t)) :
    And (t.neg.le (x.sub y)) ((x.sub y).le t) :=
  have moved : Eq (t.sub (y.sub x)) ((x.sub y).sub t.neg) :=
    (congrArg t.add (Int.neg_sub y x)).trans
      ((Int.add_comm t (x.sub y)).trans (congrArg (x.sub y).add (Int.neg_neg t).symm))
  And.intro (Eq.subst (motive := Int.NonNeg) moved h.right) h.left

/-- A two-sided bound gives bounds on both differences. -/
theorem two_sided_back {x y t : Int} (h : And (t.neg.le (x.sub y)) ((x.sub y).le t)) :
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
      Eq (orbit step x ((tail x).add (period x))) (orbit step x (tail x)))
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

end Omega.Computability.ArchivePeriod
