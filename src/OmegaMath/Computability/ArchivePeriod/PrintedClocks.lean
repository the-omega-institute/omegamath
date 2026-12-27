/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Computability.ArchivePeriod.GreatestGap
import all OmegaInit.Core
import all OmegaInit.Prelude
import OmegaInit.Data.Int.Order
import OmegaInit.Data.Nat.Dvd
import OmegaInit.Data.Nat.Lemmas

/-! Omega original.

Greatest gaps of clocks with given periods, means and tolerances, with charges that attain them.
A walk with the stated weight bounds the gap from above, and a pair of clocks given by the charges
of one period of each attains it. All remaining conditions are compared by evaluation.
-/

noncomputable section
@[expose] public section

namespace Omega.Computability.ArchivePeriod
open Omega
open Omega.FiniteOrbit (orbit)

/-- The entry of a list at the given place, and zero behind its end. -/
def entry (values : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => Nat.zero)
    (fun first _ later n => Nat.rec (motive := fun _ => Nat) first (fun k _ => later k) n) values

/-- The list with the one given entry. -/
def row1 (a : Nat) : List Nat := .cons a .nil
/-- The list of the two given entries. -/
def row2 (a b : Nat) : List Nat := .cons a (row1 b)
/-- The list of the three given entries. -/
def row3 (a b c : Nat) : List Nat := .cons a (row2 b c)
/-- The list of the four given entries. -/
def row4 (a b c d : Nat) : List Nat := .cons a (row3 b c d)
/-- The list of the six given entries. -/
def row6 (a b c d e f : Nat) : List Nat := .cons a (.cons b (row4 c d e f))

/-- The states below `p` form one cycle and the next `q` states form another. -/
def twoRings (p q n : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat)
    (Bool.rec (motive := fun _ => Nat) n.succ p (Nat.beq n.succ (p.add q))) Nat.zero
    (Nat.beq n.succ p)

/-- The charge listed for a state. An entry zero counts as one, so every charge is positive. -/
def listedCharge (values : List Nat) (n : Nat) : Int := Int.ofNat (entry values n).pred.succ

/-- The number `value` is the greatest gap at the given step, and the clocks with the charges
`left` and `right`, listed for one period of each, are admissible and attain it. -/
def GreatestGapBy (p q d t : Nat) (observed : Nat → Nat) (tick : Nat)
    (left right : List Nat) (value : Nat) : Prop :=
  And (IsGreatestGap p q d t observed tick (Int.ofNat value))
    (And (AdmissibleClocks p q d t observed (twoRings p q) (listedCharge
      (left.append right)) Nat.zero p)
      (Eq (clockPrefixGap (twoRings p q) (listedCharge (left.append right)) Nat.zero p tick)
        (Int.ofNat value)))

private def allBelow (n : Nat) (test : Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) Bool.true
    (fun k rest => Bool.rec (motive := fun _ => Bool) Bool.false rest (test k)) n

private theorem allBelow_spec {test : Nat → Bool} (n : Nat) : Eq (allBelow n test) Bool.true →
    ∀ k, Nat.lt k n → Eq (test k) Bool.true :=
  Nat.rec (motive := fun n => Eq (allBelow n test) Bool.true →
      ∀ k, Nat.lt k n → Eq (test k) Bool.true)
    (fun _ k h => False.elim (Nat.not_lt_zero k h))
    (fun n ih h k hk =>
      have split : ∀ b, Eq (test n) b → And (Eq (test n) Bool.true)
          (Eq (allBelow n test) Bool.true) := fun b =>
        Bool.rec (motive := fun b => Eq (test n) b → And (Eq (test n) Bool.true)
            (Eq (allBelow n test) Bool.true))
          (fun e => Bool.noConfusion ((congrArg (fun b => Bool.rec (motive := fun _ => Bool)
            Bool.false (allBelow n test) b) e).symm.trans h))
          (fun e => And.intro e ((congrArg (fun b => Bool.rec (motive := fun _ => Bool)
            Bool.false (allBelow n test) b) e).symm.trans h)) b
      have both := split (test n) rfl
      (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk)).elim (ih both.right k)
        (fun e => Eq.subst (motive := fun k => Eq (test k) Bool.true) e.symm both.left)) n

private theorem greatest_by {p q d t w n : Nat} {observed : Nat → Nat} {tick : Nat}
    {left right : List Nat} (hp : Nat.lt Nat.zero p) (hq : Nat.lt Nat.zero q)
      (hd : Nat.lt Nat.zero d)
    (rate : Nat.le d t) (pDiv : Arithmetic.Dvd d p) (qDiv : Arithmetic.Dvd d q)
    (window : Eq ((p.add q).sub (Nat.gcd p q)) w)
    (path : WeightedWalk (RateLimitedEdge p q hp hq observed (fixedRateSlack d t)
      (fixedRateSlack d t)) (rightAt p q hq tick) n (leftAt p q hp tick))
    (backL : Eq (orbit (twoRings p q) Nat.zero p) Nat.zero)
    (backR : Eq (orbit (twoRings p q) p q) p)
    (sumL : Eq (clockPrefixCharge (twoRings p q) (listedCharge (left.append right)) Nat.zero p)
      (Int.ofNat ((p.mul t).div d)))
    (sumR : Eq (clockPrefixCharge (twoRings p q) (listedCharge (left.append right)) p q)
      (Int.ofNat ((q.mul t).div d)))
    (within : Eq (allBelow w (fun k => Nat.ble (clockPrefixGap (twoRings p q)
      (listedCharge (left.append right)) Nat.zero p k).natAbs (observed k))) Bool.true)
    (gap : Eq (clockPrefixGap (twoRings p q) (listedCharge (left.append right)) Nat.zero p tick)
      (Int.ofNat n)) : GreatestGapBy p q d t observed tick left right n :=
  have clocks : AdmissibleClocks p q d t observed (twoRings p q) (listedCharge (left.append right))
      Nat.zero p :=
    And.intro (fun _ => Int.ofNat_le.mpr (Nat.succ_le_succ (Nat.zero_le _)))
      (And.intro backL (And.intro backR (And.intro sumL (And.intro sumR (fun k hk =>
        Nat.le_of_ble_eq_true (allBelow_spec w within k
          (Eq.subst (motive := Nat.lt k) window hk)))))))
  And.intro (And.intro
    (fun S step charge l r a =>
      (exists_greatest_gap hp hq hd rate pDiv qDiv observed tick).elim (fun _ h =>
        Int.le_trans (h.left.left S step charge l r a)
          (Int.ofNat_le.mpr (h.right.right n path))))
    (Exists.intro Nat (Exists.intro (twoRings p q) (Exists.intro (listedCharge (left.append right))
      (Exists.intro Nat.zero (Exists.intro p (And.intro clocks gap)))))))
    (And.intro clocks gap)

private theorem down_left {a b d t : Nat} {hp : Nat.lt Nat.zero (d.succ.mul a)}
    {hq : Nat.lt Nat.zero (d.succ.mul b)} {observed : Nat → Nat} (k : Nat) :
    RateLimitedEdge (d.succ.mul a) (d.succ.mul b) hp hq observed (fixedRateSlack d.succ t)
      (fixedRateSlack d.succ t) (leftAt _ _ hp k.succ) (leftAt _ _ hp k)
      (fixedRateSlack d.succ t k) :=
  edge_left _ _ _ _ _ (fixedRateSlack_periodic (Nat.succ_pos d) (Exists.intro a rfl)) k

private theorem down_right_step {a b d t : Nat} {hp : Nat.lt Nat.zero (d.succ.mul a)}
    {hq : Nat.lt Nat.zero (d.succ.mul b)} {observed : Nat → Nat} (k : Nat) :
    RateLimitedEdge (d.succ.mul a) (d.succ.mul b) hp hq observed (fixedRateSlack d.succ t)
      (fixedRateSlack d.succ t) (rightAt _ _ hq k.succ) (rightAt _ _ hq k)
      (fixedRateSlack d.succ t k) :=
  edge_right _ _ _ _ _ (fixedRateSlack_periodic (Nat.succ_pos d) (Exists.intro b rfl)) k

/-! ### Windows -/

private theorem inside {k w p q : Nat} (window : Eq ((p.add q).sub (Nat.gcd p q)) w)
    (h : Eq (Nat.ble k.succ w) Bool.true) : Nat.lt k ((p.add q).sub (Nat.gcd p q)) :=
  Eq.subst (motive := Nat.lt k) window.symm (Nat.le_of_ble_eq_true h)

private theorem window_4_6 : Eq ((Nat.add 4 6).sub (Nat.gcd 4 6)) 8 :=
  congrArg (Nat.sub 10) ((Nat.gcd_succ 3 6).trans ((Nat.gcd_succ 1 4).trans (Nat.gcd_zero_left 2)))

private theorem window_2_3 : Eq ((Nat.add 2 3).sub (Nat.gcd 2 3)) 4 :=
  congrArg (Nat.sub 5) ((Nat.gcd_succ 1 3).trans (Nat.gcd_one_left 2))

private theorem window_3_2 : Eq ((Nat.add 3 2).sub (Nat.gcd 3 2)) 4 :=
  (congrArg (Nat.sub 5) (Nat.gcd_comm 3 2)).trans window_2_3

private theorem window_2_4 : Eq ((Nat.add 2 4).sub (Nat.gcd 2 4)) 4 :=
  congrArg (Nat.sub 6) ((Nat.gcd_succ 1 4).trans (Nat.gcd_zero_left 2))

private theorem window_4_2 : Eq ((Nat.add 4 2).sub (Nat.gcd 4 2)) 4 :=
  (congrArg (Nat.sub 6) (Nat.gcd_comm 4 2)).trans window_2_4

private theorem window_1_3 : Eq ((Nat.add 1 3).sub (Nat.gcd 1 3)) 3 :=
  congrArg (Nat.sub 4) (Nat.gcd_one_left 3)

private theorem window_3_1 : Eq ((Nat.add 3 1).sub (Nat.gcd 3 1)) 3 :=
  (congrArg (Nat.sub 4) (Nat.gcd_comm 3 1)).trans window_1_3

/-! ### The examples -/

/-- Periods 4 and 6, mean 5, gaps of at most 2 in the window. The gap at step 11 is at most 6. -/
theorem greatest_gap_periods_4_6_mean_5 :
    GreatestGapBy 4 6 1 5 (fun _ => 2) 11 (row4 5 5 9 1) (row6 7 3 7 3 3 7) 6 :=
  greatest_by (Nat.succ_pos 3) (Nat.succ_pos 5) (Nat.succ_pos 0) (Nat.le_of_ble_eq_true rfl)
    (Exists.intro 4 rfl) (Exists.intro 6 rfl) window_4_6
    (((WeightedWalk.single (edge_backward _ _ _ _ _ (k := 5) (inside window_4_6 rfl))).snoc
      (edge_forward _ _ _ _ _ (k := 1) (inside window_4_6 rfl))).snoc
      (edge_backward _ _ _ _ _ (k := 7) (inside window_4_6 rfl)))
    rfl rfl rfl rfl rfl rfl

/-- Periods 2 and 3, mean 5, gaps of at most 2 in the window. The gap at step 4 is at most 4. -/
theorem greatest_gap_periods_2_3_mean_5 :
    GreatestGapBy 2 3 1 5 (fun _ => 2) 4 (row2 3 7) (row3 1 9 5) 4 :=
  greatest_by (Nat.succ_pos 1) (Nat.succ_pos 2) (Nat.succ_pos 0) (Nat.le_of_ble_eq_true rfl)
    (Exists.intro 2 rfl) (Exists.intro 3 rfl) window_2_3
    (((WeightedWalk.single (edge_backward _ _ _ _ _ (k := 1) (inside window_2_3 rfl))).snoc
      (edge_forward _ _ _ _ _ (k := 3) (inside window_2_3 rfl))).snoc
      (edge_back _ _ _ _ _))
    rfl rfl rfl rfl rfl rfl

/-- The other direction for the same periods, mean and gaps. At step 4 the clock with period 3 is
at most 4 ahead of the one with period 2. -/
theorem greatest_gap_periods_3_2_mean_5 :
    GreatestGapBy 3 2 1 5 (fun _ => 2) 4 (row3 9 1 5) (row2 7 3) 4 :=
  greatest_by (Nat.succ_pos 2) (Nat.succ_pos 1) (Nat.succ_pos 0) (Nat.le_of_ble_eq_true rfl)
    (Exists.intro 3 rfl) (Exists.intro 2 rfl) window_3_2
    (((WeightedWalk.single (edge_back _ _ _ _ _)).snoc
      (edge_forward _ _ _ _ _ (k := 3) (inside window_3_2 rfl))).snoc
      (edge_backward _ _ _ _ _ (k := 1) (inside window_3_2 rfl)))
    rfl rfl rfl rfl rfl rfl

/-- Periods 1 and 3, mean 2, a gap of at most 1 at step 2; the bound 9 at the steps 0 and 1 excludes
nothing at this mean. At step 1 the two directions have the greatest gaps 1 and 2. -/
theorem greatest_gap_periods_1_3_mean_2 :
    And (GreatestGapBy 1 3 1 2 (entry (row3 9 9 1)) 1 (row1 2) (row3 1 2 3) 1)
    (GreatestGapBy 3 1 1 2 (entry (row3 9 9 1)) 1 (row3 4 1 1) (row1 2) 2) :=
  And.intro (greatest_by (Nat.succ_pos 0) (Nat.succ_pos 2) (Nat.succ_pos 0)
    (Nat.le_of_ble_eq_true rfl)
    (Exists.intro 1 rfl) (Exists.intro 3 rfl) window_1_3
    ((WeightedWalk.single (down_right_step (a := 1) (b := 3) (d := 0) 0)).snoc
      (edge_back _ _ _ _ _))
    rfl rfl rfl rfl rfl rfl)
    (greatest_by (Nat.succ_pos 2) (Nat.succ_pos 0) (Nat.succ_pos 0) (Nat.le_of_ble_eq_true rfl)
    (Exists.intro 3 rfl) (Exists.intro 1 rfl) window_3_1
    ((WeightedWalk.single (edge_backward _ _ _ _ _ (k := 2) (inside window_3_1 rfl))).snoc
      (down_left (a := 3) (b := 1) (d := 0) 1))
    rfl rfl rfl rfl rfl rfl)

/-- Periods 4 and 6, gaps of at most 5 at the steps 3 and 7 and equality at the other steps of the
window. The greatest gap at step 7 is 4 for the mean 3 and 5 for the mean 7/2. -/
theorem greatest_gap_periods_4_6_step_7 :
    And (GreatestGapBy 4 6 2 6 (entry ((row4 0 0 0 5).append (row4 0 0 0 5))) 7
      (row4 1 5 5 1) (row6 1 5 5 1 1 5) 4)
    (GreatestGapBy 4 6 2 7 (entry ((row4 0 0 0 5).append (row4 0 0 0 5))) 7
      (row4 1 6 6 1) (row6 1 6 6 1 1 6) 5) :=
  And.intro (greatest_by (Nat.succ_pos 3) (Nat.succ_pos 5) (Nat.succ_pos 1)
    (Nat.le_of_ble_eq_true rfl)
    (Exists.intro 2 rfl) (Exists.intro 3 rfl) window_4_6
    (((WeightedWalk.single (down_right_step (a := 2) (b := 3) (d := 1) 0)).snoc
      (edge_back _ _ _ _ _)).snoc
      (down_left (a := 2) (b := 3) (d := 1) 3))
    rfl rfl rfl rfl rfl rfl)
    (greatest_by (Nat.succ_pos 3) (Nat.succ_pos 5) (Nat.succ_pos 1) (Nat.le_of_ble_eq_true rfl)
    (Exists.intro 2 rfl) (Exists.intro 3 rfl) window_4_6
    (WeightedWalk.single (edge_backward _ _ _ _ _ (k := 7) (inside window_4_6 rfl)))
    rfl rfl rfl rfl rfl rfl)

/-- Periods 2 and 3, gaps of at most 5 in the window. The greatest gap at step 5 is 0 for the
mean 1 and 3 for the mean 2. -/
theorem greatest_gap_periods_2_3_step_5 :
    And (GreatestGapBy 2 3 1 1 (fun _ => 5) 5 (row2 1 1) (row3 1 1 1) 0)
    (GreatestGapBy 2 3 1 2 (fun _ => 5) 5 (row2 3 1) (row3 1 1 4) 3) :=
  And.intro (greatest_by (Nat.succ_pos 1) (Nat.succ_pos 2) (Nat.succ_pos 0)
    (Nat.le_of_ble_eq_true rfl)
    (Exists.intro 2 rfl) (Exists.intro 3 rfl) window_2_3
    ((((WeightedWalk.single (down_right_step (a := 2) (b := 3) (d := 0) 1)).snoc
      (down_right_step (a := 2) (b := 3) (d := 0) 0)).snoc
      (edge_back _ _ _ _ _)).snoc
      (down_left (a := 2) (b := 3) (d := 0) 1))
    rfl rfl rfl rfl rfl rfl)
    (greatest_by (Nat.succ_pos 1) (Nat.succ_pos 2) (Nat.succ_pos 0) (Nat.le_of_ble_eq_true rfl)
    (Exists.intro 2 rfl) (Exists.intro 3 rfl) window_2_3
    ((((WeightedWalk.single (down_right_step (a := 2) (b := 3) (d := 0) 1)).snoc
      (down_right_step (a := 2) (b := 3) (d := 0) 0)).snoc
      (edge_back _ _ _ _ _)).snoc
      (down_left (a := 2) (b := 3) (d := 0) 1))
    rfl rfl rfl rfl rfl rfl)

/-- Periods 2 and 4, gaps of at most 0, 2, 1, 1 at the steps 0 to 3. At step 1 the greatest value of
the first clock minus the second is 1 for the mean 3/2 and 2 for the mean 2. -/
theorem greatest_gap_periods_2_4_step_1 :
    And (GreatestGapBy 2 4 2 3 (entry (row4 0 2 1 1)) 1 (row2 2 1) (row4 1 2 1 2) 1)
    (GreatestGapBy 2 4 2 4 (entry (row4 0 2 1 1)) 1 (row2 3 1) (row4 1 2 3 2) 2) :=
  And.intro (greatest_by (Nat.succ_pos 1) (Nat.succ_pos 3) (Nat.succ_pos 1)
    (Nat.le_of_ble_eq_true rfl)
    (Exists.intro 1 rfl) (Exists.intro 2 rfl) window_2_4
    (((WeightedWalk.single (down_right_step (a := 1) (b := 2) (d := 1) 0)).snoc
      (edge_back _ _ _ _ _)).snoc
      (down_left (a := 1) (b := 2) (d := 1) 1))
    rfl rfl rfl rfl rfl rfl)
    (greatest_by (Nat.succ_pos 1) (Nat.succ_pos 3) (Nat.succ_pos 1) (Nat.le_of_ble_eq_true rfl)
    (Exists.intro 1 rfl) (Exists.intro 2 rfl) window_2_4
    (WeightedWalk.single (edge_backward _ _ _ _ _ (k := 1) (inside window_2_4 rfl)))
    rfl rfl rfl rfl rfl rfl)

/-- The other direction for the same periods and gaps. At step 1 the greatest value of the clock
with period 4 minus the one with period 2 is 0 for the mean 1 and 2 for the mean 3/2. -/
theorem greatest_gap_periods_4_2_step_1 :
    And (GreatestGapBy 4 2 2 2 (entry (row4 0 2 1 1)) 1 (row4 1 1 1 1) (row2 1 1) 0)
    (GreatestGapBy 4 2 2 3 (entry (row4 0 2 1 1)) 1 (row4 3 1 1 1) (row2 1 2) 2) :=
  And.intro (greatest_by (Nat.succ_pos 3) (Nat.succ_pos 1) (Nat.succ_pos 1)
    (Nat.le_of_ble_eq_true rfl)
    (Exists.intro 2 rfl) (Exists.intro 1 rfl) window_4_2
    (((((WeightedWalk.single (down_right_step (a := 2) (b := 1) (d := 1) 0)).snoc
      (edge_back _ _ _ _ _)).snoc
      (down_left (a := 2) (b := 1) (d := 1) 3)).snoc
      (down_left (a := 2) (b := 1) (d := 1) 2)).snoc
      (down_left (a := 2) (b := 1) (d := 1) 1))
    rfl rfl rfl rfl rfl rfl)
    (greatest_by (Nat.succ_pos 3) (Nat.succ_pos 1) (Nat.succ_pos 1) (Nat.le_of_ble_eq_true rfl)
    (Exists.intro 2 rfl) (Exists.intro 1 rfl) window_4_2
    (WeightedWalk.single (edge_backward _ _ _ _ _ (k := 1) (inside window_4_2 rfl)))
    rfl rfl rfl rfl rfl rfl)

end Omega.Computability.ArchivePeriod
