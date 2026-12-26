/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Arithmetic.Euclidean.Division
public import OmegaMath.Data.Int
import OmegaInit.Data.Nat.Lemmas

/-! Omega original.

Sequences that repeat with a fixed period from some index on, and bounded
integer sequences with a constant increment.
-/

@[expose] public section

namespace Omega.Arithmetic

open Omega

/-- The sequence repeats with the given period from the index `tail` on. -/
def PeriodicFrom {A : Type u} (f : Nat → A) (tail period : Nat) : Prop :=
  ∀ n, Nat.le tail n → Eq (f (n.add period)) (f n)

variable {A : Type u} {f : Nat → A} {tail period : Nat}

/-- A property that holds at `tail` and passes to successors holds from `tail` on. -/
theorem from_tail {P : Nat → Prop} (first : P tail)
    (next : ∀ n, Nat.le tail n → P n → P n.succ) : ∀ n, Nat.le tail n → P n :=
  fun _ h => Nat.le.rec (motive := fun n _ => P n) first (fun late ih => next _ late ih) h

/-- Any number of periods can be removed. -/
theorem PeriodicFrom.add_mul (h : PeriodicFrom f tail period) {n : Nat} (late : Nat.le tail n)
    (k : Nat) : Eq (f (n.add (period.mul k))) (f n) :=
  Nat.rec (motive := fun k => Eq (f (n.add (period.mul k))) (f n)) rfl
    (fun k ih =>
      have split : Eq (n.add (period.mul k.succ)) ((n.add (period.mul k)).add period) :=
        (Nat.add_assoc n (period.mul k) period).symm
      (congrArg f split).trans ((h _ (Nat.le_trans late (Nat.le_add_right n _))).trans ih)) k

/-- A sequence with a period from the start on depends only on the remainder of the index. -/
theorem PeriodicFrom.mod (h : PeriodicFrom f Nat.zero period) (n : Nat) :
    Eq (f (n.mod period)) (f n) :=
  (h.add_mul (Nat.zero_le (n.mod period)) (n.div period)).symm.trans
    (congrArg f (Nat.mod_add_div n period))

/-- A sequence that depends only on the remainder of the index is periodic. -/
theorem PeriodicFrom.of_mod (h : ∀ n, Eq (f (n.mod period)) (f n)) :
    PeriodicFrom f Nat.zero period :=
  fun n _ => (h (n.add period)).symm.trans
    ((congrArg f (Nat.add_mod_right n period)).trans (h n))

/-- A multiple of a period is a period, from any later index on. -/
theorem PeriodicFrom.multiple (h : PeriodicFrom f tail period) {later joint : Nat}
    (late : Nat.le tail later) (divides : Dvd period joint) : PeriodicFrom f later joint :=
  fun n hn => divides.elim (fun k hk =>
    (congrArg (fun m : Nat => f (n.add m)) hk).trans (h.add_mul (Nat.le_trans late hn) k))

/-- Every value of an eventually periodic sequence occurs, no later, before the end of the
first period. -/
theorem PeriodicFrom.early_value (h : PeriodicFrom f tail period)
    (positive : Nat.lt Nat.zero period) (n : Nat) :
    Exists (fun k => And (Nat.le k n) (And (Nat.lt k (tail.add period)) (Eq (f n) (f k)))) :=
  (le_or_lt tail n).elim
    (fun late =>
      let gap := n.sub tail
      let k := tail.add (gap.mod period)
      have rebuild : Eq (k.add (period.mul (gap.div period))) n :=
        (Nat.add_assoc tail (gap.mod period) _).trans
          ((congrArg tail.add (Nat.mod_add_div gap period)).trans (Nat.add_sub_of_le late))
      Exists.intro k (And.intro
        (Eq.subst (motive := Nat.le k) rebuild (Nat.le_add_right k _))
        (And.intro (add_lt_add_left (Nat.mod_lt gap positive) tail)
          ((congrArg f rebuild.symm).trans (h.add_mul (Nat.le_add_right tail _) _)))))
    (fun early => Exists.intro n (And.intro (Nat.le_refl n)
      (And.intro (Nat.le_trans early (Nat.le_add_right tail period)) rfl)))

private theorem not_positive_increment {g : Nat → Int} {delta low high : Int}
    (step : ∀ k, Eq (g k.succ) ((g k).add delta)) (above : ∀ k, low.le (g k))
    (below : ∀ k, (g k).le high) (positive : Int.lt Int.zero delta) : False :=
  have climbs : ∀ k, (low.add (Int.ofNat k)).le (g k) := fun k =>
    Nat.rec (motive := fun k => (low.add (Int.ofNat k)).le (g k))
      (Eq.subst (motive := fun z : Int => z.le (g Nat.zero)) (Int.add_zero low).symm
        (above Nat.zero))
      (fun k ih => Eq.subst (motive := (low.add (Int.ofNat k.succ)).le) (step k).symm
        (Eq.subst (motive := fun z : Int => z.le ((g k).add delta))
          (Int.add_assoc low (Int.ofNat k) Int.one) (Int.add_le_add ih positive))) k
  let room := (high.sub low).natAbs
  have enough : (Int.ofNat room.succ).le (Int.ofNat room) :=
    Int.le_trans (Int.le_sub_left_of_add_le (Int.le_trans (climbs room.succ) (below room.succ)))
      Int.le_natAbs
  lt_irrefl room (Int.ofNat_le.mp enough)

/-- An integer sequence with a constant increment that stays between two bounds is constant. -/
theorem increment_eq_zero_of_bounded {g : Nat → Int} {delta low high : Int}
    (step : ∀ k, Eq (g k.succ) ((g k).add delta)) (above : ∀ k, low.le (g k))
    (below : ∀ k, (g k).le high) : Eq delta Int.zero :=
  have flip : ∀ {a b : Int}, a.le b → b.neg.le a.neg := fun {a b} h =>
    Eq.subst (motive := Int.NonNeg)
      ((Int.add_comm b a.neg).trans (congrArg a.neg.add (Int.neg_neg b).symm)) h
  (Int.lt_trichotomy delta Int.zero).elim
    (fun negative => False.elim (not_positive_increment (g := fun k => (g k).neg)
      (delta := delta.neg) (fun k => (congrArg Int.neg (step k)).trans Int.neg_add)
      (fun k => flip (below k)) (fun k => flip (above k)) (Int.neg_pos_of_neg negative)))
    (fun rest => rest.elim (fun h => h)
      (fun positive => False.elim (not_positive_increment step above below positive)))

end Omega.Arithmetic
