/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import all OmegaInit.Data.Nat.Lemmas
public import OmegaMath.Matrix.LagrangeSchur.ElementaryCoefficientLeading
public import OmegaMath.Algebra.BigOperators.RangeRing

/-!
Omega original.

Finite weighted moment recurrence for the ascending root coefficients.
Nodes and weights are the u and v coordinates of the existing CoordinatePair.
All sums and the root list use existing folds. Repeated nodes, zero weights,
empty sequences, and arbitrary natural shifts are allowed.
No polynomial, degree, subset, Finset, or new carrier is introduced.
-/

noncomputable section
@[expose] public section

namespace Omega.LagrangeSchur.ElementaryMomentRecurrence

open Polynomial
open ElementaryCoefficientTerms

variable {A : Type}

/-- The root positions are exactly the node positions of the weighted rows. -/
abbrev roots (xs : Sequence (CoordinatePair A)) : Sequence A :=
  Sequence.map (fun p => p.u) xs

/-- Mapping the node coordinate leaves the existing natural position count unchanged. -/
theorem roots_count (xs : Sequence (CoordinatePair A)) :
    Eq (Sequence.sum Nat.zero Nat.add (fun _ : A => Nat.zero.succ) (roots xs))
      (Sequence.sum Nat.zero Nat.add (fun _ : CoordinatePair A => Nat.zero.succ) xs) :=
  Sequence.sum_map_eq Nat.zero Nat.add (fun p : CoordinatePair A => p.u)
    (fun _ : A => Nat.zero.succ) xs

private theorem all_map_pullback {α β : Type} (f : α → β) (p : β → Prop)
    (xs : Sequence α) :
    Sequence.All p (Sequence.map f xs) → Sequence.All (fun x => p (f x)) xs :=
  Sequence.rec (motive := fun xs =>
    Sequence.All p (Sequence.map f xs) → Sequence.All (fun x => p (f x)) xs)
    (fun _ => True.intro)
    (fun _ _ ih hx => And.intro hx.left (ih hx.right)) xs

variable {relation : A → A → Prop} (r : CommRingOps A relation)

/-- The moment of the actual weighted rows, using the existing Sequence sum. -/
def moment (xs : Sequence (CoordinatePair A)) (j : Nat) : A :=
  Sequence.sum r.zero r.add (fun p => r.mul p.v (r.powNat p.u j)) xs

private abbrev evalAt (xs : Sequence (CoordinatePair A)) (t : A) : A :=
  sumRange r.zero r.add
    (fun j => r.mul (coefficient r (roots xs) j) (r.powNat t j))
    (Sequence.sum Nat.zero Nat.add (fun _ : A => Nat.zero.succ) (roots xs)).succ

variable (law : r.Laws)
include law

private theorem sequence_sum_zero {α : Type} (xs : Sequence α) :
    r.eqv (Sequence.sum r.zero r.add (fun _ : α => r.zero) xs) r.zero :=
  Sequence.rec (motive := fun xs =>
    r.eqv (Sequence.sum r.zero r.add (fun _ : α => r.zero) xs) r.zero)
    (law.refl r.zero)
    (fun _ _ ih => law.trans (law.add_congr (law.refl r.zero) ih)
      (law.add_zero r.zero)) xs

/-- Exchange an ordered natural range sum with the existing finite Sequence sum. -/
theorem range_sequence_sum {α : Type} (f : Nat → α → A) (xs : Sequence α) (n : Nat) :
    r.eqv
      (sumRange r.zero r.add (fun j => Sequence.sum r.zero r.add (f j) xs) n)
      (Sequence.sum r.zero r.add
        (fun x => sumRange r.zero r.add (fun j => f j x) n) xs) :=
  Nat.rec (motive := fun n =>
    r.eqv
      (sumRange r.zero r.add (fun j => Sequence.sum r.zero r.add (f j) xs) n)
      (Sequence.sum r.zero r.add
        (fun x => sumRange r.zero r.add (fun j => f j x) n) xs))
    (law.symm (sequence_sum_zero r law xs))
    (fun n ih =>
      law.trans (law.add_congr ih (law.refl (Sequence.sum r.zero r.add (f n) xs)))
        (law.symm (Sequence.sum_add r law
          (fun x => sumRange r.zero r.add (fun j => f j x) n) (f n) xs))) n

private theorem sequence_sum_mul_left {α : Type} (a : A) (f : α → A) (xs : Sequence α) :
    r.eqv (Sequence.sum r.zero r.add (fun x => r.mul a (f x)) xs)
      (r.mul a (Sequence.sum r.zero r.add f xs)) :=
  law.trans
    (Sequence.sum_congr r law (fun x => r.mul a (f x)) (fun x => r.mul (f x) a) xs
      (Sequence.all_of_forall _ (fun x => law.mul_comm a (f x)) xs))
    (law.trans (Sequence.sum_mul_right r law f a xs)
      (law.mul_comm (Sequence.sum r.zero r.add f xs) a))

private theorem range_sum_mul_left (a : A) (f : Nat → A) (n : Nat) :
    r.eqv (sumRange r.zero r.add (fun j => r.mul a (f j)) n)
      (r.mul a (sumRange r.zero r.add f n)) :=
  law.trans
    (RangeRing.sum_congr r law (fun j => r.mul a (f j)) (fun j => r.mul (f j) a)
      (fun j => law.mul_comm a (f j)) n)
    (law.trans (RangeRing.sum_mul_right r law f a n)
      (law.mul_comm (sumRange r.zero r.add f n) a))

private theorem swap_factors (x y z : A) :
    r.eqv (r.mul x (r.mul y z)) (r.mul y (r.mul x z)) :=
  let vars := Variables.cons x (.cons y (.cons z (Variables.nil r)))
  prove r law vars (.mul e0 (.mul e1 e2)) (.mul e1 (.mul e0 e2)) rfl

private theorem pow_add (x : A) (s j : Nat) :
    r.eqv (r.powNat x (s.add j)) (r.mul (r.powNat x s) (r.powNat x j)) :=
  Nat.rec (motive := fun j =>
    r.eqv (r.powNat x (s.add j)) (r.mul (r.powNat x s) (r.powNat x j)))
    (Eq.subst (motive := fun index =>
       r.eqv (r.powNat x index) (r.mul (r.powNat x s) r.one))
       (Nat.add_zero s).symm (law.symm (law.mul_one (r.powNat x s))))
    (fun j ih =>
      Eq.subst (motive := fun index =>
        r.eqv (r.powNat x index) (r.mul (r.powNat x s) (r.powNat x j.succ)))
        (Nat.add_succ s j).symm
        (law.trans (law.mul_congr (law.refl x) ih)
          (swap_factors r law x (r.powNat x s) (r.powNat x j)))) j

private theorem shifted_term (a v x y : A) :
    r.eqv (r.mul a (r.mul v (r.mul x y))) (r.mul (r.mul v x) (r.mul a y)) :=
  let vars := Variables.cons a (.cons v (.cons x (.cons y (Variables.nil r))))
  prove r law vars (.mul e0 (.mul e1 (.mul e2 e3)))
    (.mul (.mul e1 e2) (.mul e0 e3)) rfl

/-- The complete coefficient combination of every shifted moment vanishes.
The proof exchanges only two finite folds and evaluates the coefficient sum at each node. -/
theorem shifted_full_sum_zero (xs : Sequence (CoordinatePair A)) (s : Nat) :
    let m := Sequence.sum Nat.zero Nat.add (fun _ : A => Nat.zero.succ) (roots xs)
    r.eqv
      (sumRange r.zero r.add
        (fun j => r.mul (coefficient r (roots xs) j) (moment r xs (s.add j))) m.succ)
      r.zero :=
  let m := Sequence.sum Nat.zero Nat.add (fun _ : A => Nat.zero.succ) (roots xs)
  let a := fun j => coefficient r (roots xs) j
  let f := fun j (p : CoordinatePair A) => r.mul (a j) (r.mul p.v (r.powNat p.u (s.add j)))
  have zeros : Sequence.All (fun p : CoordinatePair A => r.eqv (evalAt r xs p.u) r.zero) xs :=
    all_map_pullback (fun p : CoordinatePair A => p.u)
      (fun t => r.eqv (evalAt r xs t) r.zero) xs
      (ElementaryCoefficientEvaluation.all_roots_vanish r law (roots xs))
  have rowFactor (p : CoordinatePair A) :
      r.eqv (sumRange r.zero r.add (fun j => f j p) m.succ)
        (r.mul (r.mul p.v (r.powNat p.u s)) (evalAt r xs p.u)) :=
    law.trans
      (RangeRing.sum_congr r law _ _
        (fun j => law.trans
          (law.mul_congr (law.refl (a j))
            (law.mul_congr (law.refl p.v) (pow_add r law p.u s j)))
          (shifted_term r law (a j) p.v (r.powNat p.u s) (r.powNat p.u j))) m.succ)
      (range_sum_mul_left r law (r.mul p.v (r.powNat p.u s))
        (fun j => r.mul (a j) (r.powNat p.u j)) m.succ)
  have rowZeros : Sequence.All
      (fun p : CoordinatePair A =>
        r.eqv (sumRange r.zero r.add (fun j => f j p) m.succ) r.zero) xs :=
    Sequence.all_imp (fun p : CoordinatePair A => r.eqv (evalAt r xs p.u) r.zero)
      (fun p : CoordinatePair A =>
        r.eqv (sumRange r.zero r.add (fun j => f j p) m.succ) r.zero)
      (fun p hp => law.trans (rowFactor p)
        (law.trans (law.mul_congr (law.refl (r.mul p.v (r.powNat p.u s))) hp)
          (law.mul_zero (r.mul p.v (r.powNat p.u s))))) xs zeros
  have sumZero : r.eqv
      (Sequence.sum r.zero r.add
        (fun p => sumRange r.zero r.add (fun j => f j p) m.succ) xs) r.zero :=
    law.trans (Sequence.sum_congr r law _ (fun _ => r.zero) xs rowZeros)
      (sequence_sum_zero r law xs)
  law.trans
    (RangeRing.sum_congr r law _ _
      (fun j => law.symm (sequence_sum_mul_left r law (a j)
        (fun p : CoordinatePair A => r.mul p.v (r.powNat p.u (s.add j))) xs)) m.succ)
    (law.trans (range_sequence_sum r law f xs m.succ) sumZero)

/-- For every natural shift, the leading moment is determined by the lower moments.
The leading coefficient is the existing coefficient_top_one, not a hypothesis. -/
theorem moment_recurrence_shift (xs : Sequence (CoordinatePair A)) (s : Nat) :
    let m := Sequence.sum Nat.zero Nat.add (fun _ : A => Nat.zero.succ) (roots xs)
    r.eqv
      (r.add (moment r xs (s.add m))
        (sumRange r.zero r.add
          (fun j => r.mul (coefficient r (roots xs) j) (moment r xs (s.add j))) m))
      r.zero :=
  let m := Sequence.sum Nat.zero Nat.add (fun _ : A => Nat.zero.succ) (roots xs)
  let lower := sumRange r.zero r.add
    (fun j => r.mul (coefficient r (roots xs) j) (moment r xs (s.add j))) m
  let top := moment r xs (s.add m)
  have normalize :
      r.eqv
        (sumRange r.zero r.add
          (fun j => r.mul (coefficient r (roots xs) j) (moment r xs (s.add j))) m.succ)
        (r.add lower top) :=
    law.add_congr (law.refl lower)
      (law.trans
        (law.mul_congr (ElementaryCoefficientLeading.coefficient_top_one r law (roots xs))
          (law.refl top))
        (law.one_mul top))
  law.trans (law.add_comm top lower)
    (law.trans (law.symm normalize) (shifted_full_sum_zero r law xs s))

/-- The zero-shift form M_m + sum_{j<m} a_j M_j = 0, including the empty row list. -/
theorem moment_recurrence (xs : Sequence (CoordinatePair A)) :
    let m := Sequence.sum Nat.zero Nat.add (fun _ : A => Nat.zero.succ) (roots xs)
    r.eqv
      (r.add (moment r xs m)
        (sumRange r.zero r.add
          (fun j => r.mul (coefficient r (roots xs) j) (moment r xs j)) m))
      r.zero :=
  let m := Sequence.sum Nat.zero Nat.add (fun _ : A => Nat.zero.succ) (roots xs)
  have reindex (j : Nat) : r.eqv (moment r xs j) (moment r xs (Nat.zero.add j)) :=
    Eq.subst (motive := fun index => r.eqv (moment r xs j) (moment r xs index))
      (Nat.zero_add j).symm (law.refl (moment r xs j))
  law.trans
    (law.add_congr (reindex m)
      (RangeRing.sum_congr r law _ _
        (fun j => law.mul_congr (law.refl (coefficient r (roots xs) j)) (reindex j)) m))
    (moment_recurrence_shift r law xs Nat.zero)

end Omega.LagrangeSchur.ElementaryMomentRecurrence
