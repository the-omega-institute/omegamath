/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Arithmetic.EventuallyPeriodic
public import OmegaInit.Data.Nat.Div.Basic
public import OmegaInit.Data.Int.Basic
import OmegaInit.Data.Nat.Dvd
import OmegaInit.Data.Nat.Lemmas

/-! Omega original.

An amount that is charged once in every block of a fixed length.
-/

noncomputable section
@[expose] public section

namespace Omega.Arithmetic
open Omega

/-- The given amount at the last place of every block of length `d` and zero elsewhere. -/
def pulse (amount : Int) (d n : Nat) : Int :=
  Nat.rec (motive := fun _ => Int) amount (fun _ _ => Int.zero) (n.succ.mod d)

/-- The pulse at the last place of a block. -/
theorem pulse_hit (amount : Int) {d n : Nat} (h : Arithmetic.Dvd d n.succ) :
    Eq (pulse amount d n) amount :=
  congrArg (Nat.rec (motive := fun _ => Int) amount (fun _ _ => Int.zero))
    (Nat.dvd_iff_mod_eq_zero.mp h)

/-- The pulse elsewhere. -/
theorem pulse_miss (amount : Int) {d n : Nat} (h : Not (Arithmetic.Dvd d n.succ)) :
    Eq (pulse amount d n) Int.zero :=
  Nat.rec (motive := fun r => Not (Eq r Nat.zero) →
      Eq (Nat.rec (motive := fun _ => Int) amount (fun _ _ => Int.zero) r) Int.zero)
    (fun no => False.elim (no rfl)) (fun _ _ _ => rfl) (n.succ.mod d)
    (fun e => h (Nat.dvd_iff_mod_eq_zero.mpr e))

/-- A multiple of the block length is a period of the pulse. -/
theorem pulse_periodic (amount : Int) {d e : Nat} (h : Arithmetic.Dvd d e) :
    PeriodicFrom (pulse amount d) Nat.zero e :=
  fun n _ => h.elim (fun k hk =>
    congrArg (Nat.rec (motive := fun _ => Int) amount (fun _ _ => Int.zero))
      ((congrArg (fun m : Nat => m.mod d) ((Nat.succ_add n e).symm.trans
        (congrArg n.succ.add hk))).trans (Nat.add_mul_mod_self_left n.succ d k)))

/-- Divisibility can be decided. -/
theorem dvd_or_not (d n : Nat) : Or (Arithmetic.Dvd d n) (Not (Arithmetic.Dvd d n)) :=
  (@Decidable.em _ (Nat.decEq (n.mod d) Nat.zero)).elim
    (fun h => Or.inl (Nat.dvd_iff_mod_eq_zero.mpr h))
    (fun h => Or.inr (fun no => h (Nat.dvd_iff_mod_eq_zero.mp no)))

end Omega.Arithmetic
