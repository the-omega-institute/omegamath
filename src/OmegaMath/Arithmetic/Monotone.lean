/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaInit.Data.Nat.MinMax
public import OmegaMath.Data.Nat

/-!
Omega original.

Functions on natural numbers that never decrease, and the running maximum of a function.
-/

noncomputable section

@[expose] public section

namespace Omega.Arithmetic

/-- A later argument has at least the same value. -/
def Monotone (f : Nat → Nat) : Prop := ∀ k m, Nat.le k m → Nat.le (f k) (f m)

/-- A function that never decreases in one step is monotone. -/
theorem monotone_of_step {f : Nat → Nat} (h : ∀ k, Nat.le (f k) (f k.succ)) : Monotone f :=
  fun k _ l => Nat.le.rec (motive := fun m _ => Nat.le (f k) (f m)) (Nat.le_refl _)
    (fun {m} _ ih => Nat.le_trans ih (h m)) l

/-- The greatest of the values `f 0, …, f k`. -/
def runningMax (f : Nat → Nat) (k : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (f Nat.zero) (fun j m => Nat.max m (f j.succ)) k

/-- The running maximum never decreases. -/
theorem runningMax_monotone (f : Nat → Nat) : Monotone (runningMax f) :=
  monotone_of_step (fun _ => Nat.le_max_left _ _)

/-- Every value is at most the running maximum. -/
theorem le_runningMax (f : Nat → Nat) (k : Nat) : Nat.le (f k) (runningMax f k) :=
  Nat.rec (motive := fun k => Nat.le (f k) (runningMax f k)) (Nat.le_refl _)
    (fun _ _ => Nat.le_max_right _ _) k

end Omega.Arithmetic
