/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import OmegaMathlib
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Order.RelClasses
meta import Lean

/-! Compare the published OmegaMathlib definitions with the pinned Mathlib. -/

run_cmd do
  let env ← Lean.getEnv
  for name in [`Omega.Nat.fib, `Omega.Nat.choose, `Omega.Nat.Prime, `Omega.Function.Bijective,
      `Omega.Function.cantor_surjective] do
    unless env.contains name do
      throwError "missing production declaration {name}; use the root build artifacts"

namespace OmegaChecks.ProductCorrespondence

example : Omega.Nat = Nat := rfl

theorem fib_eq (n : Nat) : Omega.Nat.fib n = Nat.fib n :=
  Nat.twoStepInduction
    (Omega.Nat.fib_zero.trans Nat.fib_zero.symm)
    (Omega.Nat.fib_one.trans Nat.fib_one.symm)
    (fun n current next => by
      rw [Omega.Nat.fib_add_two, Nat.fib_add_two, current, next]
      rfl)
    n

theorem choose_eq (n k : Nat) : Omega.Nat.choose n k = Nat.choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rw [Omega.Nat.choose_zero_right, Nat.choose_zero_right]
    | succ k => rw [Omega.Nat.choose_zero_succ, Nat.choose_zero_succ]
  | succ n ih =>
    cases k with
    | zero => rw [Omega.Nat.choose_zero_right, Nat.choose_zero_right]
    | succ k =>
      rw [Omega.Nat.choose_succ_succ, Nat.choose_succ_succ, ih k, ih k.succ]
      rfl

theorem prime_iff (p : Nat) : Omega.Nat.Prime p ↔ Nat.Prime p :=
  Omega.Nat.prime_def.trans Nat.prime_def.symm

theorem bijective_iff {α : Sort u} {β : Sort v} (f : α → β) :
    Omega.Function.Bijective f ↔ Function.Bijective f :=
  Iff.rfl

example {α : Type u} (f : α → Set α) :
    Omega.Function.cantor_surjective f = Function.cantor_surjective f := rfl

example {α : Sort u} (r : α → α → Prop) : Omega.WellFounded r = WellFounded r := rfl

end OmegaChecks.ProductCorrespondence
