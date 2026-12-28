/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module
public import Init.Data.Nat.PowMod

namespace OmegaChecks.InitPort.Alternatives.Nat

public theorem powMod_def (b e m : Nat) : b.powMod e m = b ^ e % m := by
  fun_induction Nat.powMod b e m with
  | case1 b => rw [Nat.pow_zero]
  | case2 b e hne r hodd ih =>
    subst r
    have odd := Nat.div_add_mod e 2
    rw [hodd] at odd
    rw [ih, ← Nat.pow_mod, ← Nat.pow_two, ← Nat.pow_mul, Nat.mod_mul_mod,
      ← Nat.pow_succ, Nat.succ_eq_add_one, odd]
  | case3 b e hne r heven ih =>
    subst r
    have even := Nat.div_add_mod e 2
    rw [(Nat.mod_two_eq_zero_or_one e).resolve_right heven, Nat.add_zero] at even
    rw [ih, ← Nat.pow_mod, ← Nat.pow_two, ← Nat.pow_mul, even]

end OmegaChecks.InitPort.Alternatives.Nat
