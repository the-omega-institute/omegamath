/-
Copyright (c) 2016 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Jeremy Avigad, Mario Carneiro
-/
module
public import Init.Data.Nat.Sqrt.Lemmas
import all Init.Data.Nat.Sqrt.Basic

namespace OmegaChecks.InitPort.Alternatives.Nat

private theorem four_mul_le_sum_sq : (a b : Nat) → 4 * a * b ≤ (a + b) * (a + b)
  | 0, b => by rw [Nat.mul_zero, Nat.zero_mul]; exact Nat.zero_le _
  | a + 1, 0 => by rw [Nat.mul_zero]; exact Nat.zero_le _
  | a + 1, b + 1 => by
    have h := Nat.add_le_add_right (four_mul_le_sum_sq a b) 4
    simp only [Nat.mul_add, Nat.add_mul, show (4 : Nat) = 1 + 1 + 1 + 1 from rfl,
      Nat.one_mul, Nat.mul_one, Nat.add_assoc, Nat.add_left_comm] at h ⊢
    repeat' apply Nat.add_le_add_left
    exact h

private theorem next_upper (n g : Nat) (pos : 0 < g) :
    n < ((g + n / g) / 2 + 1) * ((g + n / g) / 2 + 1) := by
  let q := n / g
  let bound := (g + q) / 2 + 1
  have total : g + (q + 1) ≤ 2 * bound := Nat.lt_mul_div_succ (g + q) Nat.zero_lt_two
  have am := four_mul_le_sum_sq g (q + 1)
  have product : 4 * (g * (q + 1)) ≤ 4 * (bound * bound) := by
    rw [← Nat.mul_assoc]
    exact Nat.le_trans (Nat.le_trans am (Nat.mul_self_le_mul_self total))
      (Nat.le_of_eq (Nat.mul_mul_mul_comm 2 bound 2 bound))
  have upper : 4 * n < 4 * (bound * bound) :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.lt_mul_div_succ n pos) (by decide)) product
  exact Nat.lt_of_mul_lt_mul_left upper

private theorem bounds (n g : Nat) (upper : n < (g + 1) * (g + 1)) :
    _root_.Nat.sqrt.iter n g * _root_.Nat.sqrt.iter n g ≤ n ∧
    n < (_root_.Nat.sqrt.iter n g + 1) * (_root_.Nat.sqrt.iter n g + 1) := by
  induction g using Nat.strongRecOn with
  | ind g ih =>
    let m := (g + n / g) / 2
    match Nat.decLt m g with
    | .isTrue h =>
      rw [_root_.Nat.sqrt.iter.eq_def n g, dite_eq_left h]
      exact ih m h (next_upper n g (Nat.lt_of_le_of_lt (Nat.zero_le m) h))
    | .isFalse h =>
      rw [_root_.Nat.sqrt.iter.eq_def n g, dite_eq_right h]
      have sum := (Nat.le_div_iff_mul_le Nat.zero_lt_two).mp (Nat.le_of_not_lt h)
      rw [Nat.mul_two] at sum
      exact ⟨Nat.mul_le_of_le_div _ _ _ (Nat.le_of_add_le_add_left sum), upper⟩

private theorem initial_upper (n : Nat) :
    n < ((1 <<< (n.log2 / 2 + 1)) + 1) * ((1 <<< (n.log2 / 2 + 1)) + 1) := by
  let k := n.log2 / 2 + 1
  have exp : n.log2 + 1 ≤ k + k := by
    rw [← Nat.two_mul]
    exact Nat.lt_mul_div_succ n.log2 Nat.zero_lt_two
  have pow := Nat.lt_of_lt_of_le (Nat.lt_log2_self (n := n)) (Nat.pow_le_pow_right Nat.zero_lt_two exp)
  rw [Nat.pow_add] at pow
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.lt_of_lt_of_le pow (Nat.mul_self_le_mul_self (Nat.le_succ _))

private theorem sqrt_bounds (n : Nat) :
    n.sqrt * n.sqrt ≤ n ∧ n < (n.sqrt + 1) * (n.sqrt + 1) := by
  cases n with
  | zero => exact ⟨Nat.le_refl _, Nat.zero_lt_one⟩
  | succ n =>
    cases n with
    | zero => exact ⟨Nat.le_refl _, by decide⟩
    | succ n =>
      have h : ¬ n + 2 ≤ 1 := fun le => Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ le)
      change (if n + 2 ≤ 1 then n + 2 else _) * (if n + 2 ≤ 1 then n + 2 else _) ≤ _ ∧
        _ < ((if n + 2 ≤ 1 then n + 2 else _) + 1) * ((if n + 2 ≤ 1 then n + 2 else _) + 1)
      rw [ite_eq_right h]
      exact bounds _ _ (initial_upper _)

public theorem sqrt_le (n : Nat) : n.sqrt * n.sqrt ≤ n := (sqrt_bounds n).left
public theorem lt_succ_sqrt (n : Nat) : n < n.sqrt.succ * n.sqrt.succ := (sqrt_bounds n).right

end OmegaChecks.InitPort.Alternatives.Nat
