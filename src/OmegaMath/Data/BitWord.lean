/-
vp-vnp: a Lean 4 formalization of "VP != VNP over every field"
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
Adapted from https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Nc/Uni/Bin.lean
Changes include the namespace, imports and proofs for Lean Init.
-/
module
prelude

public import Init
public import OmegaMath.Data.FixedWord
import OmegaBuild.Commands

compile_only_with_mathlib

/-! Omega original.

Big-endian fixed-width encoding, inversion and the last zero of a non-maximal word.
-/

set_option autoImplicit false

@[expose] public section

namespace Omega.BitWord

/-- The value of a word of bits. -/
def bv : List Bool → Nat
  | [] => 0
  | b :: w => (if b then 2 ^ w.length else 0) + bv w

/-- The strict fixed-width word keeps the head as the highest bit. -/
theorem bv_eq_value (w : List Bool) : bv w = FixedWord.value (FixedWord.ofList w) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [bv, ih]
    change _ = FixedWord.value (FixedWord.ofList w) +
      (2 ^ w.length) * FixedWord.bitValue b
    cases b
    · exact Nat.zero_add _
    · change 2 ^ w.length + _ = _ + 2 ^ w.length * 1
      rw [Nat.mul_one, Nat.add_comm]

theorem bv_lt (w : List Bool) : bv w < 2 ^ w.length := by
  rw [bv_eq_value]
  exact FixedWord.value_lt _

theorem bv_inj {w w' : List Bool} (h : w.length = w'.length) (e : bv w = bv w') : w = w' :=
  FixedWord.list_injective h ((bv_eq_value w).symm.trans (e.trans (bv_eq_value w')))

/-- The word of L bits of a number. -/
def bin : Nat → Nat → List Bool
  | 0, _ => []
  | L + 1, n => decide (2 ^ L ≤ n) :: bin L (if 2 ^ L ≤ n then n - 2 ^ L else n)

theorem length_bin (L n : Nat) : (bin L n).length = L := by
  induction L generalizing n with
  | zero => rfl
  | succ L ih => rw [bin, List.length_cons, ih]

theorem bv_bin {L n : Nat} (h : n < 2 ^ L) : bv (bin L n) = n := by
  induction L generalizing n with
  | zero =>
    simp at h
    simp [bin, bv, h]
  | succ L ih =>
    rw [bin, bv, length_bin]
    rw [Nat.pow_succ] at h
    by_cases hn : 2 ^ L ≤ n
    · simp only [hn, decide_true, ite_true]
      rw [ih (by omega)]
      omega
    · simp only [hn, decide_false, Bool.false_eq_true, ite_false]
      rw [ih (by omega)]
      omega

theorem bin_bv (w : List Bool) : bin w.length (bv w) = w :=
  bv_inj (length_bin _ _) (bv_bin (bv_lt w))

/-- Encoding the value at the original width recovers all bits, including leading zeros. -/
theorem bin_value {m : Nat} (x : FixedWord m) : bin m (FixedWord.value x) = FixedWord.toList x := by
  refine bv_inj ((length_bin ..).trans (FixedWord.length_toList x).symm) ?_
  rw [bv_bin (FixedWord.value_lt x), bv_eq_value, FixedWord.value_ofList_toList]

theorem bv_append (u v : List Bool) : bv (u ++ v) = bv u * 2 ^ v.length + bv v := by
  induction u with
  | nil => simp [bv]
  | cons b u ih =>
    rw [List.cons_append, bv, bv, ih, List.length_append, Nat.pow_add]
    cases b <;> simp [Nat.add_mul, Nat.add_assoc]

theorem bv_false (k : Nat) : bv (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, bv, ih]

theorem bv_true (k : Nat) : bv (List.replicate k true) + 1 = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, bv, List.length_replicate, ite_eq_left rfl, Nat.pow_succ]
    omega

/-- The successor of a word. -/
theorem bv_succ (u : List Bool) (k : Nat) :
    bv (u ++ true :: List.replicate k false) = bv (u ++ false :: List.replicate k true) + 1 := by
  have h := bv_true k
  rw [bv_append, bv_append, bv, bv, bv_false]
  simp only [ite_true, Bool.false_eq_true, ite_false, List.length_cons, List.length_replicate]
  omega

/-- A word that has a successor ends with 0 1 ⋯ 1. -/
theorem exists_cut {w : List Bool} (h : bv w + 1 < 2 ^ w.length) :
    ∃ u k, w = u ++ false :: List.replicate k true := by
  generalize he : w.reverse = r
  have hw := congrArg List.reverse he
  simp at hw
  subst w
  clear he
  induction r with
  | nil => simp [bv] at h
  | cons b w ih =>
    rw [List.reverse_cons] at h ⊢
    cases b
    · exact ⟨w.reverse, 0, rfl⟩
    · rw [bv_append, List.length_append, Nat.pow_add] at h
      simp only [bv, List.length_nil, List.length_singleton, Nat.pow_zero, Nat.pow_one, ite_true] at h
      obtain ⟨u, k, he⟩ := ih (by omega)
      refine ⟨u, k + 1, ?_⟩
      rw [he, List.replicate_succ', List.append_assoc]
      rfl

theorem cut_unique {u u' : List Bool} {k k' : Nat}
    (h : u ++ false :: List.replicate k true = u' ++ false :: List.replicate k' true) : u = u' ∧ k = k' := by
  have h1 := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_cons, List.reverse_replicate, List.append_assoc,
    List.singleton_append] at h1
  have key : ∀ (k k' : Nat) (a b : List Bool), List.replicate k true ++ false :: a = List.replicate k' true ++ false :: b →
      k = k' ∧ a = b := by
    intro k
    induction k with
    | zero =>
      intro k' a b e
      cases k' with
      | zero => simpa using e
      | succ k' => simp [List.replicate_succ] at e
    | succ k ih =>
      intro k' a b e
      cases k' with
      | zero => simp [List.replicate_succ] at e
      | succ k' =>
        simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at e
        obtain ⟨h2, h3⟩ := ih k' a b e
        exact ⟨by rw [h2], h3⟩
  obtain ⟨h2, h3⟩ := key k k' _ _ h1
  exact ⟨by simpa using congrArg List.reverse h3, h2⟩

end Omega.BitWord
