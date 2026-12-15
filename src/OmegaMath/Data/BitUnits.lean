/-
vp-vnp: a Lean 4 formalization of "VP != VNP over every field"
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
Adapted from https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Nc/Cut/Units.lean
Changes include the namespace, imports and proofs for Lean Init.
-/
module
prelude

public import Init
import OmegaBuild.Commands

compile_only_with_mathlib

/-! Omega original.

Injectivity of marker-terminated blocks and fixed-width symbol encodings.
-/

set_option autoImplicit false

@[expose] public section

namespace Omega.BitUnits

variable (ub : Nat)

/-- The content of a unit: absent, or `ub` bits. -/
abbrev UW := Option (Fin ub → Bool)

/-- The number of units of a string. -/
def ucount (L : List Bool) : Nat := L.length / ub + 1

/-- The `k`-th unit of a string. -/
def uword (L : List Bool) (k : Nat) : Fin ub → Bool := fun b => (L ++ [true]).getD (k * ub + b) false

/-- All units of a string. -/
def unitsOf (L : List Bool) (k : Nat) : UW ub := if k < ucount ub L then some (uword ub L k) else none

variable {ub}

theorem unitsOf_inj (hub : 0 < ub) {L L' : List Bool} (h : ∀ k, unitsOf ub L k = unitsOf ub L' k) : L = L' := by
  have hc : ucount ub L = ucount ub L' := by
    rcases Nat.lt_trichotomy (ucount ub L) (ucount ub L') with hlt | heq | hlt
    · have := h (ucount ub L)
      simp [unitsOf, hlt] at this
    · exact heq
    · have := h (ucount ub L')
      simp [unitsOf, hlt] at this
  have hp : ∀ i, i < ucount ub L * ub → (L ++ [true]).getD i false = (L' ++ [true]).getD i false := by
    intro i hi
    have hk : i / ub < ucount ub L := (Nat.div_lt_iff_lt_mul hub).2 hi
    have := h (i / ub)
    simp only [unitsOf, ite_eq_left hk, ite_eq_left (hc ▸ hk), Option.some.injEq] at this
    have h2 := congrFun this ⟨i % ub, Nat.mod_lt _ hub⟩
    simp only [uword, Nat.div_add_mod'] at h2
    exact h2
  have hl : ∀ L : List Bool, L.length < ucount ub L * ub := by
    intro L
    have := Nat.div_add_mod L.length ub
    have h3 := Nat.mod_lt L.length hub
    simp only [ucount, Nat.add_mul, Nat.one_mul]
    rw [Nat.mul_comm] at this
    omega
  have hlen : L.length = L'.length := by
    rcases Nat.lt_trichotomy L.length L'.length with hlt | heq | hlt
    · exfalso
      have := hp L'.length (hc ▸ hl L')
      simp [List.getD_eq_getElem?_getD, List.getElem?_append,
        Nat.not_lt_of_le (Nat.le_of_lt hlt), Nat.ne_of_gt (Nat.sub_pos_of_lt hlt)] at this
    · exact heq
    · exfalso
      have := hp L.length (hl L)
      simp [List.getD_eq_getElem?_getD, List.getElem?_append,
        Nat.not_lt_of_le (Nat.le_of_lt hlt), Nat.ne_of_gt (Nat.sub_pos_of_lt hlt)] at this
  apply List.ext_getElem hlen
  intro i h1 h2
  have := hp i (Nat.lt_trans h1 (hl L))
  simpa [List.getD_eq_getElem?_getD, List.getElem?_append, h1, h2] using this

theorem unitsOf_eq_none {L : List Bool} {k : Nat} : unitsOf ub L k = none ↔ ucount ub L ≤ k := by
  simp [unitsOf]

section Segments

universe u
variable {Γ : Type u} {c : Nat}

/-- The bits of a word. -/
def bitsOf (cb : Γ → Fin c → Bool) (X : List Γ) : List Bool := X.flatMap fun a => List.ofFn (cb a)

theorem length_bitsOf (cb : Γ → Fin c → Bool) (X : List Γ) : (bitsOf cb X).length = X.length * c := by
  induction X with
  | nil => simp [bitsOf]
  | cons a X ih =>
    simp only [bitsOf, List.flatMap_cons, List.length_append, List.length_ofFn, List.length_cons] at *
    rw [ih, Nat.succ_mul, Nat.add_comm]

theorem bitsOf_inj {cb : Γ → Fin c → Bool} (hcb : Function.Injective cb) (hc : 0 < c) {X X' : List Γ}
    (h : bitsOf cb X = bitsOf cb X') : X = X' := by
  induction X generalizing X' with
  | nil =>
    cases X' with
    | nil => rfl
    | cons a X' =>
      have := congrArg List.length h
      rw [length_bitsOf, length_bitsOf] at this
      simp only [List.length_nil, List.length_cons, Nat.zero_mul] at this
      have : 0 < (X'.length + 1) * c := Nat.mul_pos (by omega) hc
      omega
  | cons a X ih =>
    cases X' with
    | nil =>
      have := congrArg List.length h
      rw [length_bitsOf, length_bitsOf] at this
      simp only [List.length_nil, List.length_cons, Nat.zero_mul] at this
      have : 0 < (X.length + 1) * c := Nat.mul_pos (by omega) hc
      omega
    | cons a' X' =>
      simp only [bitsOf, List.flatMap_cons] at h
      obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
      have e1 : a = a' := by
        apply hcb
        funext i
        have he := congrArg (fun xs => xs[i.val]?) h1
        simpa [List.getElem?_ofFn, i.isLt] using he
      rw [e1, ih h2]

end Segments

end Omega.BitUnits
