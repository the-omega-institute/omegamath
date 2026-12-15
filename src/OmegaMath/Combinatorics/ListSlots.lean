/-
Copyright (c) 2026 The Omega Institute and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import Init
import OmegaBuild.Commands

compile_only_with_mathlib

/-! Omega original.

A Boolean mask splits a list into two ordered subsequences. Filling the slots
is inverse to this split for matching lengths and element classifications.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace Omega.ListSlots

universe u
variable {α : Type u}

/-- Consume one entry from the indicated ordered list at each slot. -/
def fillSlots : List Bool → List α → List α → List α
  | true :: mask, x :: core, free => x :: fillSlots mask core free
  | false :: mask, core, x :: free => x :: fillSlots mask core free
  | _, _, _ => []

theorem fillSlots_partition (marked : α → Bool) (xs : List α) :
    fillSlots (xs.map marked) (xs.filter marked) (xs.filter (!marked ·)) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : marked x <;> simp [h, fillSlots, ih]

theorem partition_fillSlots (marked : α → Bool) (mask : List Bool)
    (core free : List α)
    (hc : core.length = mask.countP id)
    (hf : free.length = mask.countP (! ·))
    (hcore : ∀ x ∈ core, marked x = true)
    (hfree : ∀ x ∈ free, marked x = false) :
    let xs := fillSlots mask core free
    xs.map marked = mask ∧ xs.filter marked = core ∧ xs.filter (!marked ·) = free := by
  induction mask generalizing core free with
  | nil =>
    simp at hc hf
    subst core
    subst free
    exact ⟨rfl, rfl, rfl⟩
  | cons bit mask ih =>
    cases bit with
    | false =>
      cases free with
      | nil => simp at hf
      | cons x free =>
        have hx := hfree x (by simp)
        have hr := ih core free (by simpa using hc) (by simpa using hf) hcore
          (fun y hy => hfree y (List.mem_cons_of_mem _ hy))
        simp [fillSlots, hx, hr.1, hr.2.1, hr.2.2]
    | true =>
      cases core with
      | nil => simp at hc
      | cons x core =>
        have hx := hcore x (by simp)
        have hr := ih core free (by simpa using hc) (by simpa using hf)
          (fun y hy => hcore y (List.mem_cons_of_mem _ hy)) hfree
        simp [fillSlots, hx, hr.1, hr.2.1, hr.2.2]

theorem partition_length (marked : α → Bool) (xs : List α) :
    xs.length = (xs.filter marked).length + (xs.filter (!marked ·)).length := by
  have h := xs.length_eq_countP_add_countP marked
  change xs.length = xs.countP marked + xs.countP (!marked ·) at h
  simpa only [List.countP_eq_length_filter] using h

theorem partition_weight (marked : α → Bool) (weight : α → Nat) (xs : List α) :
    (xs.map weight).sum =
      ((xs.filter marked).map weight).sum + ((xs.filter (!marked ·)).map weight).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : marked x <;> simp [h, ih, Nat.add_assoc, Nat.add_left_comm]

theorem marked_slot_count (marked : α → Bool) (xs : List α) :
    (xs.map marked).countP id = (xs.filter marked).length := by
  rw [List.countP_map, List.countP_eq_length_filter]
  rfl

end Omega.ListSlots
