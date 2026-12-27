/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Data.Finite.Functions

/-!
Omega original.

Three facts that a numbered type provides and that other arguments use without the numbering:
values can be chosen for finitely many arguments at once, a Boolean condition that cannot fail
everywhere holds at a chosen place, and any two different elements are put in an order. A Boolean
condition on finitely many arguments can also be tested at all of them together.
-/

noncomputable section

@[expose] public section

namespace Omega.FiniteCount

open Omega Omega.FiniteIndex

/-- If no row of the Boolean table `r` is false everywhere, then a function picks a true entry in
every row. -/
def Selects (ι : Type v) (B : Type w) : Prop :=
  ∀ r : ι → B → Bool, (∀ i, Not (∀ b, Eq (r i b) .false)) →
    Exists fun s : ι → B => ∀ i, Eq (r i (s i)) .true

/-- The Boolean function `less` puts any two different elements in exactly one order. -/
def IsTournament {A : Type u} (less : A → A → Bool) : Prop :=
  ∀ a b, Not (Eq a b) → Eq (less a b) (Bool.not (less b a))

/-- A Boolean is true or false. -/
theorem bool_cases (b : Bool) : Or (Eq b .true) (Eq b .false) :=
  Bool.rec (motive := fun b => Or (Eq b .true) (Eq b .false)) (.inr rfl) (.inl rfl) b

/-- Negating a Boolean twice gives it back. -/
theorem bool_not_not (b : Bool) : Eq (Bool.not (Bool.not b)) b :=
  Bool.rec (motive := fun b => Eq (Bool.not (Bool.not b)) b) rfl rfl b

/-- Values can be chosen for all elements of a numbered type at once. -/
theorem HasNumbering.axisChoice {ι : Type v} {n : Nat} (h : HasNumbering (Eq (α := ι)) n)
    (B : Type w) : AxisChoice ι B :=
  let ⟨enter, back, number⟩ := h
  AxisChoice.of_retract (FiniteIndex.axisChoice B n) enter back number.right.left

/-- A finite type of values and choices over the arguments give a selection. -/
theorem HasCard.selects {ι : Type v} {B : Type w} {n : Nat} (hB : HasCard (Eq (α := B)) n)
    (choice : AxisChoice ι B) : Selects ι B :=
  fun r some => choice (fun i b => Eq (r i b) .true) (fun i =>
    match HasCount.exists_or_forall eqEquivalence hB (Q := fun b => Eq (r i b) .true)
        (S := fun b => Eq (r i b) .false)
        (fun _ _ e h => Eq.subst (motive := fun b => Eq (r i b) .false) e h)
        (fun b _ => bool_cases (r i b)) with
    | .inl ⟨b, _, h⟩ => ⟨b, h⟩
    | .inr no => False.elim (some i (fun b => no b True.intro)))

/-- A numbered type has a Boolean order of any two different elements. -/
theorem HasNumbering.exists_tournament {A : Type u} {n : Nat}
    (h : HasNumbering (Eq (α := A)) n) : Exists fun less : A → A → Bool => IsTournament less :=
  let ⟨enter, _, number⟩ := h
  ⟨fun a b => Nat.ble (enter a).val (enter b).val, fun a b ne =>
    match bool_cases (Nat.ble (enter a).val (enter b).val),
        bool_cases (Nat.ble (enter b).val (enter a).val) with
    | .inl p, .inl q => False.elim (ne ((number.right.left a).symm.trans ((congrArg _
        (val_injective _ _ (Nat.le_antisymm (Nat.le_of_ble_eq_true p)
          (Nat.le_of_ble_eq_true q)))).trans (number.right.left b))))
    | .inl p, .inr q => p.trans (congrArg Bool.not q).symm
    | .inr p, .inl q => p.trans (congrArg Bool.not q).symm
    | .inr p, .inr q => match Nat.le_total (enter a).val (enter b).val with
      | .inl l => False.elim (Bool.ne_false_of_eq_true (Nat.ble_eq_true_of_le l) p)
      | .inr l => False.elim (Bool.ne_false_of_eq_true (Nat.ble_eq_true_of_le l) q)⟩

/-- The conjunction of the Booleans `g i` over the indices below `n`. -/
def everyIndex : (n : Nat) → (FiniteIndex n → Bool) → Bool :=
  Nat.rec (motive := fun n => (FiniteIndex n → Bool) → Bool) (fun _ => .true)
    (fun _ rest g => Bool.and (g .zero) (rest (fun i => g i.succ)))

/-- A conjunction of two Booleans is true exactly when both are. -/
theorem and_true_iff {a b : Bool} :
    Iff (Eq (Bool.and a b) .true) (And (Eq a .true) (Eq b .true)) :=
  Bool.rec (motive := fun a => Iff (Eq (Bool.and a b) .true) (And (Eq a .true) (Eq b .true)))
    ⟨fun h => False.elim (Bool.ne_false_of_eq_true h rfl), fun h => h.left⟩
    ⟨fun h => ⟨rfl, h⟩, fun h => h.right⟩ a

/-- The conjunction over the indices is true exactly when every entry is. -/
theorem everyIndex_iff : (n : Nat) → (g : FiniteIndex n → Bool) →
    Iff (Eq (everyIndex n g) .true) (∀ i, Eq (g i) .true)
  | .zero, _ => ⟨fun _ i => False.elim (elimZero i), fun _ => rfl⟩
  | .succ n, _ => Iff.trans and_true_iff
      ⟨fun h => all_succ h.left ((everyIndex_iff n _).mp h.right),
        fun h => ⟨h .zero, (everyIndex_iff n _).mpr (fun i => h i.succ)⟩⟩

/-- **A Boolean condition on a numbered type can be tested at all elements together.** -/
theorem HasNumbering.exists_every {ι : Type v} {n : Nat} (h : HasNumbering (Eq (α := ι)) n) :
    Exists fun every : (ι → Bool) → Bool =>
      ∀ g, Iff (Eq (every g) .true) (∀ i, Eq (g i) .true) :=
  let ⟨enter, back, number⟩ := h
  ⟨fun g => everyIndex n (fun k => g (back k)), fun g => Iff.trans (everyIndex_iff n _)
    ⟨fun h i => Eq.subst (motive := fun i => Eq (g i) .true) (number.right.left i) (h (enter i)),
      fun h k => h (back k)⟩⟩

end Omega.FiniteCount
