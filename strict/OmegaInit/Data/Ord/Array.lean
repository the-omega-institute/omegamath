/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus Himmel, Paul Reichert, Robin Arnez
-/
module
prelude
public import OmegaInit.Data.Ord.Basic
import OmegaInit.Data.Array.Basic

/- The checked equation Array.compareLex_eq_compareLex_toList identifies the pinned
private index loop with lexicographic comparison on the strict array's underlying list. -/
namespace Omega.Array
public protected def compareLex {α : Type u} (cmp : α → α → Ordering) (a₁ a₂ : Array α) : Ordering :=
  List.compareLex cmp a₁.toList a₂.toList
end Omega.Array

port_definition Array.instOrd with_native_code with_pinned_visibility
attribute [instance] Omega.Array.instOrd
port_proof Array.compare_eq_compareLex by_reflexivity
port_proof List.compareLex_eq_compareLex_toArray by_reflexivity
port_proof List.compare_eq_compare_toArray by_reflexivity
port_proof Array.compareLex_eq_compareLex_toList by_reflexivity
port_proof Array.compare_eq_compare_toList by_reflexivity

set_option allowUnsafeReducibility true in
attribute [irreducible] Omega.Array.compareLex
