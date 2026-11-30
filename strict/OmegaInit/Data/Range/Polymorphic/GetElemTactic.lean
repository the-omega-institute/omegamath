/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module

prelude
public import OmegaInit.Data.Range.Polymorphic.Basic  -- shake: keep (macro output dependency)
public import OmegaInit.Data.Vector.Basic  -- shake: keep (macro output dependency)
public import OmegaInit.Data.Slice.Array.Lemmas  -- shake: keep (macro output dependency)

/- The upstream public meta import Init.Grind.Tactics requires the interactive grind grammar.
The index tactic can leave the upper bound of an Rco array slice open. Its arithmetic
normalization requests eq_self (proved using propext) and Classical.byContradiction. -/
port_definition _aux_Init_Data_Range_Polymorphic_GetElemTactic___macroRules_tacticGet_elem_tactic_extensible_1 with_meta_code keeping_private_names with_pinned_visibility
port_polymorphic_range_index_tactic
