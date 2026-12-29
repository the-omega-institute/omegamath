/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison, Sebastian Graf, Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Int.DivMod.Basic
public import OmegaInit.Data.List.Basic
import OmegaInit.Data.List.Lemmas
import OmegaInit.Data.Int.DivMod.Lemmas
import OmegaInit.Data.Int.Order
import OmegaInit.Data.Int.Lemmas
import OmegaInit.Data.List.MinMax

port_private_declaration List.min_mul_length_le_sum_int._proof_1_2 using
  fun _ xs h => h (Omega.Int.ofNat_succ_pos (Omega.List.length xs))
port_private_declaration List.sum_le_max_mul_length_int._proof_1_2 using
  fun _ xs h => h (Omega.Int.ofNat_succ_pos (Omega.List.length xs))

port_proof List.sum_replicate_int by_constructive_rules
port_proof List.sum_append_int by_constructive_rules
port_proof List.sum_reverse_int by_constructive_rules
port_alternative_proof List.min_mul_length_le_sum_int from OmegaChecks.InitPort.Alternatives.NumericBounds by_constructive_rules
port_alternative_proof List.mul_length_le_sum_of_min?_eq_some_int from OmegaChecks.InitPort.Alternatives.NumericBounds by_constructive_rules
port_alternative_proof List.min_le_sum_div_length_int from OmegaChecks.InitPort.Alternatives.NumericBounds by_constructive_rules
port_alternative_proof List.le_sum_div_length_of_min?_eq_some_int from OmegaChecks.InitPort.Alternatives.NumericBounds by_constructive_rules
port_alternative_proof List.sum_le_max_mul_length_int from OmegaChecks.InitPort.Alternatives.NumericBounds by_constructive_rules
port_alternative_proof List.sum_le_max_mul_length_of_max?_eq_some_int from OmegaChecks.InitPort.Alternatives.NumericBounds by_constructive_rules
port_alternative_proof List.sum_div_length_le_max_int from OmegaChecks.InitPort.Alternatives.NumericBounds by_constructive_rules
port_alternative_proof List.sum_div_length_le_max_of_max?_eq_some_int from OmegaChecks.InitPort.Alternatives.NumericBounds by_constructive_rules

attribute [simp] Omega.List.sum_replicate_int

/- Five private simp statements remain open. Their pinned proof terms use propext.
List.min_mul_length_le_sum_int._simp_1_1 and List.sum_le_max_mul_length_int._simp_1_1
identify (∀ _ : α, p) with p for inhabited α. List.min_le_sum_div_length_int._simp_1_1
and List.sum_div_length_le_max_int._simp_1_2 identify 0 < xs.length with xs ≠ [].
List.sum_div_length_le_max_int._simp_1_1 identifies 0 < n with n ≠ 0. -/
