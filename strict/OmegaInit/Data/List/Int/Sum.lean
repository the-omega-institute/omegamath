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
