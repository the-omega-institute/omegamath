/-
Copyright (c) 2025 Lean FRO, LLC. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module
prelude
public import OmegaInit.Grind.Ring.Field
public import OmegaInit.Grind.Ordered.Ring
import OmegaInit.Grind.Ordered.Order

port_alternative_proof Lean.Grind.Field.IsOrdered.pos_of_inv_pos from OmegaChecks.InitPort.Alternatives.GrindField
port_proof Lean.Grind.Field.IsOrdered.inv_pos_iff by_constructive_casts
port_alternative_proof Lean.Grind.Field.IsOrdered.inv_neg_iff from OmegaChecks.InitPort.Alternatives.GrindField
port_proof Lean.Grind.Field.IsOrdered.lt_mul_inv_iff_lt_mul_of_neg by_constructive_casts
port_proof Lean.Grind.Field.IsOrdered.lt_mul_inv_iff_mul_lt by_constructive_casts
port_proof Lean.Grind.Field.IsOrdered.mul_inv_lt_iff_lt_mul by_constructive_casts
port_proof Lean.Grind.Field.IsOrdered.mul_inv_lt_iff_mul_lt_of_neg by_constructive_casts
port_proof Lean.Grind.Field.IsOrdered.mul_lt_mul_iff_of_neg_left by_constructive_casts
port_proof Lean.Grind.Field.IsOrdered.mul_lt_mul_iff_of_neg_right by_constructive_casts
port_proof Lean.Grind.Field.IsOrdered.mul_lt_mul_iff_of_pos_left by_constructive_casts
port_proof Lean.Grind.Field.IsOrdered.mul_lt_mul_iff_of_pos_right by_constructive_casts

/- Each original weak comparison fails in the two-world field over rational
   polynomials modulo ε³. The root retains ε and ε². The leaf retains only the
   constant term. The strict order compares constant terms at both worlds.
   Lean.Grind.Field.IsOrdered.inv_nonneg_iff
   Lean.Grind.Field.IsOrdered.inv_nonpos_iff
   Lean.Grind.Field.IsOrdered.le_mul_inv_iff_le_mul_of_neg
   Lean.Grind.Field.IsOrdered.le_mul_inv_iff_mul_le
   Lean.Grind.Field.IsOrdered.mul_inv_le_iff_mul_le_of_neg
   Lean.Grind.Field.IsOrdered.mul_le_mul_iff_of_neg_left
   Lean.Grind.Field.IsOrdered.mul_le_mul_iff_of_neg_right
   Lean.Grind.Field.IsOrdered.mul_le_mul_iff_of_pos_left
   Lean.Grind.Field.IsOrdered.mul_le_mul_iff_of_pos_right
   Under propositional extensionality and quotient soundness, each statement
   at universe zero is equivalent to double-negation elimination for every proposition.
   Each weak equivalence follows from its opposite strict equivalence whenever
   the two weak comparisons are stable under double negation.
   The reductions, field laws and counterexamples are checked in
   OmegaChecks.InitInventory.OrderedFieldModel. -/
