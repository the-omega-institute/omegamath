/-
Copyright (c) 2025 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
public import OmegaInit.Grind.Ring.Field
public import OmegaInit.Data.Rat.Basic
import OmegaInit.Data.Rat.Lemmas
import OmegaInit.Data.Bool
import OmegaInit.ByCases
import OmegaInit.Omega

port_definition Lean.Grind.Field.NormNum.ofRat with_native_code keeping_private_names with_pinned_visibility
port_private_declaration Lean.Grind.Field.NormNum.dvd_helper₁ by_constructive_rules keeping_private_names
port_private_declaration Lean.Grind.Field.NormNum.dvd_helper₂ by_constructive_rules keeping_private_names
port_private_declaration Lean.Grind.Field.NormNum.nonzero_helper keeping_private_names from OmegaChecks.InitPort.Alternatives.GrindFieldNorm
port_proof Lean.Grind.Field.NormNum.ofRat.eq_1 by_reflexivity with_pinned_visibility
attribute [defeq] Omega.Lean.Grind.Field.NormNum.ofRat.eq_1
port_alternative_proof Lean.Grind.Field.NormNum.ofRat_add' from OmegaChecks.InitPort.Alternatives.GrindFieldNorm by_constructive_rules keeping_private_names
port_proof Lean.Grind.Field.NormNum.ofRat_add by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.Field.NormNum.add_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Lean.Grind.Field.NormNum.ofRat_mul' from OmegaChecks.InitPort.Alternatives.GrindFieldNorm by_constructive_rules keeping_private_names
port_proof Lean.Grind.Field.NormNum.ofRat_mul by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Lean.Grind.Field.NormNum.ofRat_div from OmegaChecks.InitPort.Alternatives.GrindFieldNorm by_constructive_rules keeping_private_names
port_proof Lean.Grind.Field.NormNum.div_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.Field.NormNum.eq_int by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.Field.NormNum.eq_inv by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.Field.NormNum.eq_mul_inv by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.Field.NormNum.intCast_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.Field.NormNum.mul_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.Field.NormNum.natCast_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.Field.NormNum.ofRat_neg by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.Field.NormNum.neg_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.Field.NormNum.ofRat_npow by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.Field.NormNum.npow_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.Field.NormNum.ofNat_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Lean.Grind.Field.NormNum.ofRat_npow' from OmegaChecks.InitPort.Alternatives.GrindFieldNorm by_constructive_rules keeping_private_names
port_proof Lean.Grind.Field.NormNum.ofRat_sub by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.Field.NormNum.ofRat_sub' by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Lean.Grind.Field.NormNum.ofRat_zpow from OmegaChecks.InitPort.Alternatives.GrindFieldNorm by_constructive_rules keeping_private_names
port_proof Lean.Grind.Field.NormNum.sub_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.Field.NormNum.zpow_eq by_constructive_rules keeping_private_names with_pinned_visibility

/- Boundaries at the official types, checked in OmegaChecks.InitInventory.FieldNormalization.
Lean.Grind.Field.NormNum.ofRat_inv and Lean.Grind.Field.NormNum.inv_eq specialize at 2/3.
The reductions inverse and verifyInv derive double-negation elimination using the quotient field
constructed with propext and Quot.sound. FiniteStages.rationalInverseCounterexamples checks
the two failed equalities in the two-world model.

Lean.Grind.Field.NormNum.ofRat_div' specializes at 1 / (3/2) = 2/3. Given this computation,
divide gives the same reduction. FiniteStages.rationalDivisionCounterexample checks the model.
Lean.Grind.Field.NormNum.ofRat_zpow' specializes at (2/3)^(-1) = 3/2. Given this computation,
power gives the reduction. FiniteStages.rationalPowerCounterexample checks the model. -/
