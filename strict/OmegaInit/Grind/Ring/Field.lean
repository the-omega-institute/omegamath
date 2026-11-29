/-
Copyright (c) 2025 Lean FRO, LLC. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module
prelude
public import OmegaInit.Grind.Ring.Basic
public import OmegaInit.Data.Nat.Div.Basic
import OmegaInit.Data.Int.DivMod.Bootstrap
import OmegaInit.Data.Int.Lemmas
import OmegaInit.Data.Int.DivMod.Lemmas
import OmegaInit.Data.Int.LemmasAux

port_native_records Lean.Grind.Field
attribute [instance] Omega.Lean.Grind.Field.toCommRing Omega.Lean.Grind.Field.toInv Omega.Lean.Grind.Field.toDiv
attribute [instance 100] Omega.Lean.Grind.Field.toInv Omega.Lean.Grind.Field.toDiv Omega.Lean.Grind.Field.zpow

port_definition Lean.Grind.Field.ctorIdx
port_definition Lean.Grind.Field.noConfusionType
port_definition Lean.Grind.Field.noConfusion
port_definition Lean.Grind.Field.mk.noConfusion

port_proof Lean.Grind.Field.inv_mul_cancel
port_alternative_proof Lean.Grind.Field.eq_inv_of_mul_eq_one from OmegaChecks.InitPort.Alternatives.GrindField
port_proof Lean.Grind.Field.inv_one
port_proof Lean.Grind.Field.zpow_one
port_proof Lean.Grind.Field.zpow_neg_one
port_alternative_proof Lean.Grind.Field.inv_inv from OmegaChecks.InitPort.Alternatives.GrindField
port_proof Lean.Grind.Field.inv_eq_iff_eq_iff
port_alternative_proof Lean.Grind.Field.inv_eq_zero_iff from OmegaChecks.InitPort.Alternatives.GrindField
port_alternative_proof Lean.Grind.Field.zero_eq_inv_iff from OmegaChecks.InitPort.Alternatives.GrindField
port_proof Lean.Grind.Field.zpow_natCast by_constructive_casts
port_alternative_proof Lean.Grind.Field.zpow_add_one from OmegaChecks.InitPort.Alternatives.GrindField
port_alternative_proof Lean.Grind.Field.zpow_sub_one from OmegaChecks.InitPort.Alternatives.GrindField
port_private_declaration Lean.Grind.Field.zpow_add.match_1_1
port_proof Lean.Grind.Field.zpow_add by_constructive_casts
port_proof Lean.Grind.Field.div_zero
port_proof Lean.Grind.Field.mul_div
port_proof Lean.Grind.Field.div_mul
port_proof Lean.Grind.Field.div_add
port_proof Lean.Grind.Field.add_div
port_proof Lean.Grind.Field.div_mul_cancel
port_proof Lean.Grind.Field.natCast_ne_zero by_constructive_casts
port_alternative_proof Lean.Grind.Field.intCast_div_of_dvd from OmegaChecks.InitPort.Alternatives.GrindField
port_alternative_proof Lean.Grind.Field.natCast_div_of_dvd from OmegaChecks.InitPort.Alternatives.GrindField
port_alternative_definition Lean.Grind.Field.noNatZeroDivisors.ofIsCharPZero from OmegaChecks.InitPort.Alternatives.GrindField

/- The original statements of Lean.Grind.Field.inv_mul, Lean.Grind.Field.inv_neg,
Lean.Grind.Field.of_mul_eq_zero, Lean.Grind.Field.of_pow_eq_zero,
Lean.Grind.Field.div_div_left and Lean.Grind.Field.div_div_right remain open.
OmegaChecks.InitInventory.FieldNormalization checks that each rule implies
double-negation elimination in the residue quotient constructed with propext
and Quot.sound. Its two-world residue model checks failures at the root. -/
