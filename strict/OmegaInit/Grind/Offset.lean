/-
Copyright (c) 2025 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
public import OmegaInit.Prelude
import OmegaInit.Data.Nat.Basic

port_definition Lean.Grind.isLt with_native_code
port_definition Lean.Grind.isLE with_native_code

port_alternative_proof Lean.Grind.Nat.eq_of_le_of_le from OmegaChecks.InitPort.Alternatives.GrindOrder
port_alternative_proof Lean.Grind.Nat.le_lo from OmegaChecks.InitPort.Alternatives.GrindOrder
port_alternative_proof Lean.Grind.Nat.le_of_eq_1 from OmegaChecks.InitPort.Alternatives.GrindOrder
port_alternative_proof Lean.Grind.Nat.le_of_eq_2 from OmegaChecks.InitPort.Alternatives.GrindOrder
port_alternative_proof Lean.Grind.Nat.le_offset from OmegaChecks.InitPort.Alternatives.GrindOrder
port_alternative_proof Lean.Grind.Nat.le_ro from OmegaChecks.InitPort.Alternatives.GrindOrder
port_alternative_proof Lean.Grind.Nat.lo_le from OmegaChecks.InitPort.Alternatives.GrindOrder
port_alternative_proof Lean.Grind.Nat.lo_lo from OmegaChecks.InitPort.Alternatives.GrindOrder
port_alternative_proof Lean.Grind.Nat.lo_ro_1 from OmegaChecks.InitPort.Alternatives.GrindOrder
port_alternative_proof Lean.Grind.Nat.lo_ro_2 from OmegaChecks.InitPort.Alternatives.GrindOrder
port_alternative_proof Lean.Grind.Nat.of_le_eq_false from OmegaChecks.InitPort.Alternatives.GrindOrder
port_alternative_proof Lean.Grind.Nat.of_lo_eq_false from OmegaChecks.InitPort.Alternatives.GrindOrder
port_alternative_proof Lean.Grind.Nat.of_lo_eq_false_1 from OmegaChecks.InitPort.Alternatives.GrindOrder
port_alternative_proof Lean.Grind.Nat.of_ro_eq_false from OmegaChecks.InitPort.Alternatives.GrindOrder
port_alternative_proof Lean.Grind.Nat.ro_le from OmegaChecks.InitPort.Alternatives.GrindOrder
port_alternative_proof Lean.Grind.Nat.ro_lo_1 from OmegaChecks.InitPort.Alternatives.GrindOrder
port_alternative_proof Lean.Grind.Nat.ro_lo_2 from OmegaChecks.InitPort.Alternatives.GrindOrder
port_alternative_proof Lean.Grind.Nat.ro_ro from OmegaChecks.InitPort.Alternatives.GrindOrder
port_alternative_proof Lean.Grind.Nat.unsat_le_lo from OmegaChecks.InitPort.Alternatives.GrindOrder
port_alternative_proof Lean.Grind.Nat.unsat_lo_lo from OmegaChecks.InitPort.Alternatives.GrindOrder
port_alternative_proof Lean.Grind.Nat.unsat_lo_ro from OmegaChecks.InitPort.Alternatives.GrindOrder

/- Open at the original types. These constraints assert equality of the inductive
natural-number comparison with True or False. At zero and unit offsets, each positive rule
is equivalent to NatOffsetReflection.Positive and each negative rule to NatOffsetReflection.Negative.
  le_eq_false_of_lo
  le_eq_true_of_le
  le_eq_true_of_lo
  lo_eq_false_of_le
  lo_eq_false_of_lo
  lo_eq_false_of_ro
  lo_eq_true_of_lo
  ro_eq_false_of_lo
  ro_eq_true_of_le
  ro_eq_true_of_lo
  ro_eq_true_of_ro
-/
