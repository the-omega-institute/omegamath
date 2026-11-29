/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaInit.Data.Array.Basic
import OmegaInit.Data.List.Nat.BEq
import OmegaInit.Data.Bool
public import OmegaInit.Data.Nat.Lemmas

port_alternative_proof Array.isEqv_iff_rel from OmegaChecks.InitPort.Alternatives.VectorNested
port_alternative_proof Array.isEqv_eq_decide from OmegaChecks.InitPort.Alternatives.Compare
port_alternative_proof Array.beq_eq_decide from OmegaChecks.InitPort.Alternatives.Compare
port_alternative_proof Array.beq_toList from OmegaChecks.InitPort.Alternatives.Compare
