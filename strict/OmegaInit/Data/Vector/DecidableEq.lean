/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module
prelude
public import OmegaInit.Data.Vector.Basic
import OmegaInit.Data.Vector.Lemmas
import OmegaInit.Data.Nat.Lemmas
import OmegaInit.Data.Bool
import OmegaInit.Data.Fin.Basic

port_alternative_proof Vector.isEqv_iff_rel from OmegaChecks.InitPort.Alternatives.VectorNested
port_alternative_proof Vector.isEqv_eq_decide from OmegaChecks.InitPort.Alternatives.VectorNested
port_alternative_proof Vector.isEqv_toArray from OmegaChecks.InitPort.Alternatives.VectorNested
port_alternative_proof Vector.eq_of_isEqv from OmegaChecks.InitPort.Alternatives.VectorNested
port_alternative_proof Vector.isEqv_self_beq from OmegaChecks.InitPort.Alternatives.VectorNested
port_alternative_proof Vector.isEqv_self from OmegaChecks.InitPort.Alternatives.VectorNested
port_proof Vector.beq_eq_decide by_constructive_casts
port_proof Vector.instReflBEq by_constructive_casts
port_alternative_proof Vector.instLawfulBEq from OmegaChecks.InitPort.Alternatives.VectorNested

attribute [simp] Omega.Vector.isEqv_toArray
attribute [instance] Omega.Vector.instReflBEq Omega.Vector.instLawfulBEq
