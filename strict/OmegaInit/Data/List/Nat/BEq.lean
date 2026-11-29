/-
Copyright (c) 2024 Lean FRO All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

prelude
public import OmegaInit.Data.Nat.Lemmas
import OmegaInit.Data.List.Lemmas
import OmegaInit.Data.Bool
import OmegaInit.GetElem

port_alternative_proof List.isEqv_eq_decide from OmegaChecks.InitPort.Alternatives.ListBEq
port_alternative_proof List.beq_eq_isEqv from OmegaChecks.InitPort.Alternatives.ListBEq
port_proof List.beq_eq_decide by_constructive_casts
