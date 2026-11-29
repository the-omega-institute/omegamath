/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Markus Himmel
-/
module

prelude
public import OmegaInit.Data.String.Basic
import OmegaInit.Data.String.OrderInstances
import OmegaInit.Data.Order.Lemmas
import OmegaInit.Omega
import OmegaInit.ByCases

port_alternative_proof String.Slice.Pos.startPos_lt_iff from OmegaChecks.InitPort.Alternatives.StringSlice by_constructive_rules keeping_private_names
port_alternative_proof String.Slice.Pos.lt_endPos_iff from OmegaChecks.InitPort.Alternatives.StringSlice by_constructive_rules keeping_private_names
