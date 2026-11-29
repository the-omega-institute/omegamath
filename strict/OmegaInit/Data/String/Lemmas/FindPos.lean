/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus Himmel
-/
module

prelude
public import OmegaInit.Data.String.FindPos
import all OmegaInit.Data.String.FindPos
import OmegaInit.Data.String.OrderInstances
import OmegaInit.Data.String.Lemmas.Order
import OmegaInit.Data.Order.Lemmas
import OmegaInit.Data.Option.Lemmas
import OmegaInit.ByCases

port_alternative_proof String.Slice.offset_posLE_le from OmegaChecks.InitPort.Alternatives.StringSlice by_constructive_rules keeping_private_names
port_alternative_proof String.Slice.Pos.prev_lt from OmegaChecks.InitPort.Alternatives.StringSlice by_constructive_rules keeping_private_names

port_proof String.Slice.Pos.prev_ne_endPos by_constructive_rules keeping_private_names with_pinned_visibility
