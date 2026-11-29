/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus Himmel
-/
module

prelude
public import OmegaInit.Data.String.Basic
import OmegaInit.Omega

port_alternative_proof String.Slice.posLE._proof_1 from OmegaChecks.InitPort.Alternatives.StringSlice by_constructive_rules keeping_private_names
port_alternative_proof String.Slice.posLE._proof_2 from OmegaChecks.InitPort.Alternatives.StringSlice by_constructive_rules keeping_private_names
port_definition String.Slice.posLE with_native_code keeping_private_names with_pinned_visibility
port_definition String.Slice.posLT with_native_code keeping_private_names with_pinned_visibility
port_alternative_proof String.Slice.Pos.prev._proof_3 from OmegaChecks.InitPort.Alternatives.StringSlice by_constructive_rules keeping_private_names
port_definition String.Slice.Pos.prev with_native_code keeping_private_names with_pinned_visibility

port_proof String.Slice.posLE.eq_def by_pointwise_recursion with_pinned_visibility
