/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

prelude
import OmegaInit.Data.Nat.Lemmas
public import OmegaInit.Ext
import OmegaInit.ByCases
import OmegaInit.Data.Array.Bootstrap
import OmegaInit.Data.Array.Lemmas
import OmegaInit.Data.Bool
import OmegaInit.Data.List.Nat.TakeDrop
import OmegaInit.Data.List.TakeDrop
import OmegaInit.Omega

port_alternative_proof Array.extract_eq_empty_of_le from OmegaChecks.InitPort.Alternatives.Extract by_constructive_rules
port_private_declaration Array.extract_extract._proof_1_1 by_constructive_rules
port_proof Array.extract_extract by_constructive_rules keeping_private_names with_pinned_visibility

port_private_declaration Array.extract_append_extract._proof_1_1 by_constructive_rules keeping_private_names
port_private_declaration Array.extract_append_extract._proof_1_3 by_constructive_rules keeping_private_names
port_private_declaration Array.extract_append_extract._proof_1_2 by_constructive_rules keeping_private_names
port_proof Array.extract_append_extract by_constructive_rules keeping_private_names with_pinned_visibility
