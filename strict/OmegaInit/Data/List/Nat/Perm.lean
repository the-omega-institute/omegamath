/-
Copyright (c) 2024 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

prelude
public import OmegaInit.GetElem
import OmegaInit.Data.List.Nat.TakeDrop
import OmegaInit.Data.List.Perm
import OmegaInit.Data.List.TakeDrop
import OmegaInit.Omega
import OmegaInit.Data.Option.Lemmas

port_alternative_proof List.set_set_perm from OmegaChecks.InitPort.Alternatives.ListModify by_constructive_rules keeping_private_names
port_proof List.Perm.drop_of_getElem? by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.Perm.take_of_getElem?._proof_1_1 by_constructive_rules keeping_private_names
port_proof List.Perm.take_of_getElem? by_constructive_rules keeping_private_names with_pinned_visibility
