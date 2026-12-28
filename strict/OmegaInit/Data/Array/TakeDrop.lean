/-
Copyright (c) 2024 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus Himmel
-/
module

prelude
import all OmegaInit.Data.Array.Basic
public import OmegaInit.Data.Array.Basic
import OmegaInit.Data.Array.Lemmas
import OmegaInit.Data.List.Nat.TakeDrop
import OmegaInit.Data.List.TakeDrop

port_proof List.exists_of_set by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.exists_of_uset by_constructive_rules keeping_private_names with_pinned_visibility

port_private_declaration Array.exists_of_uset._simp_1_1 by_reflexivity
port_defeq_tags
