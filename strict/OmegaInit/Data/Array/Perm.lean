/-
Copyright (c) 2024 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

prelude
public meta import OmegaInit.Tactics
import all OmegaInit.Data.Array.Basic
public import OmegaInit.Data.Array.Basic
import OmegaInit.Data.Array.Lemmas
import OmegaInit.Data.Array.Bootstrap
import OmegaInit.Data.List.Nat.Perm
import OmegaInit.Data.List.Nat.TakeDrop
import OmegaInit.Data.List.Perm
import OmegaInit.Omega

port_native_records Array.Perm
port_proof Array.perm_iff_toList_perm by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.Perm.trans by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Array.instTransPerm with_native_code keeping_private_names with_pinned_visibility
port_proof Array.Perm.symm by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.perm_comm by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.swap_perm by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Array.«term_~_» with_meta_code keeping_private_names with_pinned_visibility
port_array_perm_syntax
port_proof List.perm_iff_toArray_perm by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.Perm.append by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Array.Perm.extract._proof_1_2 by_constructive_rules keeping_private_names
port_proof Array.Perm.extract by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.Perm.mem_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.Perm.refl by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.Perm.rfl by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.Perm.of_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.Perm.pairwise_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.Perm.pairwise by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.Perm.push from OmegaChecks.InitPort.Alternatives.ArrayAppend by_constructive_rules keeping_private_names
port_proof Array.Perm.push_comm by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.Perm.size_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.Perm.of_toArray_perm by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.Perm.toArray by_constructive_rules keeping_private_names with_pinned_visibility

attribute [instance] Omega.Array.instTransPerm
attribute [refl] Omega.Array.Perm.refl

/- The pinned simp rule for `Array.Perm.refl` uses the generated proof
`Array.Perm.refl._simp_1` of `(xs.Perm xs) = True` via `eq_true`.
The reflexivity proof and its `refl` registration above are available.
The proposition equality used by this simp registration remains open. -/
