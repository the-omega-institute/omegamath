/-
Copyright (c) 2024 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Thrane Christiansen
-/

module

prelude
public import OmegaInit.Data.Array.Subarray
import all OmegaInit.Data.Array.Subarray
import OmegaInit.Omega

port_private_declaration Subarray.drop._proof_1 keeping_private_names
port_private_declaration Subarray.drop._proof_2 keeping_private_names
port_definition Subarray.drop with_native_code keeping_private_names with_pinned_visibility
port_private_declaration Subarray.take._proof_1 keeping_private_names
port_private_declaration Subarray.take._proof_2 keeping_private_names
port_private_declaration Subarray.take._proof_3 keeping_private_names
port_private_declaration Subarray.take._proof_4 keeping_private_names
port_definition Subarray.take with_native_code keeping_private_names with_pinned_visibility
port_definition Subarray.split with_native_code with_pinned_visibility
