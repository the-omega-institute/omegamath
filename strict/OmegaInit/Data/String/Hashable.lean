/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Markus Himmel
-/
module

prelude
public import OmegaInit.Data.Hashable
public import OmegaInit.Data.String.Defs

port_private_declaration String.instHashableRaw.hash.match_1 keeping_private_names
port_definition String.instHashableRaw.hash with_native_code keeping_private_names with_pinned_visibility
port_definition String.instHashableRaw with_native_code keeping_private_names with_pinned_visibility
attribute [instance] Omega.String.instHashableRaw

port_private_declaration String.instHashablePos.hash.match_1 keeping_private_names
port_definition String.instHashablePos.hash with_native_code keeping_private_names with_pinned_visibility
port_definition String.instHashablePos with_native_code keeping_private_names with_pinned_visibility
attribute [instance] Omega.String.instHashablePos

port_private_declaration String.instHashablePos_1.hash.match_1 keeping_private_names
port_definition String.instHashablePos_1.hash with_native_code keeping_private_names with_pinned_visibility
port_definition String.instHashablePos_1 with_native_code keeping_private_names with_pinned_visibility
attribute [instance] Omega.String.instHashablePos_1
