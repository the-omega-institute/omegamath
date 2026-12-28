/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julia M. Himmel
-/
module

prelude
public import OmegaInit.Data.Float.Model.Unpacked.Round
public import OmegaInit.Data.Nat.Sqrt.Basic

port_definition Float.Model.UnpackedFloat.sqrt.match_3 with_native_code keeping_private_names with_pinned_visibility
port_definition Float.Model.UnpackedFloat.sqrt.match_1 with_native_code keeping_private_names with_pinned_visibility
port_definition Float.Model.UnpackedFloat.sqrtCore with_native_code keeping_private_names with_pinned_visibility
port_definition Float.Model.UnpackedFloat.sqrt with_native_code keeping_private_names with_pinned_visibility
