/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus Himmel
-/
module

prelude
public import OmegaInit.Data.String.Defs

port_native_records String.ToSlice
port_definition String.ToSlice.ctorIdx with_native_code with_pinned_visibility
port_definition String.ToSlice.noConfusionType with_pinned_visibility
port_definition String.ToSlice.noConfusion with_pinned_visibility
port_definition String.ToSlice.mk.noConfusion with_pinned_visibility
port_definition String.instToSliceSlice with_native_code keeping_private_names with_pinned_visibility
port_definition String.instToSlice with_native_code keeping_private_names with_pinned_visibility
attribute [instance] Omega.String.instToSliceSlice Omega.String.instToSlice
