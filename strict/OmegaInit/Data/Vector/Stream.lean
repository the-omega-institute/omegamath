/-
Copyright (c) 2024 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas, François G. Dorais, Kim Morrison
-/
module

prelude
public import OmegaInit.Data.Stream
public import OmegaInit.Data.Vector.Basic
import OmegaInit.Data.Slice.Array.Basic

port_definition Vector.instToStreamSubarray with_native_code with_pinned_visibility
attribute [instance] Omega.Vector.instToStreamSubarray
