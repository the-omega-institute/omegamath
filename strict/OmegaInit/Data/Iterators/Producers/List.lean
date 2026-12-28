/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Iterators.Producers.Monadic.List

port_definition List.iter with_native_code with_pinned_visibility
attribute [cbv_opaque, always_inline, inline] Omega.List.iter
