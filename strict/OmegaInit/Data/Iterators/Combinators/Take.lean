/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Iterators.Combinators.Monadic.Take

port_definition Std.Iter.take with_native_code with_pinned_visibility
port_definition Std.Iter.toTake with_native_code with_pinned_visibility
attribute [cbv_opaque] Omega.Std.Iter.take
attribute [always_inline, inline] Omega.Std.Iter.take Omega.Std.Iter.toTake
