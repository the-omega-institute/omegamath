/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Iterators.Combinators.Monadic.ULift

port_definition Std.Iterators.Types.ULiftIterator.modifyStep with_native_code with_pinned_visibility
port_definition Std.Iter.uLift with_native_code with_pinned_visibility

attribute [always_inline, inline] Omega.Std.Iterators.Types.ULiftIterator.modifyStep Omega.Std.Iter.uLift
attribute [cbv_opaque] Omega.Std.Iter.uLift
