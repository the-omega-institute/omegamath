/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Iterators.Combinators.Monadic.Append

port_definition Std.Iter.append with_native_code with_pinned_visibility
port_definition Std.Iter.Intermediate.appendSnd with_native_code with_pinned_visibility
attribute [cbv_opaque] Omega.Std.Iter.append
attribute [inline] Omega.Std.Iter.append Omega.Std.Iter.Intermediate.appendSnd
