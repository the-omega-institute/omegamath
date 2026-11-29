/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Iterators.Combinators.Monadic.Attach

port_alternative_proof Std.Iter.attachWith._proof_2 from OmegaChecks.InitPort.Alternatives.IteratorAttach
port_definition Std.Iter.attachWith with_native_code with_pinned_visibility
attribute [cbv_opaque, always_inline, inline] Omega.Std.Iter.attachWith
