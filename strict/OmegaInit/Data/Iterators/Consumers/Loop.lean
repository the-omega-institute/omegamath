/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Control.Basic
public import OmegaInit.Data.Iterators.Consumers.Monadic.Loop

port_proof Std.Iter.instForIn'._proof_1
port_definition Std.Iter.instForIn' with_native_code
port_definition Std.instForInIterOfMonadOfIteratorLoopId with_native_code
attribute [instance] Omega.Std.instForInIterOfMonadOfIteratorLoopId
port_definition Std.Iter.foldM with_native_code
port_definition Std.Iter.fold with_native_code
