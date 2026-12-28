/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Control.Basic
public import OmegaInit.Data.Iterators.Consumers.Monadic.Loop
public import OmegaInit.Data.Iterators.Consumers.Partial
public import OmegaInit.Data.Iterators.Consumers.Total

port_proof Std.Iter.instForIn'._proof_1
port_definition Std.Iter.instForIn' with_native_code
port_definition Std.instForInIterOfMonadOfIteratorLoopId with_native_code
attribute [instance] Omega.Std.instForInIterOfMonadOfIteratorLoopId
port_definition Std.Iter.foldM with_native_code
port_definition Std.Iter.fold with_native_code
port_definition Std.Iter.Partial.instForIn' with_native_code
port_definition Std.instForInPartialOfMonadOfIteratorLoopId with_native_code
attribute [instance] Omega.Std.instForInPartialOfMonadOfIteratorLoopId
port_definition Std.Iter.Total.instForIn' with_native_code
port_definition Std.instForInTotalOfMonadOfIteratorLoopOfFiniteId with_native_code
attribute [instance] Omega.Std.instForInTotalOfMonadOfIteratorLoopOfFiniteId
port_definition Std.instForMIterOfIteratorLoopIdOfMonad with_native_code
attribute [instance] Omega.Std.instForMIterOfIteratorLoopIdOfMonad
port_definition Std.instForMPartialOfIteratorLoopIdOfMonad with_native_code
attribute [instance] Omega.Std.instForMPartialOfIteratorLoopIdOfMonad
port_definition Std.instForMTotalOfMonadOfIteratorLoopOfFiniteId with_native_code
attribute [instance] Omega.Std.instForMTotalOfMonadOfIteratorLoopOfFiniteId
port_definition Std.Iter.Total.foldM with_native_code
port_definition Std.Iter.Total.fold with_native_code
port_definition Std.Iter.anyM with_native_code
port_definition Std.Iter.Total.anyM with_native_code
port_definition Std.Iter.any with_native_code
port_definition Std.Iter.Total.any with_native_code
port_definition Std.Iter.allM with_native_code
port_definition Std.Iter.Total.allM with_native_code
port_definition Std.Iter.all with_native_code
port_definition Std.Iter.Total.all with_native_code
port_private_declaration Std.Iter.findSomeM?.match_1
port_definition Std.Iter.findSomeM? with_native_code
port_definition Std.Iter.Total.findSomeM? with_native_code
port_definition Std.Iter.findSome? with_native_code
port_definition Std.Iter.Total.findSome? with_native_code
port_definition Std.Iter.findM? with_native_code
port_definition Std.Iter.Total.findM? with_native_code
port_definition Std.Iter.find? with_native_code
port_definition Std.Iter.Total.find? with_native_code
port_definition Std.Iter.first? with_native_code
port_definition Std.Iter.Total.first? with_native_code
port_definition Std.Iter.isEmpty with_native_code
port_definition Std.Iter.Total.isEmpty with_native_code
port_definition Std.Iter.length with_native_code
