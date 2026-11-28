/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Iterators.Basic

port_native_records Std.ToIterator
port_definition Std.ToIterator.noConfusionType
port_definition Std.ToIterator.noConfusion
port_definition Std.ToIterator.mk.noConfusion
port_definition Std.ToIterator.ctorIdx with_native_code
port_definition Std.ToIterator.iterM with_native_code
port_definition Std.ToIterator.iter with_native_code
port_definition Std.ToIterator.ofM with_native_code
port_definition Std.ToIterator.of with_native_code
port_proof Std.ToIterator.iterM_eq
port_proof Std.ToIterator.iter_eq
