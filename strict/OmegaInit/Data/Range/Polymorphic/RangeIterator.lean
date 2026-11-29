/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Range.Polymorphic.PRange
public import OmegaInit.Data.Iterators.Consumers.Monadic.Access
public import OmegaInit.Data.Iterators.Consumers.Monadic.Loop

port_native_records Std.Rxc.Iterator
port_native_records Std.Rxo.Iterator
port_native_records Std.Rxi.Iterator

attribute [unbox] Omega.Std.Rxc.Iterator Omega.Std.Rxo.Iterator Omega.Std.Rxi.Iterator
