/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module

prelude
public import OmegaInit.Data.Slice.List.Basic
public import OmegaInit.Data.Iterators.Producers.List
public import OmegaInit.Data.Iterators.Combinators.Take
import all OmegaInit.Data.Range.Polymorphic.Basic
public import OmegaInit.Data.Slice.Operations
public import OmegaInit.Data.ToString.Extra

port_proof ListSlice.instToIterator._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition ListSlice.instToIterator.match_1 with_native_code keeping_private_names with_pinned_visibility
port_definition ListSlice.instToIterator with_native_code keeping_private_names with_pinned_visibility
port_alternative_definition instForInListSliceOfMonad from OmegaChecks.InitPort.Alternatives.FiniteLoop
port_alternative_definition instSliceSizeListSliceData from OmegaChecks.InitPort.Alternatives.IteratorSlice
port_alternative_definition List.instAppendListSlice from OmegaChecks.InitPort.Alternatives.IteratorSlice
port_alternative_definition List.ListSlice.repr from OmegaChecks.InitPort.Alternatives.IteratorSlice
port_definition List.instReprListSlice with_native_code keeping_private_names with_pinned_visibility
port_alternative_definition List.instToStringListSlice from OmegaChecks.InitPort.Alternatives.IteratorSlice

attribute [inline] Omega.ListSlice.instToIterator
attribute [instance] Omega.ListSlice.instToIterator
attribute [instance] Omega.instSliceSizeListSliceData
attribute [instance] Omega.instForInListSliceOfMonad
attribute [instance] Omega.List.instAppendListSlice
attribute [instance] Omega.List.instReprListSlice
attribute [instance] Omega.List.instToStringListSlice
