/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Iterators.PostconditionMonad
public import OmegaInit.Data.Iterators.Consumers.Monadic.Loop

port_native_records Std.Iterators.Types.FilterMap
port_definition Std.Iterators.Types.Map with_native_code with_pinned_visibility
port_definition Std.IterM.InternalCombinators.filterMap with_native_code with_pinned_visibility
port_definition Std.IterM.InternalCombinators.map with_native_code with_pinned_visibility
port_definition Std.IterM.filterMapWithPostcondition with_native_code with_pinned_visibility
port_definition Std.IterM.mapWithPostcondition with_native_code with_pinned_visibility
port_definition Std.IterM.filterWithPostcondition with_native_code with_pinned_visibility
port_definition Std.IterM.filterMapM with_native_code with_pinned_visibility
port_definition Std.IterM.mapM with_native_code with_pinned_visibility
port_definition Std.IterM.filterM with_native_code with_pinned_visibility
port_definition Std.IterM.filterMap with_native_code with_pinned_visibility
port_definition Std.IterM.map with_native_code with_pinned_visibility
port_definition Std.IterM.filter with_native_code with_pinned_visibility

port_inductive Std.Iterators.Types.FilterMap.PlausibleStep
port_definition Std.Iterators.Types.FilterMap.instIterator.match_3 with_native_code with_pinned_visibility
port_definition Std.Iterators.Types.FilterMap.instIterator.match_1 with_native_code with_pinned_visibility
port_proof Std.Iterators.Types.FilterMap.instIterator._proof_5
port_proof Std.Iterators.Types.FilterMap.instIterator._proof_6
port_proof Std.Iterators.Types.FilterMap.instIterator._proof_7
port_definition Std.Iterators.Types.FilterMap.instIterator with_native_code with_pinned_visibility
port_definition Std.Iterators.Types.Map.instIterator._aux_1 with_native_code with_pinned_visibility
port_definition Std.Iterators.Types.Map.instIterator._aux_3 with_native_code with_pinned_visibility
port_definition Std.Iterators.Types.Map.instIterator with_native_code with_pinned_visibility

attribute [instance] Omega.Std.Iterators.Types.FilterMap.instIterator Omega.Std.Iterators.Types.Map.instIterator
