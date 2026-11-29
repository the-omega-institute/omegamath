/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henrik Böving, Markus Himmel
-/
module

prelude
public import OmegaInit.Data.Iterators.Consumers.Monadic.Loop
public import OmegaInit.Data.String.Defs
public import OmegaInit.Data.String.Basic

port_inductive String.Slice.Pattern.SearchStep
port_private_declaration String.Slice.Pattern.SearchStep.startPos.match_1 by_constructive_rules keeping_private_names
port_definition String.Slice.Pattern.SearchStep.startPos with_native_code keeping_private_names with_pinned_visibility
port_proof String.Slice.Pattern.SearchStep.startPos_rejected by_reflexivity with_pinned_visibility
port_proof String.Slice.Pattern.SearchStep.startPos_matched by_reflexivity with_pinned_visibility
port_definition String.Slice.Pattern.SearchStep.endPos with_native_code keeping_private_names with_pinned_visibility
port_proof String.Slice.Pattern.SearchStep.endPos_rejected by_reflexivity with_pinned_visibility
port_proof String.Slice.Pattern.SearchStep.endPos_matched by_reflexivity with_pinned_visibility

port_private_declaration String.Slice.Pattern.SearchStep.ofSliceFrom.match_1 by_constructive_rules keeping_private_names
port_definition String.Slice.Pattern.SearchStep.ofSliceFrom with_native_code keeping_private_names with_pinned_visibility
port_proof String.Slice.Pattern.SearchStep.startPos_ofSliceFrom by_constructive_rules keeping_private_names with_pinned_visibility
port_proof String.Slice.Pattern.SearchStep.endPos_ofSliceFrom by_constructive_rules keeping_private_names with_pinned_visibility

port_native_records String.Slice.Pattern.ForwardPattern
port_prop_record String.Slice.Pattern.LawfulForwardPattern
port_prop_record String.Slice.Pattern.StrictForwardPattern
port_native_records String.Slice.Pattern.ToForwardSearcher
port_native_records String.Slice.Pattern.ToForwardSearcher.DefaultForwardSearcher
port_definition String.Slice.Pattern.ToForwardSearcher.DefaultForwardSearcher.iter with_native_code keeping_private_names with_pinned_visibility
port_definition String.Slice.Pattern.ToForwardSearcher.instInhabitedDefaultForwardSearcher.default with_native_code keeping_private_names with_pinned_visibility
port_definition String.Slice.Pattern.ToForwardSearcher.instInhabitedDefaultForwardSearcher with_native_code keeping_private_names with_pinned_visibility
attribute [instance] Omega.String.Slice.Pattern.ToForwardSearcher.instInhabitedDefaultForwardSearcher
attribute [inline] Omega.String.Slice.Pattern.ToForwardSearcher.DefaultForwardSearcher.iter

namespace Omega.String.Slice.Pattern.ToForwardSearcher
@[inline, instance_reducible] public def defaultImplementation {ρ : Type} (pat : ρ) [ForwardPattern pat] :
    ToForwardSearcher pat (DefaultForwardSearcher pat) where
  toSearcher := DefaultForwardSearcher.iter pat
end Omega.String.Slice.Pattern.ToForwardSearcher

port_native_records String.Slice.Pattern.BackwardPattern
port_prop_record String.Slice.Pattern.LawfulBackwardPattern
port_prop_record String.Slice.Pattern.StrictBackwardPattern
port_native_records String.Slice.Pattern.ToBackwardSearcher
port_native_records String.Slice.Pattern.ToBackwardSearcher.DefaultBackwardSearcher
port_definition String.Slice.Pattern.ToBackwardSearcher.DefaultBackwardSearcher.iter with_native_code keeping_private_names with_pinned_visibility
port_definition String.Slice.Pattern.ToBackwardSearcher.instInhabitedDefaultBackwardSearcher.default with_native_code keeping_private_names with_pinned_visibility
port_definition String.Slice.Pattern.ToBackwardSearcher.instInhabitedDefaultBackwardSearcher with_native_code keeping_private_names with_pinned_visibility
attribute [instance] Omega.String.Slice.Pattern.ToBackwardSearcher.instInhabitedDefaultBackwardSearcher
attribute [inline] Omega.String.Slice.Pattern.ToBackwardSearcher.DefaultBackwardSearcher.iter

namespace Omega.String.Slice.Pattern.ToBackwardSearcher
@[inline, instance_reducible] public def defaultImplementation {ρ : Type} (pat : ρ) [BackwardPattern pat] :
    ToBackwardSearcher pat (DefaultBackwardSearcher pat) where
  toSearcher := DefaultBackwardSearcher.iter pat
end Omega.String.Slice.Pattern.ToBackwardSearcher
