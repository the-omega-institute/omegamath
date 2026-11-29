/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
import OmegaInit.Data.Iterators.Consumers.Collect
public import OmegaInit.Data.Iterators.Consumers.Loop
public import OmegaInit.Data.Iterators.ToIterator
public import OmegaInit.Data.Slice.Basic

port_definition Std.Slice.instToIterator with_native_code
attribute [instance] Omega.Std.Slice.instToIterator
port_definition Std.Slice.Internal.iter with_native_code

port_native_records Std.Slice.SliceSize
port_definition Std.Slice.SliceSize.noConfusionType
port_definition Std.Slice.SliceSize.noConfusion
port_definition Std.Slice.SliceSize.mk.noConfusion
port_definition Std.Slice.SliceSize.ctorIdx with_native_code
port_definition Std.Slice.size with_native_code
port_definition Std.Slice.instForInOfMonadOfToIteratorOfIteratorLoopId with_native_code
attribute [instance] Omega.Std.Slice.instForInOfMonadOfToIteratorOfIteratorLoopId
port_definition Std.Slice.foldlM with_native_code
port_definition Std.Slice.foldl with_native_code

namespace Omega.Std.Slice

/-- Collect the slice when its iterator carries a termination proof. -/
@[nospecialize] public def _finiteToList {γ : Type u} {α β : Type v}
    [Std.ToIterator (Std.Slice γ) Id α β] [Std.Iterator α Id β]
    (s : Std.Slice γ) [Std.Iterators.Finite α Id] : List β :=
  Std.Iter.Total.toList ⟨Internal.iter s⟩

/-- Collect the slice into an array when its iterator carries a termination proof. -/
@[nospecialize] public def _finiteToArray {γ : Type u} {α β : Type v}
    [Std.ToIterator (Std.Slice γ) Id α β] [Std.Iterator α Id β]
    (s : Std.Slice γ) [Std.Iterators.Finite α Id] : Array β :=
  Std.Iter.Total.toArray ⟨Internal.iter s⟩

/-- Collect the slice in reverse order when its iterator carries a termination proof. -/
@[nospecialize] public def _finiteToListRev {γ : Type u} {α β : Type v}
    [Std.ToIterator (Std.Slice γ) Id α β] [Std.Iterator α Id β]
    (s : Std.Slice γ) [Std.Iterators.Finite α Id] : List β :=
  Std.Iter.Total.toListRev ⟨Internal.iter s⟩

end Omega.Std.Slice

/- Open: the unique field of Std.Slice.LawfulSliceSize compares size with
Std.Iter.length at Std.IteratorLoop.defaultImplementation for every slice. Its
parameters supply an iterator and omit a termination proof. LawfulSliceSize.mk,
.lawful, .rec, .recOn, and .casesOn all mention that field in their pinned
types. The private .mk._flat_ctor also requires the original record.
For finite iterators, lawfulSliceSizeIffFiniteLength identifies the original
field with the length of (ToIterator.iter s).ensureTermination.toList. The
length observation for arbitrary iterators, agreeing on every finite slice,
is equivalent to deciding existence of a signal in every Boolean stream
(streamDecisionIffSliceLength). On one nonterminating unit slice, the constant
sizes zero and one both satisfy a law conditional on finiteness. The pinned
field cannot hold for both, since each must equal the same iterator length
(noFiniteOnlySliceSize and noFiniteOnlyLawfulSliceSize). On the Bool-state
iterator of MixedSlice.lawfulSizeAtCompletedState one state stops immediately
and the other skips to itself. The global loop relation fails well-foundedness.
Even at the stopped state the pinned size field refers to the opaque fixpoint.

Std.Slice.toList, .toArray and .toListRev also accept arbitrary iterators.
A total implementation of any one of these three that agrees on every finite
slice decides whether an arbitrary Boolean stream ever returns true, as shown
in OmegaChecks.InitBoundaries.Collector. In the adaptive query model, a terminating
run on an all-false stream would return the same length on an iterator that
stops strictly later. noTerminatingThresholdCounter proves the obstruction and
noTerminatingCollectorOnZero checks the lengths against the official collector.
For arbitrary slices whose iterator represents a partial recursive program,
not_computable_slice_output_length proves that even a total output length
agreeing on every finite slice cannot be computable as a function of the program.
ListSlice.instLawfulSliceSizeTakeListIteratorIdListSliceData and
Subarray.instLawfulSliceSizeSubarrayIteratorSubarrayData both have the full
LawfulSliceSize class as result. On these concrete finite iterators, the size
fields are witnessed by ListSlice.size_eq_length_toList and the symmetry of
Subarray.length_toList. lawfulSliceSizeIffFiniteLength identifies these fields
with the pinned class on the reference backend.

The finite operations _finiteToList, _finiteToArray and _finiteToListRev compute from a termination
witness. ListSlice and Subarray supply that witness for their concrete elements.
The public Std.Slice.Internal.toList_eq_toList_iter and toArray_eq_toArray_iter
transport propositions about concrete slices and finite folds across the opaque
collectors. For indexed subarray reads, Subarray.toList_eq also transports the
length bound to the extracted interval. These proofs require explicit rewriting
when only the public definitions of Init are imported. -/
