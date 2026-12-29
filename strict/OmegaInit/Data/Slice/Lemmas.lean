/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module

prelude
public import OmegaInit.Data.Slice.Operations
import all OmegaInit.Data.Slice.Operations
import OmegaInit.Data.Iterators.Lemmas.Consumers
public import OmegaInit.Data.List.Control
public import OmegaInit.Data.Iterators.Consumers.Collect
import OmegaInit.Data.Slice.InternalLemmas

port_proof Std.Slice.Internal.foldlM_iter by_reflexivity with_pinned_visibility
port_proof Std.Slice.Internal.foldl_iter by_reflexivity with_pinned_visibility

/- The following original types use the unrestricted collectors Std.Slice.toList
or Std.Slice.toArray. Their finite consumers are defined in Data.Slice.Operations.
Std.Slice.forIn_toList
Std.Slice.forIn_toArray
Std.Slice.foldlM_toList
Std.Slice.foldlM_toArray
Std.Slice.foldl_toList
Std.Slice.foldl_toArray

The three size laws also require Std.Slice.LawfulSliceSize. Its field measures
arbitrary iterators using the unrestricted loop. The reverse-list law uses
Std.Slice.toListRev. The class and collector boundaries are in Data.Slice.Operations.
Std.Slice.size_toArray_eq_size
Std.Slice.length_toList_eq_size
Std.Slice.length_toListRev_eq_size -/
