/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Slice.Operations
import all OmegaInit.Data.Slice.Operations
public import OmegaInit.Data.Iterators.Consumers.Collect

port_proof Std.Slice.Internal.iter_eq_toIteratorIter
port_proof Std.Slice.Internal.forIn_iter
port_proof Std.Slice.Internal.fold_iter
port_proof Std.Slice.Internal.foldM_iter

namespace Omega.Std.Slice.Internal

variable {γ : Type u} {α β : Type v}

public theorem toArray_eq_toArray_iter {s : Std.Slice γ} [Std.ToIterator (Std.Slice γ) Id α β]
    [Std.Iterator α Id β] [Std.Iterators.Finite α Id] :
    Eq (_finiteToArray s) (Std.Iter.Total.toArray ⟨iter s⟩) := Eq.refl _

public theorem toList_eq_toList_iter {s : Std.Slice γ} [Std.ToIterator (Std.Slice γ) Id α β]
    [Std.Iterator α Id β] [Std.Iterators.Finite α Id] :
    Eq (_finiteToList s) (Std.Iter.Total.toList ⟨iter s⟩) := Eq.refl _

public theorem toListRev_eq_toListRev_iter {s : Std.Slice γ} [Std.ToIterator (Std.Slice γ) Id α β]
    [Std.Iterator α Id β] [Std.Iterators.Finite α Id] :
    Eq (_finiteToListRev s) (Std.Iter.Total.toListRev ⟨iter s⟩) := Eq.refl _

end Omega.Std.Slice.Internal

/- Internal.size_eq_length_iter requires the upstream LawfulSliceSize field,
which assigns an unrestricted default loop length to every slice. -/

port_defeq_tags
