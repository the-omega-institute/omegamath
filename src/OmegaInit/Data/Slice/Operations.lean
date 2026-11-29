module
public import Init.Data.Slice.Operations
public import OmegaInit.Data.Iterators.Consumers.Loop
public import OmegaInit.Data.Iterators.ToIterator
public import OmegaInit.Data.Slice.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Std.Slice.SliceSize.mk.noConfusion)
end Omega
namespace Omega.Std.Slice
export _root_.Std.Slice (SliceSize foldl foldlM instForInOfMonadOfToIteratorOfIteratorLoopId instToIterator size)
end Omega.Std.Slice
namespace Omega.Std.Slice.Internal
export _root_.Std.Slice.Internal (iter)
end Omega.Std.Slice.Internal
namespace Omega.Std.Slice.SliceSize
export _root_.Std.Slice.SliceSize (casesOn ctorIdx mk noConfusion noConfusionType rec recOn size)
end Omega.Std.Slice.SliceSize

namespace Omega.Std.Slice
public abbrev _finiteToList {γ : Type u} {α β : Type v}
    [_root_.Std.ToIterator (_root_.Std.Slice γ) Id α β] [_root_.Std.Iterator α Id β]
    (s : _root_.Std.Slice γ) [_root_.Std.Iterators.Finite α Id] : List β :=
  _root_.Std.Slice.toList s
public abbrev _finiteToArray {γ : Type u} {α β : Type v}
    [_root_.Std.ToIterator (_root_.Std.Slice γ) Id α β] [_root_.Std.Iterator α Id β]
    (s : _root_.Std.Slice γ) [_root_.Std.Iterators.Finite α Id] : Array β :=
  _root_.Std.Slice.toArray s
public abbrev _finiteToListRev {γ : Type u} {α β : Type v}
    [_root_.Std.ToIterator (_root_.Std.Slice γ) Id α β] [_root_.Std.Iterator α Id β]
    (s : _root_.Std.Slice γ) [_root_.Std.Iterators.Finite α Id] : List β :=
  _root_.Std.Slice.toListRev s
end Omega.Std.Slice
