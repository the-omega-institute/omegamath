module
public import Init.Data.Slice.Operations
public import OmegaBuild.Finite.Slice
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
export OmegaBuild.Finite.Slice (_finiteToArray _finiteToList _finiteToListRev)
end Omega.Std.Slice
