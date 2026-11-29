module
public import Init.Data.Slice.InternalLemmas
public import OmegaInit.Data.Iterators.Consumers.Collect
public import OmegaInit.Data.Slice.Operations

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Std.Slice.Internal
export _root_.Std.Slice.Internal (foldM_iter fold_iter forIn_iter iter_eq_toIteratorIter toArray_eq_toArray_iter toListRev_eq_toListRev_iter toList_eq_toList_iter)
end Omega.Std.Slice.Internal
