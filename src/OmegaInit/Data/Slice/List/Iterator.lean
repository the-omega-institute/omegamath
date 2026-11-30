module
public import Init.Data.Slice.List.Iterator
public import OmegaInit.Data.Iterators.Combinators.Take
public import OmegaInit.Data.Iterators.Producers.List
public import OmegaInit.Data.Slice.List.Basic
public import OmegaInit.Data.Slice.Operations
public import OmegaInit.Data.ToString.Extra

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (ListSlice.instToIterator ListSlice.instToIterator.match_1 instForInListSliceOfMonad instSliceSizeListSliceData)
end Omega
namespace Omega.List
export _root_.List (instAppendListSlice instReprListSlice instToStringListSlice)
end Omega.List
namespace Omega.List.ListSlice
export _root_.List.ListSlice (repr)
end Omega.List.ListSlice
