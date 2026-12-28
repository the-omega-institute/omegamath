module
public import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
public import OmegaInit.Data.String.Lemmas.Pattern.String.Basic
public import OmegaInit.Data.String.Pattern.String
public import OmegaInit.Data.String.Search
public import OmegaInit.Data.String.Slice

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.String.Slice
export _root_.String.Slice (contains_string_eq_contains_toSlice find?_string_eq_find?_toSlice)
end Omega.String.Slice
namespace Omega.String.Slice.Pattern.Model.ForwardSliceSearcher
export _root_.String.Slice.Pattern.Model.ForwardSliceSearcher (lawfulToForwardSearcherModel toList_atEnd_eq toList_emptyAt_eq toList_emptyBefore_eq toSearcher_of_isEmpty)
end Omega.String.Slice.Pattern.Model.ForwardSliceSearcher
namespace Omega.String.Slice.Pattern.Model.ForwardStringSearcher
export _root_.String.Slice.Pattern.Model.ForwardStringSearcher (lawfulToForwardSearcherModel toSearcher_empty)
end Omega.String.Slice.Pattern.Model.ForwardStringSearcher
namespace Omega.String.Slice.Pos
export _root_.String.Slice.Pos (find?_string_eq_find?_toSlice)
end Omega.String.Slice.Pos
