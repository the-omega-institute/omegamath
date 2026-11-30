module
public import Init.Data.String.Lemmas.Pattern.Split.Basic
public import OmegaInit.Data.String.Lemmas.Pattern.Basic
public import OmegaInit.Data.String.Search
public import OmegaInit.Data.String.Slice

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.String
export _root_.String (split_eq_split_toSlice toList_split_empty)
end Omega.String
namespace Omega.String.Slice
export _root_.String.Slice (toList_splitToSubslice_of_isEmpty toList_split_eq_splitToSubslice toList_split_of_isEmpty)
end Omega.String.Slice
namespace Omega.String.Slice.Pattern
export _root_.String.Slice.Pattern (toList_splitToSubslice_eq_modelSplit)
end Omega.String.Slice.Pattern
namespace Omega.String.Slice.Pattern.Model
export _root_.String.Slice.Pattern.Model (split_endPos)
end Omega.String.Slice.Pattern.Model
