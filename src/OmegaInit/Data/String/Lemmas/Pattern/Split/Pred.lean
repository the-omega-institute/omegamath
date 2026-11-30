module
public import Init.Data.String.Lemmas.Pattern.Split.Pred
public import OmegaInit.Data.List.SplitOn.Basic
public import OmegaInit.Data.String.Lemmas.Pattern.Pred
public import OmegaInit.Data.String.Lemmas.Pattern.Split.Basic
public import OmegaInit.Data.String.Search
public import OmegaInit.Data.String.Slice

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.String
export _root_.String (toList_split_bool toList_split_prop)
end Omega.String
namespace Omega.String.Slice
export _root_.String.Slice (toList_splitToSubslice_bool toList_splitToSubslice_prop toList_split_bool toList_split_prop)
end Omega.String.Slice
namespace Omega.String.Slice.Pattern.Model
export _root_.String.Slice.Pattern.Model (split_bool_eq_internal split_eq_split_decide)
end Omega.String.Slice.Pattern.Model
