module
public import Init.Data.String.Lemmas.Pattern.Split.Char
public import OmegaInit.Data.List.SplitOn.Basic
public import OmegaInit.Data.String.Lemmas.Pattern.Char
public import OmegaInit.Data.String.Lemmas.Pattern.Split.Basic
public import OmegaInit.Data.String.Search
public import OmegaInit.Data.String.Slice

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.String
export _root_.String (toList_split_char toList_split_intercalate toList_split_intercalate_beq)
end Omega.String
namespace Omega.String.Slice
export _root_.String.Slice (toList_splitToSubslice_char toList_split_char toList_split_intercalate toList_split_intercalate_beq)
end Omega.String.Slice
namespace Omega.String.Slice.Pattern.Model
export _root_.String.Slice.Pattern.Model (split_char_eq_split_beq)
end Omega.String.Slice.Pattern.Model
