module
public import Init.Data.String.Lemmas.Pattern.Find.Char
public import OmegaInit.Data.String.Lemmas.Splits
public import OmegaInit.Data.String.Search
public import OmegaInit.Data.String.Slice

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.String
export _root_.String (contains_char_eq contains_char_eq_contains_beq find?_char_eq_find?_beq find?_char_eq_some_iff find?_char_eq_some_iff_splits)
end Omega.String
namespace Omega.String.Pos
export _root_.String.Pos (find?_char_eq_find?_beq find?_char_eq_none_iff find?_char_eq_none_iff_not_mem_of_splits find?_char_eq_some_iff find?_char_eq_some_iff_splits)
end Omega.String.Pos
namespace Omega.String.Slice
export _root_.String.Slice (contains_char_eq find?_char_eq_some_iff find?_char_eq_some_iff_splits)
end Omega.String.Slice
namespace Omega.String.Slice.Pos
export _root_.String.Slice.Pos (find?_char_eq_none_iff find?_char_eq_none_iff_not_mem_of_splits find?_char_eq_some_iff find?_char_eq_some_iff_splits)
end Omega.String.Slice.Pos
