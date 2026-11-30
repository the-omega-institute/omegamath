module
public import Init.Data.String.Lemmas.Pattern.Char
public import OmegaInit.Data.String.Lemmas.Pattern.Basic
public import OmegaInit.Data.String.Lemmas.Pattern.Pred
public import OmegaInit.Data.String.Pattern.Char
public import OmegaInit.Data.String.Search
public import OmegaInit.Data.String.Slice

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.String.Slice
export _root_.String.Slice (contains_char_eq_contains_beq find?_char_eq_find?_beq)
end Omega.String.Slice
namespace Omega.String.Slice.Pattern.Model.Char
export _root_.String.Slice.Pattern.Model.Char (instLawfulToForwardSearcherModelCharDefaultForwardSearcherForallBoolBeq instNoPrefixPatternModelChar instPatternModelChar instStrictPatternModelChar isLongestMatchAt_iff isLongestMatchAt_iff_isLongestMatchAt_beq isLongestMatch_iff isLongestMatch_iff_isLongestMatch_beq isMatch_iff isMatch_iff_isMatch_beq isValidSearchFrom_iff_isValidSearchFrom_beq matchesAt_iff)
end Omega.String.Slice.Pattern.Model.Char
namespace Omega.String.Slice.Pos
export _root_.String.Slice.Pos (find?_char_eq_find?_beq)
end Omega.String.Slice.Pos
