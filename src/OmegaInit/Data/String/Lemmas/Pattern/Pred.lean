module
public import Init.Data.String.Lemmas.Pattern.Pred
public import OmegaInit.Data.String.Lemmas.Pattern.Basic
public import OmegaInit.Data.String.Pattern.Pred
public import OmegaInit.Data.String.Search
public import OmegaInit.Data.String.Slice

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.String.Slice
export _root_.String.Slice (contains_prop_eq_contains_decide find?_prop_eq_find?_decide)
end Omega.String.Slice
namespace Omega.String.Slice.Pattern.Model.CharPred
export _root_.String.Slice.Pattern.Model.CharPred (instLawfulForwardPatternModelForallCharBool instLawfulToForwardSearcherModelForallCharBoolDefaultForwardSearcher instNoPrefixPatternModelForallCharBool instPatternModelForallCharBool instStrictPatternModelForallCharBool isLongestMatchAt_iff isLongestMatch_iff isMatch_iff matchesAt_iff)
end Omega.String.Slice.Pattern.Model.CharPred
namespace Omega.String.Slice.Pattern.Model.CharPred.Decidable
export _root_.String.Slice.Pattern.Model.CharPred.Decidable (instPatternModelForallCharPropOfDecidablePred instStrictPatternModelForallCharProp)
end Omega.String.Slice.Pattern.Model.CharPred.Decidable
namespace Omega.String.Slice.Pos
export _root_.String.Slice.Pos (find?_prop_eq_find?_decide)
end Omega.String.Slice.Pos
