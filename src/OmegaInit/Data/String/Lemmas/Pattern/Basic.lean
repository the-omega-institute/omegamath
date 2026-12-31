module
public import Init.Data.String.Lemmas.Pattern.Basic
public import OmegaInit.Data.Iterators.Consumers.Collect
public import OmegaInit.Data.String.Lemmas.Basic
public import OmegaInit.Data.String.Lemmas.Splits
public import OmegaInit.Data.String.Pattern.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Std.IterM.toIter.eq_1 String.Slice.Pattern.Model.PatternModel.mk.noConfusion)
end Omega
namespace Omega.String.Slice.Pattern.Model
export _root_.String.Slice.Pattern.Model (IsLongestMatch IsLongestMatchAt IsLongestMatchAtChain IsLongestRevMatch IsLongestRevMatchAt IsLongestRevMatchAtChain IsMatch IsRevMatch IsValidRevSearchFrom IsValidSearchFrom LawfulBackwardPatternModel LawfulForwardPatternModel LawfulToForwardSearcherModel MatchesAt NoPrefixPatternModel NoSuffixPatternModel PatternModel RevMatchesAt StrictPatternModel isLongestMatchAtChain_of_ofSliceTo isLongestMatchAt_cast_iff isLongestMatchAt_iff isLongestMatchAt_iff_isLongestMatchAt_ofSliceFrom isLongestMatchAt_of_ofSliceTo isLongestMatchAt_startPos_iff isLongestMatch_cast_iff isLongestMatch_iff isLongestMatch_iff_isLongestMatchAt_ofSliceFrom isLongestMatch_iff_isMatch isLongestMatch_of_ofSliceTo isLongestRevMatchAtChain_of_ofSliceFrom isLongestRevMatchAt_cast_iff isLongestRevMatchAt_endPos_iff isLongestRevMatchAt_iff isLongestRevMatchAt_iff_isLongestRevMatchAt_ofSliceTo isLongestRevMatchAt_of_ofSliceFrom isLongestRevMatch_cast_iff isLongestRevMatch_iff isLongestRevMatch_iff_isLongestRevMatchAt_ofSliceTo isLongestRevMatch_iff_isRevMatch isLongestRevMatch_of_ofSliceFrom isMatch_cast_iff isMatch_iff isMatch_iff_exists_splits isMatch_ofSliceTo_iff isMatch_sliceTo_iff isRevMatch_cast_iff isRevMatch_iff isRevMatch_iff_exists_splits isRevMatch_ofSliceFrom_iff isRevMatch_sliceFrom_iff isValidRevSearchFrom_cast_iff isValidSearchFrom_cast_iff matchesAt_cast_iff matchesAt_iff_exists_isLongestMatch matchesAt_iff_exists_isLongestMatchAt matchesAt_iff_matchesAt_ofSliceFrom not_isLongestMatchAt_self not_isLongestMatch_startPos not_isLongestRevMatchAt_self not_isLongestRevMatch_endPos not_matchesAt_endPos not_matches_empty not_revMatchesAt_startPos revMatchesAt_cast_iff revMatchesAt_iff_exists_isLongestRevMatch revMatchesAt_iff_exists_isLongestRevMatchAt revMatchesAt_iff_revMatchesAt_ofSliceTo)
end Omega.String.Slice.Pattern.Model
namespace Omega.String.Slice.Pattern.Model.IsLongestMatch
export _root_.String.Slice.Pattern.Model.IsLongestMatch (casesOn eq isLongestMatchAt_ofSliceFrom isMatch le_of_isMatch mk ne_startPos not_isMatch of_eq rec recOn sliceTo)
end Omega.String.Slice.Pattern.Model.IsLongestMatch
namespace Omega.String.Slice.Pattern.Model.IsLongestMatchAt
export _root_.String.Slice.Pattern.Model.IsLongestMatchAt (casesOn eq isLongestMatch_sliceFrom le lt matchesAt matches_slice mk ne of_eq rec recOn sliceTo)
end Omega.String.Slice.Pattern.Model.IsLongestMatchAt
namespace Omega.String.Slice.Pattern.Model.IsLongestMatchAtChain
export _root_.String.Slice.Pattern.Model.IsLongestMatchAtChain (casesOn cons eq_of_isLongestMatchAt_self le nil rec recOn sliceTo)
end Omega.String.Slice.Pattern.Model.IsLongestMatchAtChain
namespace Omega.String.Slice.Pattern.Model.IsLongestRevMatch
export _root_.String.Slice.Pattern.Model.IsLongestRevMatch (casesOn eq isLongestRevMatchAt_ofSliceTo isRevMatch le_of_isRevMatch mk ne_endPos not_isRevMatch of_eq rec recOn sliceFrom)
end Omega.String.Slice.Pattern.Model.IsLongestRevMatch
namespace Omega.String.Slice.Pattern.Model.IsLongestRevMatchAt
export _root_.String.Slice.Pattern.Model.IsLongestRevMatchAt (casesOn eq isLongestRevMatch_sliceTo le lt matches_slice mk ne of_eq rec recOn revMatchesAt sliceFrom)
end Omega.String.Slice.Pattern.Model.IsLongestRevMatchAt
namespace Omega.String.Slice.Pattern.Model.IsLongestRevMatchAtChain
export _root_.String.Slice.Pattern.Model.IsLongestRevMatchAtChain (casesOn cons eq_of_isLongestRevMatchAt_self le nil rec recOn sliceFrom)
end Omega.String.Slice.Pattern.Model.IsLongestRevMatchAtChain
namespace Omega.String.Slice.Pattern.Model.IsMatch
export _root_.String.Slice.Pattern.Model.IsMatch (casesOn matches_copy mk ne_startPos rec recOn)
end Omega.String.Slice.Pattern.Model.IsMatch
namespace Omega.String.Slice.Pattern.Model.IsRevMatch
export _root_.String.Slice.Pattern.Model.IsRevMatch (casesOn matches_copy mk ne_endPos rec recOn)
end Omega.String.Slice.Pattern.Model.IsRevMatch
namespace Omega.String.Slice.Pattern.Model.IsValidRevSearchFrom
export _root_.String.Slice.Pattern.Model.IsValidRevSearchFrom (casesOn matched matched_of_eq mismatched mismatched_of_eq rec recOn startPos startPos_of_eq)
end Omega.String.Slice.Pattern.Model.IsValidRevSearchFrom
namespace Omega.String.Slice.Pattern.Model.IsValidSearchFrom
export _root_.String.Slice.Pattern.Model.IsValidSearchFrom (casesOn endPos endPos_of_eq matched matched_of_eq mismatched mismatched_of_eq rec recOn)
end Omega.String.Slice.Pattern.Model.IsValidSearchFrom
namespace Omega.String.Slice.Pattern.Model.LawfulBackwardPatternModel
export _root_.String.Slice.Pattern.Model.LawfulBackwardPatternModel (casesOn mk rec recOn skipSuffix?_eq_none_iff skipSuffix?_eq_some_iff skipSuffix?_sliceTo_eq_none_iff toLawfulBackwardPattern)
end Omega.String.Slice.Pattern.Model.LawfulBackwardPatternModel
namespace Omega.String.Slice.Pattern.Model.LawfulForwardPatternModel
export _root_.String.Slice.Pattern.Model.LawfulForwardPatternModel (casesOn mk rec recOn skipPrefix?_eq_none_iff skipPrefix?_eq_some_iff skipPrefix?_sliceFrom_eq_none_iff toLawfulForwardPattern)
end Omega.String.Slice.Pattern.Model.LawfulForwardPatternModel
namespace Omega.String.Slice.Pattern.Model.LawfulToForwardSearcherModel
export _root_.String.Slice.Pattern.Model.LawfulToForwardSearcherModel (casesOn defaultImplementation isValidSearchFrom_toList mk rec recOn)
end Omega.String.Slice.Pattern.Model.LawfulToForwardSearcherModel
namespace Omega.String.Slice.Pattern.Model.MatchesAt
export _root_.String.Slice.Pattern.Model.MatchesAt (casesOn exists_isLongestMatchAt mk rec recOn)
end Omega.String.Slice.Pattern.Model.MatchesAt
namespace Omega.String.Slice.Pattern.Model.NoPrefixPatternModel
export _root_.String.Slice.Pattern.Model.NoPrefixPatternModel (casesOn eq_empty mk of_length_toList_eq rec recOn)
end Omega.String.Slice.Pattern.Model.NoPrefixPatternModel
namespace Omega.String.Slice.Pattern.Model.NoSuffixPatternModel
export _root_.String.Slice.Pattern.Model.NoSuffixPatternModel (casesOn eq_empty mk of_length_toList_eq rec recOn)
end Omega.String.Slice.Pattern.Model.NoSuffixPatternModel
namespace Omega.String.Slice.Pattern.Model.PatternModel
export _root_.String.Slice.Pattern.Model.PatternModel (Matches casesOn ctorIdx mk noConfusion noConfusionType rec recOn)
end Omega.String.Slice.Pattern.Model.PatternModel
namespace Omega.String.Slice.Pattern.Model.RevMatchesAt
export _root_.String.Slice.Pattern.Model.RevMatchesAt (casesOn exists_isLongestRevMatchAt mk rec recOn)
end Omega.String.Slice.Pattern.Model.RevMatchesAt
namespace Omega.String.Slice.Pattern.Model.StrictPatternModel
export _root_.String.Slice.Pattern.Model.StrictPatternModel (casesOn mk not_matches_empty rec recOn)
end Omega.String.Slice.Pattern.Model.StrictPatternModel
