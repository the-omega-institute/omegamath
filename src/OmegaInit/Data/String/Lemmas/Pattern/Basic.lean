module
public import Init.Data.String.Lemmas.Pattern.Basic
public import OmegaInit.Data.Iterators.Consumers.Collect
public import OmegaInit.Data.String.Lemmas.Basic
public import OmegaInit.Data.String.Lemmas.Splits
public import OmegaInit.Data.String.Pattern.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.String.Slice.Pattern.Model
export _root_.String.Slice.Pattern.Model (IsLongestMatch IsLongestMatchAt IsLongestMatchAtChain IsLongestRevMatch IsLongestRevMatchAt IsLongestRevMatchAtChain IsMatch IsRevMatch IsValidRevSearchFrom IsValidSearchFrom LawfulBackwardPatternModel LawfulForwardPatternModel LawfulToForwardSearcherModel MatchesAt NoPrefixPatternModel NoSuffixPatternModel PatternModel RevMatchesAt StrictPatternModel isLongestMatchAt_iff isLongestMatchAt_iff_isLongestMatchAt_ofSliceFrom isLongestMatch_iff isLongestMatch_iff_isMatch isLongestRevMatchAt_iff isLongestRevMatch_iff isLongestRevMatch_iff_isRevMatch isMatch_iff isMatch_iff_exists_splits isRevMatch_iff isRevMatch_iff_exists_splits matchesAt_iff_exists_isLongestMatchAt matchesAt_iff_matchesAt_ofSliceFrom not_matchesAt_endPos not_matches_empty revMatchesAt_iff_exists_isLongestRevMatchAt)
end Omega.String.Slice.Pattern.Model
namespace Omega.String.Slice.Pattern.Model.IsLongestMatch
export _root_.String.Slice.Pattern.Model.IsLongestMatch (casesOn isMatch mk ne_startPos not_isMatch rec recOn)
end Omega.String.Slice.Pattern.Model.IsLongestMatch
namespace Omega.String.Slice.Pattern.Model.IsLongestMatchAt
export _root_.String.Slice.Pattern.Model.IsLongestMatchAt (casesOn isLongestMatch_sliceFrom le lt matchesAt mk rec recOn)
end Omega.String.Slice.Pattern.Model.IsLongestMatchAt
namespace Omega.String.Slice.Pattern.Model.IsLongestMatchAtChain
export _root_.String.Slice.Pattern.Model.IsLongestMatchAtChain (casesOn cons le nil rec recOn)
end Omega.String.Slice.Pattern.Model.IsLongestMatchAtChain
namespace Omega.String.Slice.Pattern.Model.IsLongestRevMatch
export _root_.String.Slice.Pattern.Model.IsLongestRevMatch (casesOn isRevMatch mk not_isRevMatch rec recOn)
end Omega.String.Slice.Pattern.Model.IsLongestRevMatch
namespace Omega.String.Slice.Pattern.Model.IsLongestRevMatchAt
export _root_.String.Slice.Pattern.Model.IsLongestRevMatchAt (casesOn isLongestRevMatch_sliceTo le mk rec recOn)
end Omega.String.Slice.Pattern.Model.IsLongestRevMatchAt
namespace Omega.String.Slice.Pattern.Model.IsLongestRevMatchAtChain
export _root_.String.Slice.Pattern.Model.IsLongestRevMatchAtChain (casesOn cons le nil rec recOn)
end Omega.String.Slice.Pattern.Model.IsLongestRevMatchAtChain
namespace Omega.String.Slice.Pattern.Model.IsMatch
export _root_.String.Slice.Pattern.Model.IsMatch (casesOn matches_copy mk ne_startPos rec recOn)
end Omega.String.Slice.Pattern.Model.IsMatch
namespace Omega.String.Slice.Pattern.Model.IsRevMatch
export _root_.String.Slice.Pattern.Model.IsRevMatch (casesOn matches_copy mk rec recOn)
end Omega.String.Slice.Pattern.Model.IsRevMatch
namespace Omega.String.Slice.Pattern.Model.IsValidRevSearchFrom
export _root_.String.Slice.Pattern.Model.IsValidRevSearchFrom (casesOn matched mismatched rec recOn startPos)
end Omega.String.Slice.Pattern.Model.IsValidRevSearchFrom
namespace Omega.String.Slice.Pattern.Model.IsValidSearchFrom
export _root_.String.Slice.Pattern.Model.IsValidSearchFrom (casesOn endPos matched mismatched rec recOn)
end Omega.String.Slice.Pattern.Model.IsValidSearchFrom
namespace Omega.String.Slice.Pattern.Model.LawfulBackwardPatternModel
export _root_.String.Slice.Pattern.Model.LawfulBackwardPatternModel (casesOn mk rec recOn skipSuffix?_eq_some_iff toLawfulBackwardPattern)
end Omega.String.Slice.Pattern.Model.LawfulBackwardPatternModel
namespace Omega.String.Slice.Pattern.Model.LawfulForwardPatternModel
export _root_.String.Slice.Pattern.Model.LawfulForwardPatternModel (casesOn mk rec recOn skipPrefix?_eq_some_iff toLawfulForwardPattern)
end Omega.String.Slice.Pattern.Model.LawfulForwardPatternModel
namespace Omega.String.Slice.Pattern.Model.LawfulToForwardSearcherModel
export _root_.String.Slice.Pattern.Model.LawfulToForwardSearcherModel (casesOn isValidSearchFrom_toList mk rec recOn)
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
export _root_.String.Slice.Pattern.Model.PatternModel (Matches casesOn mk rec recOn)
end Omega.String.Slice.Pattern.Model.PatternModel
namespace Omega.String.Slice.Pattern.Model.RevMatchesAt
export _root_.String.Slice.Pattern.Model.RevMatchesAt (casesOn exists_isLongestRevMatchAt mk rec recOn)
end Omega.String.Slice.Pattern.Model.RevMatchesAt
namespace Omega.String.Slice.Pattern.Model.StrictPatternModel
export _root_.String.Slice.Pattern.Model.StrictPatternModel (casesOn mk not_matches_empty rec recOn)
end Omega.String.Slice.Pattern.Model.StrictPatternModel
