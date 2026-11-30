module
public import Init.Data.String.Lemmas.Pattern.String.ForwardPattern
public import OmegaInit.Data.String.Lemmas.Pattern.String.Basic
public import OmegaInit.Data.String.Pattern.String
public import OmegaInit.Data.String.Slice

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (String.Slice.Pattern.Internal.memcmpSlice.congr_simp)
end Omega
namespace Omega.String.Slice
export _root_.String.Slice (all_string_eq_all_toSlice dropEndWhile_string_eq_dropEndWhile_toSlice dropPrefix?_string_eq_dropPrefix?_toSlice dropPrefix_string_eq_dropPrefix_toSlice dropSuffix?_string_eq_dropSuffix?_toSlice dropSuffix_string_eq_dropSuffix_toSlice dropWhile_string_eq_dropWhile_toSlice endsWith_string_eq_endsWith_toSlice revAll_string_eq_revAll_toSlice skipPrefix?_string_eq_skipPrefix?_toSlice skipPrefixWhile_string_eq_skipPrefixWhile_toSlice skipSuffix?_string_eq_skipSuffix?_toSlice skipSuffixWhile_string_eq_skipSuffixWhile_toSlice startsWith_string_eq_startsWith_toSlice takeEndWhile_string_eq_takeEndWhile_toSlice takeWhile_string_eq_takeWhile_toSlice)
end Omega.String.Slice
namespace Omega.String.Slice.Pattern.BackwardPattern
export _root_.String.Slice.Pattern.BackwardPattern (skipSuffix?_string_eq_skipSuffix?_toSlice)
end Omega.String.Slice.Pattern.BackwardPattern
namespace Omega.String.Slice.Pattern.BackwardSliceSearcher
export _root_.String.Slice.Pattern.BackwardSliceSearcher (endsWith_of_isEmpty skipSuffix?_of_isEmpty)
end Omega.String.Slice.Pattern.BackwardSliceSearcher
namespace Omega.String.Slice.Pattern.ForwardPattern
export _root_.String.Slice.Pattern.ForwardPattern (skipPrefix?_string_eq_skipPrefix?_toSlice)
end Omega.String.Slice.Pattern.ForwardPattern
namespace Omega.String.Slice.Pattern.ForwardSliceSearcher
export _root_.String.Slice.Pattern.ForwardSliceSearcher (skipPrefix?_of_isEmpty startsWith_of_isEmpty)
end Omega.String.Slice.Pattern.ForwardSliceSearcher
namespace Omega.String.Slice.Pattern.Model.BackwardSliceSearcher
export _root_.String.Slice.Pattern.Model.BackwardSliceSearcher (instLawfulBackwardPatternModel)
end Omega.String.Slice.Pattern.Model.BackwardSliceSearcher
namespace Omega.String.Slice.Pattern.Model.BackwardStringSearcher
export _root_.String.Slice.Pattern.Model.BackwardStringSearcher (instLawfulBackwardPatternModel)
end Omega.String.Slice.Pattern.Model.BackwardStringSearcher
namespace Omega.String.Slice.Pattern.Model.ForwardSliceSearcher
export _root_.String.Slice.Pattern.Model.ForwardSliceSearcher (instLawfulForwardPatternModel)
end Omega.String.Slice.Pattern.Model.ForwardSliceSearcher
namespace Omega.String.Slice.Pattern.Model.ForwardStringSearcher
export _root_.String.Slice.Pattern.Model.ForwardStringSearcher (instLawfulForwardPatternModel)
end Omega.String.Slice.Pattern.Model.ForwardStringSearcher
namespace Omega.String.Slice.Pos
export _root_.String.Slice.Pos (revSkip?_string_eq_revSkip?_toSlice revSkipWhile_string_eq_revSkipWhile_toSlice skip?_string_eq_skip?_toSlice skipWhile_string_eq_skipWhile_toSlice)
end Omega.String.Slice.Pos
