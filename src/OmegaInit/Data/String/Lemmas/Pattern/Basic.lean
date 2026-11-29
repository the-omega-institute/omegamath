module
public import Init.Data.String.Lemmas.Pattern.Basic
public import OmegaInit.Data.String.Pattern.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.String.Slice.Pattern.Model
export _root_.String.Slice.Pattern.Model (IsMatch IsRevMatch PatternModel StrictPatternModel isMatch_iff isRevMatch_iff not_matches_empty)
end Omega.String.Slice.Pattern.Model
namespace Omega.String.Slice.Pattern.Model.IsMatch
export _root_.String.Slice.Pattern.Model.IsMatch (casesOn matches_copy mk rec recOn)
end Omega.String.Slice.Pattern.Model.IsMatch
namespace Omega.String.Slice.Pattern.Model.IsRevMatch
export _root_.String.Slice.Pattern.Model.IsRevMatch (casesOn matches_copy mk rec recOn)
end Omega.String.Slice.Pattern.Model.IsRevMatch
namespace Omega.String.Slice.Pattern.Model.PatternModel
export _root_.String.Slice.Pattern.Model.PatternModel (Matches casesOn mk rec recOn)
end Omega.String.Slice.Pattern.Model.PatternModel
namespace Omega.String.Slice.Pattern.Model.StrictPatternModel
export _root_.String.Slice.Pattern.Model.StrictPatternModel (casesOn mk not_matches_empty rec recOn)
end Omega.String.Slice.Pattern.Model.StrictPatternModel
