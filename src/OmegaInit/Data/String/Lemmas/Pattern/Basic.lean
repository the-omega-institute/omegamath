module
public import Init.Data.String.Lemmas.Pattern.Basic
public import OmegaInit.Data.String.Pattern.Basic
public import OmegaInit.Data.String.Slice

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.String.Slice.Pattern.Model
export _root_.String.Slice.Pattern.Model (IsLongestMatch IsLongestRevMatch IsMatch IsRevMatch LawfulBackwardPatternModel LawfulForwardPatternModel PatternModel StrictPatternModel isLongestMatch_iff isLongestRevMatch_iff isMatch_iff isRevMatch_iff not_matches_empty)
end Omega.String.Slice.Pattern.Model
namespace Omega.String.Slice.Pattern.Model.IsLongestMatch
export _root_.String.Slice.Pattern.Model.IsLongestMatch (casesOn isMatch mk not_isMatch rec recOn)
end Omega.String.Slice.Pattern.Model.IsLongestMatch
namespace Omega.String.Slice.Pattern.Model.IsLongestRevMatch
export _root_.String.Slice.Pattern.Model.IsLongestRevMatch (casesOn isRevMatch mk not_isRevMatch rec recOn)
end Omega.String.Slice.Pattern.Model.IsLongestRevMatch
namespace Omega.String.Slice.Pattern.Model.IsMatch
export _root_.String.Slice.Pattern.Model.IsMatch (casesOn matches_copy mk rec recOn)
end Omega.String.Slice.Pattern.Model.IsMatch
namespace Omega.String.Slice.Pattern.Model.IsRevMatch
export _root_.String.Slice.Pattern.Model.IsRevMatch (casesOn matches_copy mk rec recOn)
end Omega.String.Slice.Pattern.Model.IsRevMatch
namespace Omega.String.Slice.Pattern.Model.LawfulBackwardPatternModel
export _root_.String.Slice.Pattern.Model.LawfulBackwardPatternModel (casesOn mk rec recOn skipSuffix?_eq_some_iff toLawfulBackwardPattern)
end Omega.String.Slice.Pattern.Model.LawfulBackwardPatternModel
namespace Omega.String.Slice.Pattern.Model.LawfulForwardPatternModel
export _root_.String.Slice.Pattern.Model.LawfulForwardPatternModel (casesOn mk rec recOn skipPrefix?_eq_some_iff toLawfulForwardPattern)
end Omega.String.Slice.Pattern.Model.LawfulForwardPatternModel
namespace Omega.String.Slice.Pattern.Model.PatternModel
export _root_.String.Slice.Pattern.Model.PatternModel (Matches casesOn mk rec recOn)
end Omega.String.Slice.Pattern.Model.PatternModel
namespace Omega.String.Slice.Pattern.Model.StrictPatternModel
export _root_.String.Slice.Pattern.Model.StrictPatternModel (casesOn mk not_matches_empty rec recOn)
end Omega.String.Slice.Pattern.Model.StrictPatternModel

namespace Omega.String.Slice.Pattern.Model
@[expose] public noncomputable def matchAtOfLawful? {ρ : Type} (pat : ρ) [PatternModel pat] [_root_.String.Slice.Pattern.ForwardPattern pat]
    [LawfulForwardPatternModel pat] {s : String.Slice} (p : s.Pos) : Option s.Pos :=
  _root_.String.Slice.Pattern.Model.matchAt? pat p

@[expose] public noncomputable def revMatchAtOfLawful? {ρ : Type} (pat : ρ) [PatternModel pat] [_root_.String.Slice.Pattern.BackwardPattern pat]
    [LawfulBackwardPatternModel pat] {s : String.Slice} (p : s.Pos) : Option s.Pos :=
  _root_.String.Slice.Pattern.Model.revMatchAt? pat p
end Omega.String.Slice.Pattern.Model
