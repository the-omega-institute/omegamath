module
public import Init.Data.String.Lemmas.Pattern.Pred
public import OmegaInit.Data.String.Lemmas.Pattern.Basic
public import OmegaInit.Data.String.Pattern.Pred
public import OmegaInit.Data.String.Slice

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.String.Slice.Pattern.Model.CharPred
export _root_.String.Slice.Pattern.Model.CharPred (instPatternModelForallCharBool instStrictPatternModelForallCharBool)
end Omega.String.Slice.Pattern.Model.CharPred
namespace Omega.String.Slice.Pattern.Model.CharPred.Decidable
export _root_.String.Slice.Pattern.Model.CharPred.Decidable (instPatternModelForallCharPropOfDecidablePred instStrictPatternModelForallCharProp)
end Omega.String.Slice.Pattern.Model.CharPred.Decidable
