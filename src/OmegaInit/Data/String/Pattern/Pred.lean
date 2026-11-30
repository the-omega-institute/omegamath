module
public import Init.Data.String.Pattern.Pred
public import OmegaInit.Data.String.Basic
public import OmegaInit.Data.String.Lemmas.IsEmpty
public import OmegaInit.Data.String.Pattern.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.String.Slice.Pattern.CharPred
export _root_.String.Slice.Pattern.CharPred (instBackwardPatternForallCharBool instForwardPatternForallCharBool instStrictBackwardPatternForallCharBool instStrictForwardPatternForallCharBool instToBackwardSearcherForallCharBoolDefaultBackwardSearcher instToForwardSearcherForallCharBoolDefaultForwardSearcher)
end Omega.String.Slice.Pattern.CharPred
namespace Omega.String.Slice.Pattern.CharPred.Decidable
export _root_.String.Slice.Pattern.CharPred.Decidable (instBackwardPatternForallCharPropOfDecidablePred instForwardPatternForallCharPropOfDecidablePred)
end Omega.String.Slice.Pattern.CharPred.Decidable
