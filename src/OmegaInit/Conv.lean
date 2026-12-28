module
public import Init.Conv
public meta import OmegaInit.Notation
public meta import OmegaInit.Prelude
public meta import OmegaInit.Tactics

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Lean.Parser.Tactic.Conv.conv.quot)
end Omega
namespace Omega.Lean.Parser.Category
export _root_.Lean.Parser.Category (conv)
end Omega.Lean.Parser.Category
namespace Omega.Lean.Parser.Tactic.Conv
export _root_.Lean.Parser.Tactic.Conv (allGoals anyGoals arg argArg case case' cbv change clear congr conv convApply_ convArgs convConvSeq convDone convErw__ convIntro___ convLeft convRepeat_ convRfl convRight convRw__ convSeq convSeq1Indented convSeqBracketed convTactic convTrace_state convTry_ delta dsimp dsimpTrace enter enterArg enterPattern ext extractLets failIfSuccess first focus letToHave lhs liftLets nestedConv nestedTactic nestedTacticCore normCast occs occsIndexed occsWildcard paren pattern reduce rewrite rhs simp simpMatch simpTrace skip unfold whnf withAnnotateState zeta «convNext__=>_» «conv_<;>_» «conv·_» «fun»)
end Omega.Lean.Parser.Tactic.Conv
