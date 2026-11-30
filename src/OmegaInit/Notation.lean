module
public import Init.Notation
public import OmegaInit.Coe
public meta import OmegaInit.Prelude

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (boolIfThenElse precArg precLead precMax precMin precMin1 prioDefault prioHigh prioLow prioMid rawNatLit stx!_ stx_? term!_ termDepIfThenElse termIfLet termIfThenElse termMax_prec termWithout_expected_type_ «prec(_)» «prio(_)» «stx_*» «stx_+» «stx_,*,?» «stx_,*» «stx_,+,?» «stx_,+» «stx_<|>_» «term-_» «term_$__» «term_%_» «term_&&&_» «term_&&_» «term_*>_» «term_*_» «term_++_» «term_+_» «term_-_» «term_/_» «term_::_» «term_<$>_» «term_<*>_» «term_<*_» «term_<<<_» «term_<=_» «term_<_» «term_<|>_» «term_<|_» «term_==_» «term_=_» «term_>=_» «term_>>=_» «term_>>>_» «term_>>_» «term_>_» «term_^^^_» «term_^_» «term_|>_» «term_||_» «term_|||_» «term_×'_» «term_×_» «term_•_» «term_⁻¹» «term_∈_» «term_∉_» «term_∘_» «term_∣_» «term_∧_» «term_∨_» «term_≍_» «term_≤_» «term_≥_» «term{_:_//_}» «term~~~_» «term¬_»)
end Omega
namespace Omega.Lean
export _root_.Lean (binderIdent builtin_command_code_action byElab command_code_action deprecated deprecatedTypeChanged deprecated_arg guardMsgsCmd guardMsgsFilter guardMsgsFilterAction guardMsgsFilterSeverity guardMsgsOrdering guardMsgsOrderingArg guardMsgsPositions guardMsgsPositionsArg guardMsgsSpec guardMsgsSpecElt guardMsgsSubstring guardMsgsWhitespace guardMsgsWhitespaceArg guardPanicCmd includeStr infoTreesCmd instCoeOutTSyntaxSyntax instCoeSyntaxNodeKindSyntaxNodeKinds instCoeSyntaxTSyntaxConsSyntaxNodeKindMkStr1Nil modCast reduceCmd reduceConfig runCmd runElab runMeta setLibrarySuggestionsCmd suggest_for univ_out_params withAnnotateTerm)
end Omega.Lean
namespace Omega.Lean.Attr
export _root_.Lean.Attr (coe)
end Omega.Lean.Attr
namespace Omega.Lean.Parser
export _root_.Lean.Parser (Category checkSimp checkSimpFailure checkTactic checkTacticFailure commandSeal__ commandUnseal__ discrTreeKeyCmd discrTreeSimpKeyCmd timeCmd)
end Omega.Lean.Parser
namespace Omega.Lean.Parser.Category
export _root_.Lean.Parser.Category (attr casesOn command ctorIdx doElem level mk noConfusion noConfusionType prec prio rawStx rec recOn structInstFieldDecl stx tactic term)
end Omega.Lean.Parser.Category
namespace Omega.Lean.Parser.Syntax
export _root_.Lean.Parser.Syntax (addPrec addPrio subPrec subPrio)
end Omega.Lean.Parser.Syntax
namespace Omega.Lean.Parser.Tactic
export _root_.Lean.Parser.Tactic (caseArg)
end Omega.Lean.Parser.Tactic
namespace Omega.Lean.rawStx
export _root_.Lean.rawStx (quot)
end Omega.Lean.rawStx
