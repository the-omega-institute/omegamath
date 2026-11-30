module
public import Init.NotationExtra
public import OmegaInit.Conv
public import OmegaInit.Data.Array.Basic
public import OmegaInit.Data.List.Notation
public import OmegaInit.GetElem
public import OmegaInit.Meta.Defs
public import OmegaInit.Notation
public import OmegaInit.Prelude

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (tacticFunext___ unexpandArrayEmpty unexpandEqNDRec unexpandEqRec unexpandExists unexpandGetElem unexpandGetElem! unexpandGetElem? unexpandIte unexpandListCons unexpandListNil unexpandListToArray unexpandMkArray0 unexpandMkArray1 unexpandMkArray2 unexpandMkArray3 unexpandMkArray4 unexpandMkArray5 unexpandMkArray6 unexpandMkArray7 unexpandMkArray8 unexpandPSigma unexpandProdMk unexpandSigma unexpandSubtype unexpandTSepArray unexpandTSyntax unexpandTSyntaxArray unexpandUnit «termExists_,_» «term_×'__1» «term_×__1» «term{_}» «termΣ'_,_» «termΣ_,_» «term∃_,_»)
end Omega
namespace Omega.Lean
export _root_.Lean (bracketedExplicitBinders calcFirstStep calcStep calcSteps calcTactic cdot cdotTk convCalc_ expandBracketedBinders expandBracketedBindersAux expandExplicitBinders expandExplicitBindersAux explicitBinders insertUnexpander singletonUnexpander solveTactic unbracketedExplicitBinders unifConstraint unifConstraintElem «calc» «command__Unif_hint____Where_|_-⊢__» «term_Matches_|»)
end Omega.Lean
namespace Omega.Lean.Parser.Command
export _root_.Lean.Parser.Command (classAbbrev)
end Omega.Lean.Parser.Command
