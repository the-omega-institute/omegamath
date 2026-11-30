module
public import Init.Meta.Defs
public import OmegaInit.Data.Array.Basic
public import OmegaInit.MetaTypes

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Lean.Meta.ApplyConfig.mk.inj Lean.Meta.ApplyConfig.mk.noConfusion Lean.Meta.ApplyConfig.mk.sizeOf_spec Lean.Meta.ApplyNewGoals.all.elim Lean.Meta.ApplyNewGoals.all.sizeOf_spec Lean.Meta.ApplyNewGoals.nonDependentFirst.elim Lean.Meta.ApplyNewGoals.nonDependentFirst.sizeOf_spec Lean.Meta.ApplyNewGoals.nonDependentOnly.elim Lean.Meta.ApplyNewGoals.nonDependentOnly.sizeOf_spec Lean.Meta.Omega.OmegaConfig.mk.inj Lean.Meta.Omega.OmegaConfig.mk.noConfusion Lean.Meta.Omega.OmegaConfig.mk.sizeOf_spec Lean.Meta.Rewrite.Config.mk.inj Lean.Meta.Rewrite.Config.mk.noConfusion Lean.Meta.Rewrite.Config.mk.sizeOf_spec)
end Omega
namespace Omega.Array
export _root_.Array (getSepElems)
end Omega.Array
namespace Omega.Lean
export _root_.Lean (Quote idBeginEscape idEndEscape instQuoteNameMkStr1 instQuoteNatNumLitKind instQuoteOfCoeHTCTTSyntaxConsSyntaxNodeKindNil instQuoteStringStrLitKind isGreek isIdBeginEscape isIdEndEscape isIdFirst isIdFirstAscii isIdRest isIdRestAscii isLetterLike isNumericSubscript isSubScriptAlnum mkCIdent mkCIdentFrom mkCIdentFromRef mkHole mkIdent mkIdentFrom mkIdentFromRef mkOptionalNode mkSepArray quoteNameMk)
end Omega.Lean
namespace Omega.Lean.HygieneInfo
export _root_.Lean.HygieneInfo (mkIdent)
end Omega.Lean.HygieneInfo
namespace Omega.Lean.Meta
export _root_.Lean.Meta (ApplyConfig ApplyNewGoals)
end Omega.Lean.Meta
namespace Omega.Lean.Meta.ApplyConfig
export _root_.Lean.Meta.ApplyConfig (allowSynthFailures approx casesOn ctorIdx mk newGoals noConfusion noConfusionType rec recOn synthAssignedInstances)
end Omega.Lean.Meta.ApplyConfig
namespace Omega.Lean.Meta.ApplyNewGoals
export _root_.Lean.Meta.ApplyNewGoals (all casesOn ctorElim ctorElimType ctorIdx noConfusion noConfusionType nonDependentFirst nonDependentOnly rec recOn)
end Omega.Lean.Meta.ApplyNewGoals
namespace Omega.Lean.Meta.CheckTactic
export _root_.Lean.Meta.CheckTactic (CheckGoalType)
end Omega.Lean.Meta.CheckTactic
namespace Omega.Lean.Meta.CheckTactic.CheckGoalType
export _root_.Lean.Meta.CheckTactic.CheckGoalType (casesOn intro rec recOn)
end Omega.Lean.Meta.CheckTactic.CheckGoalType
namespace Omega.Lean.Meta.Omega
export _root_.Lean.Meta.Omega (OmegaConfig)
end Omega.Lean.Meta.Omega
namespace Omega.Lean.Meta.Omega.OmegaConfig
export _root_.Lean.Meta.Omega.OmegaConfig (casesOn ctorIdx mk noConfusion noConfusionType rec recOn splitDisjunctions splitMinMax splitNatAbs splitNatSub)
end Omega.Lean.Meta.Omega.OmegaConfig
namespace Omega.Lean.Meta.Rewrite
export _root_.Lean.Meta.Rewrite (Config NewGoals)
end Omega.Lean.Meta.Rewrite
namespace Omega.Lean.Meta.Rewrite.Config
export _root_.Lean.Meta.Rewrite.Config (casesOn ctorIdx mk newGoals noConfusion noConfusionType occs offsetCnstrs rec recOn transparency)
end Omega.Lean.Meta.Rewrite.Config
namespace Omega.Lean.Name
export _root_.Lean.Name (appendAfter appendBefore appendIndexAfter eraseSuffix? getRoot isInaccessibleUserName modifyBase replacePrefix)
end Omega.Lean.Name
namespace Omega.Lean.Parser.Tactic
export _root_.Lean.Parser.Tactic (appendConfig getConfigItems mkOptConfig)
end Omega.Lean.Parser.Tactic
namespace Omega.Lean.Quote
export _root_.Lean.Quote (casesOn mk quote rec recOn)
end Omega.Lean.Quote
namespace Omega.Lean.Syntax
export _root_.Lean.Syntax (CharLit Command DoElem DoSeq HexNum HygieneInfo Ident Level NameLit NumLit Prec Prio ScientificLit StrLit Tactic Term decodeCharLit decodeQuotedChar getOptionalIdent? getSepArgs hasArgs instCoeIdentTSyntaxConsSyntaxNodeKindMkStr4Nil instCoeOutTSepArraySepArray instCoeOutTSepArrayTSyntaxArray instCoeOutTSyntaxArrayArray instCoeTSyntaxArrayOfTSyntax instCoeTSyntaxArrayTSepArray instCoeTermTSyntaxConsSyntaxNodeKindMkStr4Nil isAtom isCharLit? isLit? isNone mkApp mkCApp mkLit mkNameLit mkNatLit mkNumLit mkScientificLit mkSep mkStrLit setInfo)
end Omega.Lean.Syntax
namespace Omega.Lean.Syntax.SepArray
export _root_.Lean.Syntax.SepArray (getElems ofElems ofElemsUsingRef)
end Omega.Lean.Syntax.SepArray
namespace Omega.Lean.Syntax.TSepArray
export _root_.Lean.Syntax.TSepArray (getElems ofElems push)
end Omega.Lean.Syntax.TSepArray
namespace Omega.Lean.TSyntax
export _root_.Lean.TSyntax (getChar getId instCoeCharLitTerm instCoeConsSyntaxNodeKind instCoeConsSyntaxNodeKindNil instCoeDepTermMkIdentIdent instCoeIdentLevel instCoeIdentTerm instCoeNameLitTerm instCoeNumLitPrec instCoeNumLitPrio instCoeNumLitTerm instCoeScientificLitTerm instCoeStrLitTerm)
end Omega.Lean.TSyntax
namespace Omega.Lean.TSyntax.Compat
export _root_.Lean.TSyntax.Compat (instCoeTailArraySyntaxTSepArray instCoeTailArraySyntaxTSyntaxArray instCoeTailSyntax)
end Omega.Lean.TSyntax.Compat
