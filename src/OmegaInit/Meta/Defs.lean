module
public import Init.Meta.Defs
public import OmegaInit.Data.Array.Basic
public import OmegaInit.MetaTypes

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Lean.Meta.ApplyNewGoals.all.elim Lean.Meta.ApplyNewGoals.nonDependentFirst.elim Lean.Meta.ApplyNewGoals.nonDependentOnly.elim)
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
export _root_.Lean.Meta (ApplyNewGoals)
end Omega.Lean.Meta
namespace Omega.Lean.Meta.ApplyNewGoals
export _root_.Lean.Meta.ApplyNewGoals (all casesOn ctorElim ctorElimType ctorIdx noConfusion noConfusionType nonDependentFirst nonDependentOnly rec recOn)
end Omega.Lean.Meta.ApplyNewGoals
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
