module
public import Init.Meta.Defs
public import OmegaInit.Data.Array.Basic
public import OmegaInit.MetaTypes

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Lean.Meta.ApplyConfig.mk.inj Lean.Meta.ApplyConfig.mk.noConfusion Lean.Meta.ApplyConfig.mk.sizeOf_spec Lean.Meta.ApplyNewGoals.all.elim Lean.Meta.ApplyNewGoals.all.sizeOf_spec Lean.Meta.ApplyNewGoals.nonDependentFirst.elim Lean.Meta.ApplyNewGoals.nonDependentFirst.sizeOf_spec Lean.Meta.ApplyNewGoals.nonDependentOnly.elim Lean.Meta.ApplyNewGoals.nonDependentOnly.sizeOf_spec Lean.Meta.Omega.OmegaConfig.mk.inj Lean.Meta.Omega.OmegaConfig.mk.noConfusion Lean.Meta.Omega.OmegaConfig.mk.sizeOf_spec Lean.Meta.Rewrite.Config.mk.inj Lean.Meta.Rewrite.Config.mk.noConfusion Lean.Meta.Rewrite.Config.mk.sizeOf_spec Lean.Meta.instReprConfig.repr Lean.Meta.instReprConfig_1.repr Lean.Meta.instReprEtaStructMode.repr Lean.Meta.instReprTransparencyMode.repr Lean.MonadNameGenerator.mk.noConfusion Lean.Option.hasQuote.match_1 Lean.Quote.mk.noConfusion Lean.Syntax.instBEqPreresolved.beq Lean.Syntax.instRepr.repr Lean.Syntax.instReprPreresolved.repr Lean.Syntax.instReprTSyntax.repr Lean.instQuoteBoolMkStr1.match_1 Lean.instQuoteProdMkStr1.match_1)
end Omega
namespace Omega.Array
export _root_.Array (filterSepElems filterSepElemsM getSepElems mapSepElems mapSepElemsM)
end Omega.Array
namespace Omega.Lean
export _root_.Lean (MonadNameGenerator Quote evalOptPrio evalPrec evalPrio expandMacros getGithash getNGen githash idBeginEscape idEndEscape instQuoteArrayMkStr1 instQuoteBoolMkStr1 instQuoteCharCharLitKind instQuoteListMkStr1 instQuoteNameMkStr1 instQuoteNatNumLitKind instQuoteOfCoeHTCTTSyntaxConsSyntaxNodeKindNil instQuoteProdMkStr1 instQuoteRawMkStr1 instQuoteStringStrLitKind instQuoteTermMkStr1 isGreek isIdBeginEscape isIdEndEscape isIdFirst isIdFirstAscii isIdRest isIdRestAscii isLetterLike isNumericSubscript isSubScriptAlnum mkCIdent mkCIdentFrom mkCIdentFromRef mkFreshId mkGroupNode mkHole mkIdent mkIdentFrom mkIdentFromRef mkOptionalNode mkSepArray monadNameGeneratorLift origin quoteNameMk setNGen toolchain versionString versionStringCore withHeadRefOnly)
end Omega.Lean
namespace Omega.Lean.HygieneInfo
export _root_.Lean.HygieneInfo (mkIdent)
end Omega.Lean.HygieneInfo
namespace Omega.Lean.Internal
export _root_.Lean.Internal (hasLLVMBackend isStage0)
end Omega.Lean.Internal
namespace Omega.Lean.Meta
export _root_.Lean.Meta (ApplyConfig ApplyNewGoals instReprConfig instReprConfig_1 instReprEtaStructMode instReprTransparencyMode)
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
namespace Omega.Lean.Meta.Occurrences
export _root_.Lean.Meta.Occurrences (contains isAll)
end Omega.Lean.Meta.Occurrences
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
namespace Omega.Lean.MonadNameGenerator
export _root_.Lean.MonadNameGenerator (casesOn ctorIdx getNGen mk noConfusion noConfusionType rec recOn setNGen)
end Omega.Lean.MonadNameGenerator
namespace Omega.Lean.Name
export _root_.Lean.Name (appendAfter appendBefore appendIndexAfter beq_iff_eq capitalize eraseSuffix? getRoot instDecidableEq instLawfulBEq instRepr isInaccessibleUserName modifyBase replacePrefix reprPrec)
end Omega.Lean.Name
namespace Omega.Lean.NameGenerator
export _root_.Lean.NameGenerator (curr mkChild next)
end Omega.Lean.NameGenerator
namespace Omega.Lean.Option
export _root_.Lean.Option (hasQuote)
end Omega.Lean.Option
namespace Omega.Lean.Parser.Tactic
export _root_.Lean.Parser.Tactic (appendConfig getConfigItems mkOptConfig)
end Omega.Lean.Parser.Tactic
namespace Omega.Lean.Quote
export _root_.Lean.Quote (casesOn ctorIdx mk noConfusion noConfusionType quote rec recOn)
end Omega.Lean.Quote
namespace Omega.Lean.Syntax
export _root_.Lean.Syntax (CharLit Command DoElem DoSeq HexNum HygieneInfo Ident Level NameLit NumLit Prec Prio ScientificLit StrLit Tactic Term copyHeadTailInfoFrom decodeCharLit decodeNameLit decodeNatLitVal? decodeQuotedChar decodeRawStrLitAux decodeScientificLitVal? decodeStrLit decodeStrLitAux decodeStringGap find? findAux getHead? getOptionalIdent? getSepArgs getSubstring? getTailInfo getTailInfo? getTrailing? getTrailingSize getTrailingTailPos? hasArgs instBEq instBEqPreresolved instBEqTSyntax instCoeIdentTSyntaxConsSyntaxNodeKindMkStr4Nil instCoeOutTSepArraySepArray instCoeOutTSepArrayTSyntaxArray instCoeOutTSyntaxArrayArray instCoeTSyntaxArrayOfTSyntax instCoeTSyntaxArrayTSepArray instCoeTermTSyntaxConsSyntaxNodeKindMkStr4Nil instEmptyCollectionSepArray instEmptyCollectionTSepArray instRepr instReprPreresolved instReprTSyntax isAtom isCharLit? isFieldIdx? isIdOrAtom? isInterpolatedStrLit? isLit? isNameLit? isNatLit? isNone isScientificLit? isStrLit? isToken mkApp mkCApp mkCharLit mkLit mkNameLit mkNatLit mkNumLit mkScientificLit mkSep mkStrLit mkSynthetic setHeadInfo setHeadInfoAux setInfo setTailInfo setTailInfoAux splitNameLit structEq toNat unsetTrailing)
end Omega.Lean.Syntax
namespace Omega.Lean.Syntax.SepArray
export _root_.Lean.Syntax.SepArray (getElems ofElems ofElemsUsingRef)
end Omega.Lean.Syntax.SepArray
namespace Omega.Lean.Syntax.TSepArray
export _root_.Lean.Syntax.TSepArray (getElems ofElems push)
end Omega.Lean.Syntax.TSepArray
namespace Omega.Lean.TSyntax
export _root_.Lean.TSyntax (expandInterpolatedStr expandInterpolatedStrChunks getChar getDocString getHexNumSize getHexNumVal getHygieneInfo getId getName getNat getScientific getString instCoeCharLitTerm instCoeConsSyntaxNodeKind instCoeConsSyntaxNodeKindNil instCoeDepTermMkIdentIdent instCoeIdentLevel instCoeIdentTerm instCoeNameLitTerm instCoeNumLitPrec instCoeNumLitPrio instCoeNumLitTerm instCoeScientificLitTerm instCoeStrLitTerm)
end Omega.Lean.TSyntax
namespace Omega.Lean.TSyntax.Compat
export _root_.Lean.TSyntax.Compat (instCoeTailArraySyntaxTSepArray instCoeTailArraySyntaxTSyntaxArray instCoeTailSyntax)
end Omega.Lean.TSyntax.Compat
namespace Omega.Lean.version
export _root_.Lean.version (getIsRelease getSpecialDesc isRelease major minor patch specialDesc)
end Omega.Lean.version
namespace Omega.String
export _root_.String (toName)
end Omega.String
namespace Omega.Substring.Raw
export _root_.Substring.Raw (toName)
end Omega.Substring.Raw
