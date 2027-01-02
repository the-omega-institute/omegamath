module
public import Lean
import all Lean.Compiler.MetaAttr
import OmegaChecks.InitCompiler.BinderSyntax
import OmegaChecks.InitCompiler.ExplicitBinderSyntax
import OmegaChecks.InitCompiler.ExtraTacticSyntax
import OmegaChecks.InitCompiler.OperatorSyntax
import OmegaChecks.InitCompiler.ListLiteralSyntax
import OmegaChecks.InitCompiler.HostedLexDefault
import OmegaChecks.InitCompiler.SubarraySyntax
import OmegaChecks.InitCompiler.TerminationSyntax
import OmegaChecks.InitCompiler.ArrayPermSyntax
import OmegaChecks.InitCompiler.SimprocSyntax
import OmegaChecks.InitCompiler.PolymorphicRangeSyntax
import OmegaChecks.InitCompiler.RangeSyntax
import OmegaChecks.InitCompiler.HostedBitVec
import OmegaChecks.InitCompiler.HostedInterpolation

/-! Keep the syntax read by the Lean elaborator in its native representation. -/

open Lean
namespace OmegaChecks.InitCompiler.AutoParam

public def tactic := `OmegaChecks.InitCompiler.HostedLexDefault.tactic
public def hostedModules := #[`OmegaChecks.InitCompiler.StrictRule, `OmegaChecks.InitCompiler.PolymorphicRangeSyntax, `OmegaChecks.InitCompiler.OperatorSyntax, `OmegaChecks.InitCompiler.SimprocSyntax, `OmegaChecks.InitCompiler.ListLiteralSyntax, `OmegaChecks.InitCompiler.ExtraTacticSyntax, `OmegaChecks.InitCompiler.TerminationSyntax, `OmegaChecks.InitCompiler.ExplicitBinderSyntax, `OmegaChecks.InitCompiler.BinderSyntax, `OmegaChecks.InitCompiler.HostedLexDefault,
  `OmegaChecks.InitCompiler.SubarraySyntax,
  `OmegaChecks.InitCompiler.ArrayPermSyntax, `OmegaChecks.InitCompiler.HostedBitVec, `OmegaChecks.InitCompiler.RangeSyntax,
  `OmegaChecks.InitCompiler.HostedInterpolation]
private def sources : Array Import := (hostedModules ++ #[`Init.Grind.Util, `Init.Grind.Ring.Envelope, `Init.Grind.Annotated, `Init.Grind.Propagator, `Init.Grind.Lint, `Init.Grind.Attr, `Init.Grind.Interactive, `Init.Grind.Tactics, `Init.Sym.Simp.SimprocDSL, `Init.Sym.DSimp.DSimprocDSL, `Init.Simproc, `Init.Internal.Order.Tactic, `Init.CbvSimproc, `Init.MacroTrace, `Init.Try, `Init.Guard, `Init.Meta, `Init.Conv, `Init.Data.List.Notation, `Init.NotationExtra, `Init.RCases, `Init.TacticsExtra, `Init.Data.Nat.Bitwise.Lemmas]).map fun m =>
  {module := m, importAll := true}

public def bitwiseTactics := #[
  `Nat.bitwise_div_two_pow._auto_9, `Nat.bitwise_mod_two_pow._auto_9,
  `Nat.bitwise_mul_two_pow._auto_9, `Nat.shiftLeft_bitwise_distrib._auto_5,
  `Nat.shiftRight_bitwise_distrib._auto_5]
public def reflexivity := `OmegaChecks.InitCompiler.HostedLexDefault.reflexivity
private def ringFields := #[
  (`Lean.Grind.Semiring.ofNat_succ._autoParam, `ringUnary),
  (`Lean.Grind.Semiring.ofNat_eq_natCast._autoParam, `ringUnary),
  (`Lean.Grind.Semiring.nsmul_eq_natCast_mul._autoParam, `ringBinary),
  (`Lean.Grind.Ring.zsmul_natCast_eq_nsmul._autoParam, `ringBinary),
  (`Lean.Grind.Ring.intCast_ofNat._autoParam, `ringUnary),
  (`Lean.Grind.Ring.intCast_neg._autoParam, `ringUnary),
  (`Lean.Grind.CommSemiring.one_mul._autoParam, `ringOneMul),
  (`Lean.Grind.CommSemiring.mul_zero._autoParam, `ringMulZero),
  (`Lean.Grind.CommSemiring.right_distrib._autoParam, `ringRightDistrib)]


private def hosted := `OmegaChecks.InitCompiler.HostedLexDefault
public def tactics := #[tactic, hosted ++ `leTactic, reflexivity, hosted ++ `inferOrderInstance, hosted ++ `orderInfLaw,
  hosted ++ `minEqOr, hosted ++ `maxEqOr, hosted ++ `arrayIndex, hosted ++ `partitionIndex, hosted ++ `ringUnary, hosted ++ `ringBinary,
  hosted ++ `ringOneMul, hosted ++ `ringMulZero, hosted ++ `ringRightDistrib, hosted ++ `formatBound]

public def bitVecFrontend := #[`BitVec.«term__#__», `BitVec.«term__#'__»,
  `BitVec.unexpandBitVecOfNat, `BitVec.unexpandBitVecOfNatLt,
  `OmegaChecks.InitCompiler.HostedBitVec.expandLiteral, `OmegaChecks.InitCompiler.HostedBitVec.expandBounded]

public def sliceNotations := #[
  (`Omega.Array.«term__[_:_]», `between, `expandBetween),
  (`Omega.Array.«term__[_:]», `fromIndex, `expandFrom),
  (`Omega.Array.«term__[:_]», `untilIndex, `expandUntil)]

public def rangeNotations := #[
  (`Omega.Std.Legacy.Range.«term[:_]», `untilIndex, `expandUntil),
  (`Omega.Std.Legacy.Range.«term[_:_]», `between, `expandBetween),
  (`Omega.Std.Legacy.Range.«term[:_:_]», `untilStep, `expandUntilStep),
  (`Omega.Std.Legacy.Range.«term[_:_:_]», `betweenStep, `expandBetweenStep)]

/-- Actions in their pinned registration order, including multiple expanders for the same syntax. -/
public def tacticMacros : Array (Name × Name) := by_elab
  let env ← getEnv
  let some owner := env.getModuleIdx? `Init.Tactics | throwError "missing Init.Tactics"
  let actions ← (Elab.macroAttribute.ext.ext.getModuleEntries env owner).mapM fun entry => do
    let .global e := entry | throwError "unexpected scoped tactic macro"
    return (e.key, e.declName)
  return toExpr actions

public def indexTactic := `tacticGet_elem_tactic_extensible
public def rangeBound := `OmegaChecks.InitCompiler.RangeSyntax.expandIndexBound

public def polymorphicRangeMacros := #[
  (`OmegaInit.Data.Range.Polymorphic.Basic,
    `Std._aux_Init_Data_Range_Polymorphic_Basic___macroRules_tacticGet_elem_tactic_extensible_1,
    `OmegaChecks.InitCompiler.RangeSyntax.expandBasicRangeIndex),
  (`OmegaInit.Data.Range.Polymorphic.GetElemTactic,
    `_aux_Init_Data_Range_Polymorphic_GetElemTactic___macroRules_tacticGet_elem_tactic_extensible_1,
    `OmegaChecks.InitCompiler.RangeSyntax.expandRangeIndex)]

private def notationRoots (frontend : Name) (rules : Array (Name × Name × Name)) : Array Name :=
  rules.flatMap fun (_, parser, expand) => #[frontend ++ parser, frontend ++ expand]

public def wellFoundedHandlers : Array (Name × Name) := #[
  (`tacticSimp_wf, `OmegaChecks.InitCompiler.TerminationSyntax.simpWF),
  (`tacticClean_wf, `OmegaChecks.InitCompiler.TerminationSyntax.cleanWF),
  (`tacticDecreasing_trivial, `_aux_Init_WFTactics___macroRules_tacticDecreasing_trivial_1),
  (`tacticDecreasing_trivial, `_aux_Init_WFTactics___macroRules_tacticDecreasing_trivial_2),
  (`tacticDecreasing_trivial, `_aux_Init_WFTactics___macroRules_tacticDecreasing_trivial_3),
  (`tacticDecreasing_trivial_pre_omega, `OmegaChecks.InitCompiler.TerminationSyntax.beforeOmegaSub),
  (`tacticDecreasing_trivial_pre_omega, `OmegaChecks.InitCompiler.TerminationSyntax.beforeOmegaPredBound),
  (`tacticDecreasing_trivial_pre_omega, `OmegaChecks.InitCompiler.TerminationSyntax.beforeOmegaPred),
  (`tacticDecreasing_with_, `OmegaChecks.InitCompiler.TerminationSyntax.decreasingWith),
  (`tacticDecreasing_tactic, `_aux_Init_WFTactics___macroRules_tacticDecreasing_tactic_1)]

public def arrayHandlers : Array (Name × Name) := #[
  (`Array.tacticArray_get_dec, `OmegaChecks.InitCompiler.TerminationSyntax.arrayGet),
  (`tacticDecreasing_trivial, `Array._aux_Init_Data_Array_Mem___macroRules_tacticDecreasing_trivial_1),
  (`Array.tacticArray_mem_dec, `OmegaChecks.InitCompiler.TerminationSyntax.arrayMem),
  (`tacticDecreasing_trivial, `OmegaChecks.InitCompiler.TerminationSyntax.tryArraySteps)]

public def terminationParsers : Array Name := #[
  `tacticSimp_wf,
  `tacticClean_wf,
  `tacticDecreasing_trivial,
  `tacticDecreasing_trivial_pre_omega,
  `tacticDecreasing_with_,
  `tacticDecreasing_tactic,
  `Array.tacticArray_get_dec,
  `Array.tacticArray_mem_dec]

public def binderActions : Array (Name × Name) := #[
  (`Lean.«term∃__,_», `OmegaChecks.InitCompiler.BinderSyntax.existential),
  (`Lean.«term∀__,_», `OmegaChecks.InitCompiler.BinderSyntax.universal),
  (`Lean.«binderPred>_», `OmegaChecks.InitCompiler.BinderSyntax.greater),
  (`Lean.«binderPred≥_», `OmegaChecks.InitCompiler.BinderSyntax.greaterEqual),
  (`Lean.«binderPred<_», `OmegaChecks.InitCompiler.BinderSyntax.less),
  (`Lean.«binderPred≤_», `OmegaChecks.InitCompiler.BinderSyntax.lessEqual),
  (`Lean.«binderPred≠_», `OmegaChecks.InitCompiler.BinderSyntax.different),
  (`Lean.«binderPred∈_», `OmegaChecks.InitCompiler.BinderSyntax.member),
  (`Lean.«binderPred∉_», `OmegaChecks.InitCompiler.BinderSyntax.nonmember),
  (`Lean.«binderPred⊆_», `OmegaChecks.InitCompiler.BinderSyntax.subset),
  (`Lean.«binderPred⊂_», `OmegaChecks.InitCompiler.BinderSyntax.strictSubset),
  (`Lean.«binderPred⊇_», `OmegaChecks.InitCompiler.BinderSyntax.superset),
  (`Lean.«binderPred⊃_», `OmegaChecks.InitCompiler.BinderSyntax.strictSuperset)]

/-- Pinned tactics used as the bodies and branches of the extra tactic grammar. -/
public def controlParsers := [
  `Lean.Parser.Tactic.constructor, `Lean.Parser.Tactic.constructorBang,
  `Lean.Parser.Tactic.intro, `Lean.Parser.Tactic.assumption, `Lean.Parser.Tactic.exact,
  `Lean.Parser.Tactic.refine, `Lean.Parser.Tactic.case, `Lean.Parser.Tactic.skip,
  `Lean.Parser.Tactic.fail, `Lean.Parser.Tactic.rwSeq, `Lean.Parser.Tactic.rewriteSeq,
  `Lean.Parser.Tactic.normCast0, `Lean.Parser.Tactic.tacticNorm_cast__, `Lean.Parser.Tactic.tacIfThenElse, `Lean.Parser.Tactic.tacDepIfThenElse]

public def controlTokens := ["if", "then", "else"]

/-- The ordinary tactic module exposes the pinned parser descriptors for which
both the public declaration and its strict translation are installed. -/
public def pinnedTacticDescriptors (reference strict : Environment) : Array Name := Id.run do
  let some owner := reference.getModuleIdx? `Init.Tactics | return #[]
  return (metaExt.getModuleEntries reference owner).filter fun name =>
    strict.contains (`Omega ++ name) && (reference.find? name).any fun info =>
      info.isDefinition && (info.type.isConstOf `Lean.ParserDescr || info.type.isConstOf `Lean.TrailingParserDescr)

public def rcasesParsers := #[
  `Lean.Parser.Tactic.rcasesPat.quot,
  `Lean.Parser.Tactic.rcasesPat.one,
  `Lean.Parser.Tactic.rcasesPat.ignore,
  `Lean.Parser.Tactic.rcasesPat.clear,
  `Lean.Parser.Tactic.rcasesPat.explicit,
  `Lean.Parser.Tactic.rcasesPat.tuple,
  `Lean.Parser.Tactic.rcasesPat.paren,
  `Lean.Parser.Tactic.rintroPat.quot,
  `Lean.Parser.Tactic.rintroPat.one,
  `Lean.Parser.Tactic.rintroPat.binder,
  `Lean.Parser.Tactic.rcases,
  `Lean.Parser.Tactic.obtain,
  `Lean.Parser.Tactic.rintro]

public def extraTacticParsers := #[
  `Lean.Parser.Tactic.tacticIterate____,
  `Lean.Parser.Tactic.tacticRw_mod_cast___,
  `Lean.Parser.Tactic.tacticExact_mod_cast_,
  `Lean.Parser.Tactic.tacticApply_mod_cast_]

public def extraTacticMacros := #[
  (`Lean.Parser.Tactic.tacDepIfThenElse, `OmegaChecks.InitCompiler.ExtraTacticSyntax.depIfThenElse),
  (`Lean.Parser.Tactic.tacIfThenElse, `OmegaChecks.InitCompiler.ExtraTacticSyntax.ifThenElse),
  (`Lean.Parser.Tactic.tacticIterate____, `OmegaChecks.InitCompiler.ExtraTacticSyntax.iterate),
  (`Lean.Parser.Tactic.tacticRw_mod_cast___, `OmegaChecks.InitCompiler.ExtraTacticSyntax.rewriteCasts),
  (`Lean.Parser.Tactic.tacticExact_mod_cast_, `Lean.Parser.Tactic._aux_Init_TacticsExtra___macroRules_Lean_Parser_Tactic_tacticExact_mod_cast__1),
  (`Lean.Parser.Tactic.tacticApply_mod_cast_, `Lean.Parser.Tactic._aux_Init_TacticsExtra___macroRules_Lean_Parser_Tactic_tacticApply_mod_cast__1)]

public def convParsers := #[
  `Lean.Parser.Tactic.Conv.conv.quot,
  `Lean.Parser.Tactic.Conv.withAnnotateState,
  `Lean.Parser.Tactic.Conv.skip,
  `Lean.Parser.Tactic.Conv.cbv,
  `Lean.Parser.Tactic.Conv.lhs,
  `Lean.Parser.Tactic.Conv.rhs,
  `Lean.Parser.Tactic.Conv.fun,
  `Lean.Parser.Tactic.Conv.whnf,
  `Lean.Parser.Tactic.Conv.zeta,
  `Lean.Parser.Tactic.Conv.reduce,
  `Lean.Parser.Tactic.Conv.congr,
  `Lean.Parser.Tactic.Conv.arg,
  `Lean.Parser.Tactic.Conv.ext,
  `Lean.Parser.Tactic.Conv.change,
  `Lean.Parser.Tactic.Conv.delta,
  `Lean.Parser.Tactic.Conv.unfold,
  `Lean.Parser.Tactic.Conv.pattern,
  `Lean.Parser.Tactic.Conv.rewrite,
  `Lean.Parser.Tactic.Conv.simp,
  `Lean.Parser.Tactic.Conv.simpTrace,
  `Lean.Parser.Tactic.Conv.dsimp,
  `Lean.Parser.Tactic.Conv.dsimpTrace,
  `Lean.Parser.Tactic.Conv.simpMatch,
  `Lean.Parser.Tactic.Conv.clear,
  `Lean.Parser.Tactic.Conv.nestedTacticCore,
  `Lean.Parser.Tactic.Conv.nestedTactic,
  `Lean.Parser.Tactic.Conv.convTactic,
  `Lean.Parser.Tactic.Conv.nestedConv,
  `Lean.Parser.Tactic.Conv.paren,
  `Lean.Parser.Tactic.Conv.convRfl,
  `Lean.Parser.Tactic.Conv.convDone,
  `Lean.Parser.Tactic.Conv.convTrace_state,
  `Lean.Parser.Tactic.Conv.allGoals,
  `Lean.Parser.Tactic.Conv.anyGoals,
  `Lean.Parser.Tactic.Conv.case,
  `Lean.Parser.Tactic.Conv.case',
  `Lean.Parser.Tactic.Conv.«convNext__=>_»,
  `Lean.Parser.Tactic.Conv.focus,
  `Lean.Parser.Tactic.Conv.convConvSeq,
  `Lean.Parser.Tactic.Conv.«conv·_»,
  `Lean.Parser.Tactic.Conv.failIfSuccess,
  `Lean.Parser.Tactic.Conv.convRw__,
  `Lean.Parser.Tactic.Conv.convErw__,
  `Lean.Parser.Tactic.Conv.convArgs,
  `Lean.Parser.Tactic.Conv.convLeft,
  `Lean.Parser.Tactic.Conv.convRight,
  `Lean.Parser.Tactic.Conv.convIntro___,
  `Lean.Parser.Tactic.Conv.enter,
  `Lean.Parser.Tactic.Conv.convApply_,
  `Lean.Parser.Tactic.Conv.first,
  `Lean.Parser.Tactic.Conv.convTry_,
  `Lean.Parser.Tactic.Conv.«conv_<;>_»,
  `Lean.Parser.Tactic.Conv.convRepeat_,
  `Lean.Parser.Tactic.Conv.extractLets,
  `Lean.Parser.Tactic.Conv.liftLets,
  `Lean.Parser.Tactic.Conv.letToHave,
  `Lean.Parser.Tactic.Conv.conv,
  `Lean.Parser.Tactic.Conv.normCast]

public def convMacros := #[
  (`Lean.Parser.Tactic.Conv.convRfl, `Lean.Parser.Tactic.Conv._aux_Init_Conv___macroRules_Lean_Parser_Tactic_Conv_convRfl_1),
  (`Lean.Parser.Tactic.Conv.convDone, `Lean.Parser.Tactic.Conv._aux_Init_Conv___macroRules_Lean_Parser_Tactic_Conv_convDone_1),
  (`Lean.Parser.Tactic.Conv.convTrace_state, `Lean.Parser.Tactic.Conv._aux_Init_Conv___macroRules_Lean_Parser_Tactic_Conv_convTrace_state_1),
  (`Lean.Parser.Tactic.Conv.allGoals, `Lean.Parser.Tactic.Conv._aux_Init_Conv___macroRules_Lean_Parser_Tactic_Conv_allGoals_1),
  (`Lean.Parser.Tactic.Conv.anyGoals, `Lean.Parser.Tactic.Conv._aux_Init_Conv___macroRules_Lean_Parser_Tactic_Conv_anyGoals_1),
  (`Lean.Parser.Tactic.Conv.case, `Lean.Parser.Tactic.Conv._aux_Init_Conv___macroRules_Lean_Parser_Tactic_Conv_case_1),
  (`Lean.Parser.Tactic.Conv.case', `Lean.Parser.Tactic.Conv._aux_Init_Conv___macroRules_Lean_Parser_Tactic_Conv_case'_1),
  (`Lean.Parser.Tactic.Conv.«convNext__=>_», `Lean.Parser.Tactic.Conv.«_aux_Init_Conv___macroRules_Lean_Parser_Tactic_Conv_convNext__=>__1»),
  (`Lean.Parser.Tactic.Conv.focus, `Lean.Parser.Tactic.Conv._aux_Init_Conv___macroRules_Lean_Parser_Tactic_Conv_focus_1),
  (`Lean.Parser.Tactic.Conv.«conv·_», `Lean.Parser.Tactic.Conv.«_aux_Init_Conv___macroRules_Lean_Parser_Tactic_Conv_conv·__1»),
  (`Lean.Parser.Tactic.Conv.failIfSuccess, `Lean.Parser.Tactic.Conv._aux_Init_Conv___macroRules_Lean_Parser_Tactic_Conv_failIfSuccess_1),
  (`Lean.Parser.Tactic.Conv.convRw__, `Lean.Parser.Tactic.Conv._aux_Init_Conv___macroRules_Lean_Parser_Tactic_Conv_convRw___1),
  (`Lean.Parser.Tactic.Conv.convArgs, `Lean.Parser.Tactic.Conv._aux_Init_Conv___macroRules_Lean_Parser_Tactic_Conv_convArgs_1),
  (`Lean.Parser.Tactic.Conv.convLeft, `Lean.Parser.Tactic.Conv._aux_Init_Conv___macroRules_Lean_Parser_Tactic_Conv_convLeft_1),
  (`Lean.Parser.Tactic.Conv.convRight, `Lean.Parser.Tactic.Conv._aux_Init_Conv___macroRules_Lean_Parser_Tactic_Conv_convRight_1),
  (`Lean.Parser.Tactic.Conv.convIntro___, `Lean.Parser.Tactic.Conv._aux_Init_Conv___macroRules_Lean_Parser_Tactic_Conv_convIntro____1),
  (`Lean.Parser.Tactic.Conv.convApply_, `Lean.Parser.Tactic.Conv._aux_Init_Conv___macroRules_Lean_Parser_Tactic_Conv_convApply__1),
  (`Lean.Parser.Tactic.Conv.convTry_, `Lean.Parser.Tactic.Conv._aux_Init_Conv___macroRules_Lean_Parser_Tactic_Conv_convTry__1),
  (`Lean.Parser.Tactic.Conv.«conv_<;>_», `Lean.Parser.Tactic.Conv.«_aux_Init_Conv___macroRules_Lean_Parser_Tactic_Conv_conv_<;>__1»),
  (`Lean.Parser.Tactic.Conv.convRepeat_, `Lean.Parser.Tactic.Conv._aux_Init_Conv___macroRules_Lean_Parser_Tactic_Conv_convRepeat__1)]

public def notationExtraParsers := #[
  `Lean.«command__Unif_hint____Where_|_-⊢__»,
  `«term∃_,_»,
  `«termExists_,_»,
  `«termΣ_,_»,
  `«termΣ'_,_»,
  `«term_×__1»,
  `«term_×'__1»,
  `Lean.calc,
  `Lean.calcTactic,
  `Lean.convCalc_,
  `tacticFunext___,
  `Lean.Parser.Command.classAbbrev,
  `Lean.cdot,
  `Lean.solveTactic,
  `Lean.«term_Matches_|»,
  `«term{_}»]

public def listLiteralParsers := #[`«term[_]», `«term%[_|_]»]
/-- Pinned syntax kind, upstream action and its strict expansion in registration order. -/
public def indexRules : Array (Name × Name × Name) := #[
  (`«term__[_]», `«_aux_Init_GetElem___macroRules_term__[_]_1», `OmegaChecks.InitCompiler.OperatorSyntax.index),
  (`«term__[_]'_», `«_aux_Init_GetElem___macroRules_term__[_]'__1», `OmegaChecks.InitCompiler.OperatorSyntax.index),
  (`«term__[_]_?», `«_aux_Init_GetElem___macroRules_term__[_]_?_1», `OmegaChecks.InitCompiler.OperatorSyntax.index),
  (`«term__[_]_!», `«_aux_Init_GetElem___macroRules_term__[_]_!_1», `OmegaChecks.InitCompiler.OperatorSyntax.index),
  (`tacticGet_elem_tactic_extensible, `Fin._aux_Init_GetElem___macroRules_tacticGet_elem_tactic_extensible_1, `OmegaChecks.InitCompiler.OperatorSyntax.finBound)]

public def controlRules : Array (Name × Name × Name) := #[
  (`«term_<&>_», `«_aux_Init_Control_Basic___macroRules_term_<&>__1», `OmegaChecks.InitCompiler.OperatorSyntax.mapRev),
  (`«term_<||>_», `«_aux_Init_Control_Basic___macroRules_term_<||>__1», `OmegaChecks.InitCompiler.OperatorSyntax.orM),
  (`«term_<&&>_», `«_aux_Init_Control_Basic___macroRules_term_<&&>__1», `OmegaChecks.InitCompiler.OperatorSyntax.andM),
  (`«term_>=>_», `«_aux_Init_Control_Basic___macroRules_term_>=>__1», `OmegaChecks.InitCompiler.OperatorSyntax.kleisliRight),
  (`«term_<=<_», `«_aux_Init_Control_Basic___macroRules_term_<=<__1», `OmegaChecks.InitCompiler.OperatorSyntax.kleisliLeft),
  (`«term_=<<_», `«_aux_Init_Control_Basic___macroRules_term_=<<__1», `OmegaChecks.InitCompiler.OperatorSyntax.bindLeft)]

public def polymorphicRangeRules : Array (Name × Name × Name) := #[
  (`Std.«term_...=_», `Std.«_aux_Init_Data_Range_Polymorphic_PRange___macroRules_Std_term_...=__1», `OmegaChecks.InitCompiler.PolymorphicRangeSyntax.polymorphicRange),
  (`Std.«term*...=_», `Std.«_aux_Init_Data_Range_Polymorphic_PRange___macroRules_Std_term*...=__1», `OmegaChecks.InitCompiler.PolymorphicRangeSyntax.polymorphicRange),
  (`Std.«term_...*», `Std.«_aux_Init_Data_Range_Polymorphic_PRange___macroRules_Std_term_...*_1», `OmegaChecks.InitCompiler.PolymorphicRangeSyntax.polymorphicRange),
  (`Std.«term*...*», `Std.«_aux_Init_Data_Range_Polymorphic_PRange___macroRules_Std_term*...*_1», `OmegaChecks.InitCompiler.PolymorphicRangeSyntax.polymorphicRange),
  (`Std.«term_<...=_», `Std.«_aux_Init_Data_Range_Polymorphic_PRange___macroRules_Std_term_<...=__1», `OmegaChecks.InitCompiler.PolymorphicRangeSyntax.polymorphicRange),
  (`Std.«term_<...*», `Std.«_aux_Init_Data_Range_Polymorphic_PRange___macroRules_Std_term_<...*_1», `OmegaChecks.InitCompiler.PolymorphicRangeSyntax.polymorphicRange),
  (`Std.«term_...<_», `Std.«_aux_Init_Data_Range_Polymorphic_PRange___macroRules_Std_term_...<__1», `OmegaChecks.InitCompiler.PolymorphicRangeSyntax.polymorphicRange),
  (`Std.«term_..._», `Std.«_aux_Init_Data_Range_Polymorphic_PRange___macroRules_Std_term_...__1», `OmegaChecks.InitCompiler.PolymorphicRangeSyntax.polymorphicRange),
  (`Std.«term*...<_», `Std.«_aux_Init_Data_Range_Polymorphic_PRange___macroRules_Std_term*...<__1», `OmegaChecks.InitCompiler.PolymorphicRangeSyntax.polymorphicRange),
  (`Std.«term*..._», `Std.«_aux_Init_Data_Range_Polymorphic_PRange___macroRules_Std_term*...__1», `OmegaChecks.InitCompiler.PolymorphicRangeSyntax.polymorphicRange),
  (`Std.«term_<...<_», `Std.«_aux_Init_Data_Range_Polymorphic_PRange___macroRules_Std_term_<...<__1», `OmegaChecks.InitCompiler.PolymorphicRangeSyntax.polymorphicRange),
  (`Std.«term_<..._», `Std.«_aux_Init_Data_Range_Polymorphic_PRange___macroRules_Std_term_<...__1», `OmegaChecks.InitCompiler.PolymorphicRangeSyntax.polymorphicRange)]

public def operatorRules? (owner : Name) : Option (Array (Name × Name × Name)) :=
  match owner with
  | `Init.GetElem => some indexRules
  | `Init.Control.Basic => some controlRules
  | `Init.Data.Range.Polymorphic.PRange => some polymorphicRangeRules
  | _ => none

public def controlPrinters : Array (Name × Name) := #[
  (`Functor.mapRev, `_aux_Init_Control_Basic___unexpand_Functor_mapRev_1),
  (`orM, `_aux_Init_Control_Basic___unexpand_orM_1),
  (`andM, `_aux_Init_Control_Basic___unexpand_andM_1),
  (`Bind.kleisliRight, `_aux_Init_Control_Basic___unexpand_Bind_kleisliRight_1),
  (`Bind.kleisliLeft, `_aux_Init_Control_Basic___unexpand_Bind_kleisliLeft_1),
  (`Bind.bindLeft, `_aux_Init_Control_Basic___unexpand_Bind_bindLeft_1)]

public def listLiteralMacro := (`«term[_]», `OmegaChecks.InitCompiler.ListLiteralSyntax.literal)
public def arrayLiteralMacro := (`«term#[_,]», `OmegaChecks.InitCompiler.ListLiteralSyntax.arrayLiteral)
public def listTailMacro := (`«term%[_|_]», `OmegaChecks.InitCompiler.ListLiteralSyntax.withTail)

public def notationExtraMacros := #[
  (`«term∃_,_», `OmegaChecks.InitCompiler.ExplicitBinderSyntax.existential),
  (`«termExists_,_», `OmegaChecks.InitCompiler.ExplicitBinderSyntax.existential),
  (`«termΣ_,_», `OmegaChecks.InitCompiler.ExplicitBinderSyntax.sigma),
  (`«termΣ'_,_», `OmegaChecks.InitCompiler.ExplicitBinderSyntax.psigma),
  (`«term_×__1», `OmegaChecks.InitCompiler.ExplicitBinderSyntax.product),
  (`«term_×'__1», `OmegaChecks.InitCompiler.ExplicitBinderSyntax.pproduct),
  (`Lean.convCalc_, `Lean._aux_Init_NotationExtra___macroRules_Lean_convCalc__1),
  (`tacticFunext___, `_aux_Init_NotationExtra___macroRules_tacticFunext____1), listTailMacro]

public def grindParsers := (#[
    `resetGrindAttrs].map (`Lean.Parser ++ ·)) ++
  (#[
    `grindEqBoth, `grindEqRhs, `grindEq, `grindEqBwd, `grindBwd,
    `grindFwd, `grindRL, `grindLR, `grindUsr, `grindCasesEager,
    `grindCases, `grindIntro, `grindExt, `grindGen, `grindSym,
    `grindInj, `grindFunCC, `grindHomPred, `grindHom, `grindNorm,
    `grindUnfold, `grindDef, `grind, `grind!, `grind?,
    `grind!?, `lia, `lia!, `lia?, `lia!?].map (`Lean.Parser.Attr ++ ·)) ++
  (#[
    `quot].map (`Lean.Parser.Attr.grind_mod ++ ·)) ++
  (#[
    `grind, `grindTrace, `sym, `cutsat, `lia,
    `grind_order, `grind_linarith, `grobner].map (`Lean.Parser.Tactic ++ ·)) ++
  (#[
    `grind_filter_, `«grind_filterGen<_», `«grind_filterGen=_», `«grind_filterGen!=_», `«grind_filterGen≤_»,
    `«grind_filterGen<=_», `«grind_filterGen>_», `«grind_filterGen≥_», `«grind_filterGen>=_», `«grind_filter(_)»,
    `«grind_filter_&&_», `«grind_filter_||_», `grind_filter!_, `paren, `skip,
    `lia, `ring, `ac, `linarith, `sorry,
    `instantiate, `use, `showAsserted, `showTrue, `showFalse,
    `showEqcs, `showCases, `showState, `showLocalThms, `showTerm,
    `showGoals, `grind_ref_, `«grind_ref__/__», `grind_ref__1, `cases,
    `casesTrace, `casesNext, `done, `finish, `finishTrace,
    `have, `nestedTacticCore, `allGoals, `focus, `next,
    `«grind·_», `case, `anyGoals, `«grind_<;>_», `first,
    `grindTry_, `failIfSuccess, `grindAdmit, `fail, `grindRepeat_,
    `renameI, `exposeNames, `setOption, `setConfig, `haveSilent,
    `mbtc, `symIntro, `symIntroLight, `symIntros, `symIntrosLight,
    `symApply, `symInternalize, `symInternalizeAll, `symByContra, `symSimp,
    `symDSimp, `symRw, `grindExact_, `symCbv, `symLiftLets,
    `symLetToHave, `bvNormalize, `bvDecide, `bvTrace, `bvCheck,
    `bvDecidePush, `withAnnotateState].map (`Lean.Parser.Tactic.Grind ++ ·)) ++
  (#[
    `quot].map (`Lean.Parser.Tactic.Grind.grind ++ ·)) ++
  (#[
    `quot].map (`Lean.Parser.Tactic.Grind.grind_filter ++ ·)) ++
  (#[
    `quot].map (`Lean.Parser.Tactic.Grind.grind_ref ++ ·))

public def grindPropagatorParsers := #[
  `Lean.Parser.«command_Grind_propagator___(_):=_», `Lean.Parser.«command_Builtin_grind_propagator____:=_»,
  `Lean.Parser.grindPropagatorBuiltinAttr, `Lean.Grind.grindLintCheck, `Lean.Grind.grindLintInspect,
  `Lean.Grind.grindLintMute, `Lean.Grind.grindLintSkip]

public def grindPropagatorMacro :=
  (`Lean.Parser.«command_Builtin_grind_propagator____:=_»,
   `OmegaChecks.InitCompiler.SimprocSyntax.builtinGrindPropagator)

public def constructiveGrindMacro := (`Lean.Parser.Tactic.grind, `OmegaChecks.InitCompiler.SimprocSyntax.constructiveGrind)

public def interactiveGrindMacros := #[
  (`Lean.Parser.Tactic.Grind.use,
    `Lean.Parser.Tactic.Grind._aux_Init_Grind_Interactive___macroRules_Lean_Parser_Tactic_Grind_use_1),
  (`Lean.Parser.Tactic.Grind.«grind·_»,
    `Lean.Parser.Tactic.Grind.«_aux_Init_Grind_Interactive___macroRules_Lean_Parser_Tactic_Grind_grind·__1»),
  (`Lean.Parser.Tactic.Grind.«grind_<;>_»,
    `Lean.Parser.Tactic.Grind.«_aux_Init_Grind_Interactive___macroRules_Lean_Parser_Tactic_Grind_grind_<;>__1»),
  (`Lean.Parser.Tactic.Grind.grindTry_,
    `Lean.Parser.Tactic.Grind._aux_Init_Grind_Interactive___macroRules_Lean_Parser_Tactic_Grind_grindTry__1),
  (`Lean.Parser.Tactic.Grind.grindAdmit,
    `Lean.Parser.Tactic.Grind._aux_Init_Grind_Interactive___macroRules_Lean_Parser_Tactic_Grind_grindAdmit_1),
  (`Lean.Parser.Tactic.Grind.grindRepeat_,
    `Lean.Parser.Tactic.Grind._aux_Init_Grind_Interactive___macroRules_Lean_Parser_Tactic_Grind_grindRepeat__1),
  (`Lean.Parser.Tactic.Grind.symIntroLight,
    `Lean.Parser.Tactic.Grind._aux_Init_Grind_Interactive___macroRules_Lean_Parser_Tactic_Grind_symIntroLight_1),
  (`Lean.Parser.Tactic.Grind.symIntrosLight,
    `Lean.Parser.Tactic.Grind._aux_Init_Grind_Interactive___macroRules_Lean_Parser_Tactic_Grind_symIntrosLight_1),
  (`Lean.Parser.Tactic.Grind.grindExact_,
    `Lean.Parser.Tactic.Grind._aux_Init_Grind_Interactive___macroRules_Lean_Parser_Tactic_Grind_grindExact__1)]

public def symParsers := (#[
    `sym_simproc.quot, `sym_discharger.quot, `ground, `telescope, `control, `arrowTelescope, `rewriteSet, `rewriteInline, `self, `none, `andThen, `orElse, `simprocParen, `dischSelf, `dischNone, `dischParen, `dischGrind].map (`Lean.Parser.Sym.Simp ++ ·)) ++
  (#[
    `sym_dsimproc.quot, `none, `ground, `beta, `zeta, `zetaDelta, `proj, `reduceMatch, `andThen, `orElse, `dsimprocParen].map (`Lean.Parser.Sym.DSimp ++ ·)) ++
  (#[
    `sym_simp_field.quot, `symSimpFieldPre, `symSimpFieldPost, `symSimpFieldMaxSteps, `symSimpFieldMaxDischargeDepth, `registerSymSimp, `sym_dsimp_field.quot, `symDSimpFieldPre, `symDSimpFieldPost, `symDSimpFieldMaxSteps, `registerSymDSimp].map (`Lean.Parser.Command ++ ·))

public def simprocParsers := #[
  `Lean.Parser.«command__Simproc__[_]_(_):=_»,
  `Lean.Parser.«command__Dsimproc__[_]_(_):=_»,
  `Lean.Parser.«command_Simproc_decl_(_):=_»,
  `Lean.Parser.«command_Dsimproc_decl_(_):=_»,
  `Lean.Parser.«command__Builtin_simproc__[_]_(_):=_»,
  `Lean.Parser.«command__Builtin_dsimproc__[_]_(_):=_»,
  `Lean.Parser.«command_Builtin_simproc_decl_(_):=_»,
  `Lean.Parser.«command_Builtin_dsimproc_decl_(_):=_»,
  `Lean.Parser.simprocPattern,
  `Lean.Parser.simprocPatternBuiltin,
  `Lean.Parser.Attr.simprocAttr,
  `Lean.Parser.Attr.sevalprocAttr,
  `Lean.Parser.Attr.simprocBuiltinAttr,
  `Lean.Parser.Attr.sevalprocBuiltinAttr]
public def simprocMacros := #[
  (`Lean.Parser.«command_Simproc_decl_(_):=_», `OmegaChecks.InitCompiler.SimprocSyntax.simprocDecl),
  (`Lean.Parser.«command_Dsimproc_decl_(_):=_», `OmegaChecks.InitCompiler.SimprocSyntax.dsimprocDecl),
  (`Lean.Parser.«command_Builtin_simproc_decl_(_):=_», `OmegaChecks.InitCompiler.SimprocSyntax.builtinSimprocDecl),
  (`Lean.Parser.«command_Builtin_dsimproc_decl_(_):=_», `OmegaChecks.InitCompiler.SimprocSyntax.builtinDsimprocDecl),
  (`Lean.Parser.«command__Simproc__[_]_(_):=_», `OmegaChecks.InitCompiler.SimprocSyntax.regularSimproc),
  (`Lean.Parser.«command__Dsimproc__[_]_(_):=_», `OmegaChecks.InitCompiler.SimprocSyntax.regularDSimproc),
  (`Lean.Parser.«command__Builtin_simproc__[_]_(_):=_», `OmegaChecks.InitCompiler.SimprocSyntax.builtinSimproc),
  (`Lean.Parser.«command__Builtin_dsimproc__[_]_(_):=_», `OmegaChecks.InitCompiler.SimprocSyntax.builtinDsimproc)]

public def cbvSimprocParsers := #[
  `Lean.Parser.«command__Cbv_simproc____(_):=_»,
  `Lean.Parser.«command_Cbv_simproc_decl_(_):=_»,
  `Lean.Parser.«command__Builtin_cbv_simproc____(_):=_»,
  `Lean.Parser.«command_Builtin_cbv_simproc_decl_(_):=_»,
  `Lean.Parser.cbvSimprocPattern,
  `Lean.Parser.cbvSimprocPatternBuiltin,
  `Lean.Parser.Attr.cbvSimprocAttr,
  `Lean.Parser.Attr.cbvSimprocBuiltinAttr]
public def cbvSimprocMacros := #[
  (`Lean.Parser.«command_Cbv_simproc_decl_(_):=_», `OmegaChecks.InitCompiler.SimprocSyntax.cbvDecl),
  (`Lean.Parser.«command_Builtin_cbv_simproc_decl_(_):=_», `OmegaChecks.InitCompiler.SimprocSyntax.builtinCbvDecl),
  (`Lean.Parser.«command__Cbv_simproc____(_):=_», `OmegaChecks.InitCompiler.SimprocSyntax.cbv),
  (`Lean.Parser.«command__Builtin_cbv_simproc____(_):=_», `OmegaChecks.InitCompiler.SimprocSyntax.builtinCbv)]

/-- Tactic and term parsers and expanders of the pinned try module. -/
public def tryParsers := #[`tryTrace, `tryTraceWith, `attemptAll, `attemptAllPar, `firstPar, `tryResult].map
  (`Lean.Parser.Tactic ++ ·) ++ #[`Lean.Parser.Command.registerTryTactic, `«tactic∎», `«term∎»]
public def tryMacros := #[(`«tactic∎», `«_aux_Init_Try___macroRules_tactic∎_1»),
  (`«term∎», `«_aux_Init_Try___macroRules_term∎_1»)]

/-- Parser actions registered in the pinned guard module. -/
public def guardParsers := #[`guardExpr, `guardExprConv, `guardTarget, `guardTargetConv,
  `guardHyp, `guardHypConv].map (`Lean.Parser.Tactic ++ ·) ++
  #[`Lean.Parser.Command.guardExprCmd, `Lean.Parser.Command.guardCmd]

/-- Parser declarations in the pinned Init.Meta grammar. -/
public def metaParsers := #[`Lean.termEval_prec_, `Lean.termEval_prio_] ++
  #[`tacticErw___, `declareSimpLikeTactic, `simpAutoUnfold, `simpArith, `simpArithBang,
    `simpAllAutoUnfold, `simpAllArith, `simpAllArithBang, `dsimpAutoUnfold].map (`Lean.Parser.Tactic ++ ·)

/-- The three command expansions generate separate hygienic implementations of expandSimp. -/
private def simpExpander (scope : Nat) : Name :=
  ((((`Lean.Parser.Tactic.expandSimp.«_@».Init.Meta).num scope).str "_hygCtx").str "_hyg").num 3

public def metaTacticMacros := #[
  (`Lean.Parser.Tactic.tacticErw___, `OmegaChecks.InitCompiler.ExtraTacticSyntax.rewriteDefault),
  (`Lean.Parser.Tactic.constructorBang, `OmegaChecks.InitCompiler.ExtraTacticSyntax.firstConstructor)]

public def metaMacros : Array (Name × Name) := metaTacticMacros ++ #[
  (`Lean.Parser.Tactic.simpAutoUnfold, simpExpander 4021577198),
  (`Lean.Parser.Tactic.simpAllAutoUnfold, simpExpander 3079349156),
  (`Lean.Parser.Tactic.dsimpAutoUnfold, simpExpander 4207919134)]

/-- Native parser constants named by the pinned Init.Tactics grammar. -/
private def tacticGrammarParsers : Array Name := by_elab
  let env ← getEnv
  let some owner := env.getModuleIdx? `Init.Tactics | throwError "missing Init.Tactics"
  let names := (Parser.parserExtension.ext.getModuleEntries env owner).filterMap fun entry =>
    match entry with
    | .global (.parser _ n _) | .scoped _ (.parser _ n _) => some n
    | _ => none
  return toExpr names

private def commonFrontendRoots := controlParsers.toArray ++
  #[`Lean.Parser.Tactic.simp, `Lean.Parser.Tactic.simpAll, `Lean.Parser.Tactic.dsimp] ++
  #[`Lean.«termMacro.trace[_]_», `OmegaChecks.InitCompiler.HostedInterpolation.expandTrace] ++
  grindPropagatorParsers ++ #[grindPropagatorMacro.2, constructiveGrindMacro.2] ++ grindParsers ++ interactiveGrindMacros.map Prod.snd ++ symParsers ++ simprocParsers ++ simprocMacros.map Prod.snd ++
  cbvSimprocParsers ++ cbvSimprocMacros.map Prod.snd ++
  tryParsers ++ tryMacros.map Prod.snd ++ #[`Lean.Try.markerUnexpander,
    `Lean.Grind.nestedProofUnexpander, `Lean.Grind.matchCondUnexpander, `Lean.Grind.eqMatchUnexpander,
    `Lean.Grind.offsetUnexpander, `Lean.Grind.natCastUnexpander, `Lean.Grind.markerUnexpander,
    `Lean.Grind.CommRing.OfCommSemiring.toQUnexpander] ++ (indexRules ++ controlRules ++ polymorphicRangeRules).map (·.1) ++ (indexRules ++ controlRules ++ polymorphicRangeRules).map (·.2.2) ++ controlPrinters.map Prod.snd ++
  guardParsers ++ metaParsers ++ metaMacros.map Prod.snd ++ listLiteralParsers ++ #[listLiteralMacro.2, arrayLiteralMacro.1, arrayLiteralMacro.2] ++
  convParsers ++ notationExtraParsers ++ convMacros.map Prod.snd ++
  (notationExtraMacros.map Prod.snd).toList.eraseDups.toArray ++ rcasesParsers ++ extraTacticParsers ++ extraTacticMacros.map Prod.snd ++ #[`Lean.binderPred.quot, `Lean.«termSatisfies_binder_pred%__»] ++
  binderActions.map Prod.fst ++ binderActions.map Prod.snd ++
  terminationParsers ++ (wellFoundedHandlers ++ arrayHandlers).map Prod.snd ++
  tactics ++ bitVecFrontend ++ #[`«termS!_», `OmegaChecks.InitCompiler.HostedInterpolation.expand,
    `Std.«termF!_», `OmegaChecks.InitCompiler.HostedInterpolation.expandFormat] ++
  #[`OmegaChecks.InitCompiler.ArrayPermSyntax.permutation, `OmegaChecks.InitCompiler.ArrayPermSyntax.expand,
    `OmegaChecks.InitCompiler.ArrayPermSyntax.printed, `OmegaChecks.InitCompiler.ArrayPermSyntax.unexpand,
    `OmegaChecks.InitCompiler.ArrayPermSyntax.vectorPermutation, `OmegaChecks.InitCompiler.ArrayPermSyntax.vectorExpand,
    `OmegaChecks.InitCompiler.ArrayPermSyntax.vectorPrinted, `OmegaChecks.InitCompiler.ArrayPermSyntax.vectorUnexpand] ++
  notationRoots `OmegaChecks.InitCompiler.SubarraySyntax sliceNotations ++
  notationRoots `OmegaChecks.InitCompiler.RangeSyntax rangeNotations ++ #[rangeBound, indexTactic] ++
  polymorphicRangeMacros.map (·.2.2) ++ tacticMacros.map Prod.snd

public def frontendRoots := (commonFrontendRoots.toList ++ tacticGrammarParsers.toList).eraseDups.toArray

private def standaloneParsers := #[
  (`OmegaInit.Grind.Annotated, `Lean.Parser.Command.grindAnnotated),
  (`OmegaInit.Internal.Order.Tactic, `Lean.Order.monotonicity)]

private def standaloneRoots := standaloneParsers.map Prod.snd

public def standaloneParserOwners := standaloneParsers.map Prod.fst

public def frontendOwners := #[`OmegaInit.Notation, `OmegaInit.Tactics] ++ standaloneParserOwners

public def parserModule (name : Name) : Option Name :=
  standaloneParsers.findSome? fun (owner, root) =>
    if root.isPrefixOf name then some owner else none

/-- Pinned default actions, in the order of each declaration's explicit optional binders.
The upstream maximum factory also uses the infimum projection in its first default. -/
private def defaultActions : List (Name × List Name) := [
  (`List.merge, [`leTactic]), (`List.mergeSort, [`leTactic]),
  (`Array.mergeSort, [`leTactic]), (`Subarray.mergeSort, [`leTactic]),
  (`Array.lex, [`tactic]), (`Vector.lex, [`tactic]), (`Array.insertionSort, [`tactic]), (`Array.qsort, [`tactic]),
  (`Array.qpartition, [`partitionIndex, `partitionIndex, `partitionIndex]), (`Vector.swap, [`arrayIndex, `arrayIndex]),
  (`Array.set, [`arrayIndex]), (`Array.swap, [`arrayIndex, `arrayIndex]),
  (`ByteArray.get, [`arrayIndex]),
  (`Std.IsPreorder.of_le, [`inferOrderInstance, `inferOrderInstance]),
  (`Std.IsLinearPreorder.of_le, [`inferOrderInstance, `inferOrderInstance]),
  (`Std.IsPartialOrder.of_le, [`inferOrderInstance, `inferOrderInstance, `inferOrderInstance]),
  (`Std.IsLinearOrder.of_le, [`inferOrderInstance, `inferOrderInstance, `inferOrderInstance]),
  (`Std.LawfulOrderMin.of_le_min_iff, [`orderInfLaw, `minEqOr]),
  (`Std.LawfulOrderMin.of_min_le, [`minEqOr]),
  (`Std.LawfulOrderMax.of_max_le_iff, [`orderInfLaw, `maxEqOr]),
  (`Std.LawfulOrderMax.of_le_max, [`maxEqOr])]

private def ringSignature (n : Name) :=
  [`Lean.Grind.Semiring.mk, `Lean.Grind.Ring.mk].any (fun c => n == c || n == c ++ `noConfusion) ||
    [`Lean.Grind.Semiring, `Lean.Grind.Ring, `Lean.Grind.CommSemiring, `Lean.Grind.CommRing].any
      (fun c => n == c ++ `mk._flat_ctor)

private def formatSignature (name : Name) :=
  [`Float.Model.Format.mk, `Float.Model.Format.mk.noConfusion, `Float.Model.Format.mk._flat_ctor].contains name

public def hasDefaults (name : Name) :=
  name == `List.lex || bitwiseTactics.any (fun t => t.getPrefix == name) || defaultActions.any (fun p => p.1 == name) ||
    ringSignature name || formatSignature name

public def helperPrefix := mkPrivateNameCore `OmegaInit.Tactics `OmegaInitFrontend
private def occurrenceSelectors := [`Lean.Meta.Occurrences, `Lean.Meta.Occurrences.all,
  `Lean.Meta.Occurrences.pos, `Lean.Meta.Occurrences.neg, `Lean.Meta.Occurrences.rec]
private def transparencyModes := [`Lean.Meta.TransparencyMode, `Lean.Meta.TransparencyMode.rec] ++
  [`all, `default, `reducible, `instances, `none, `implicit].map (`Lean.Meta.TransparencyMode ++ ·)

public def carrierName (name : Name) :=
  -- Lean's configuration evaluator recognizes list constructors by their literal names.
  [`List, `List.nil, `List.cons, `List.rec].contains name || occurrenceSelectors.contains name || transparencyModes.contains name ||
  name == `autoParam || (`Lean.Syntax).isPrefixOf name || (`Lean.ParserDescr).isPrefixOf name ||
    [`Lean.TrailingParserDescr, `Lean.Macro, `Lean.PrettyPrinter.Unexpander].contains name

private def rename (original isolated : Environment) (name : Name) : Name :=
  if carrierName name || frontendRoots.contains name || standaloneRoots.contains name then name
  else if isolated.contains (helperPrefix ++ name) then helperPrefix ++ name
  else if let some a := original.find? name then
    if isolated.getModuleIdxFor? name == isolated.getModuleIdx? `OmegaInit.Prelude &&
        isolated.find? name == some a then name else helperPrefix ++ name
  else helperPrefix ++ name

private partial def translate (mapName : Name → Name) (e : Expr) : Expr :=
  e.replace fun
    | .const n us => some (.const (mapName n) us)
    | .proj n i x => some (.proj (mapName n) i (translate mapName x))
    | .lit (.strVal s) =>
      let chars := mkConst (mapName `Char)
      let nil := mkApp (mkConst (mapName `List.nil) [.zero]) chars
      let list := s.toList.foldr (init := nil) fun c xs =>
        mkApp3 (mkConst (mapName `List.cons) [.zero]) chars
          (mkApp (mkConst (mapName `Char.ofNat)) (mkRawNatLit c.toNat)) xs
      some (mkApp (mkConst (mapName `String.ofList)) list)
    | _ => none

private def copyConstant (mapName : Name → Name) (ci : ConstantInfo) : ConstantInfo := Id.run do
  let term := translate mapName
  let base (v : ConstantVal) := {v with name := mapName v.name, type := term v.type}
  match ci with
  | .defnInfo v => return .defnInfo {v with
      toConstantVal := base v.toConstantVal
      all := v.all.map mapName, value := term v.value}
  | .thmInfo v => return .thmInfo {v with
      toConstantVal := base v.toConstantVal
      all := v.all.map mapName, value := term v.value}
  | .opaqueInfo v => return .opaqueInfo {v with
      toConstantVal := base v.toConstantVal
      all := v.all.map mapName, value := term v.value}
  | .inductInfo v => return .inductInfo {v with
      toConstantVal := base v.toConstantVal
      ctors := v.ctors.map mapName, all := v.all.map mapName}
  | .ctorInfo v => return .ctorInfo {v with toConstantVal := base v.toConstantVal, induct := mapName v.induct}
  | .recInfo v =>
    -- The kernel names a minor premise after its constructor. A private constructor's
    -- physical name changes when its inductive is installed in the isolated module.
    let type := (term v.type).replace fun
      | .forallE n d b bi => if isPrivateName n && v.rules.any (·.ctor == n) then
          some (.forallE (mapName n) d b bi) else none
      | _ => none
    return .recInfo {v with
      toConstantVal := {base v.toConstantVal with type}
      all := v.all.map mapName
      rules := v.rules.map fun r => {r with ctor := mapName r.ctor, rhs := term r.rhs}}
  | _ => return ci

private abbrev Decls := Std.HashMap Name ConstantInfo

private def tacticRoots := `autoParam :: occurrenceSelectors ++ transparencyModes ++ frontendRoots.toList

private def syntaxClosure (original isolated : Environment) (roots : List Name) (checkInstalled := false) : CoreM Decls := do
  let mapName := rename original isolated
  let mut todo := roots
  let mut seen : NameSet := {}
  let mut decls := {}
  while let n :: rest := todo do
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := original.find? n | throwError "missing syntax dependency {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial then throwError "invalid syntax dependency {n}"
    let installed := mapName n
    let support := frontendRoots.contains installed || standaloneRoots.contains installed ||
      carrierName installed || helperPrefix.isPrefixOf installed
    if isolated.contains installed && !(checkInstalled && support) then continue
    if checkInstalled then
      if let .inductInfo i := ci then
        let nested := (List.range' 1 i.numNested).map (mkRecName i.all.head!).appendIndexAfter
        todo := i.all.map mkRecName ++ nested ++ i.ctors ++ todo
    let copied := copyConstant mapName ci
    decls := decls.insert copied.name copied
    let terms := ci.type :: (ci.value? (allowOpaque := true)).toList
    if terms.any (fun e => (e.find? fun v => v matches .lit (.strVal _)).isSome) then
      todo := [`List.nil, `List.cons, `Char, `Char.ofNat, `String.ofList] ++ todo
    todo := ci.getUsedConstantsAsSet.toList ++ todo
  return decls

private partial def addSyntaxConstant (decls : Decls) (n : Name) : StateT NameSet CoreM Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  let some ci := decls[n]? | return
  for dep in ci.getUsedConstantsAsSet do addSyntaxConstant decls dep
  if (← getEnv).contains n then return
  let decl ← match ci with
    | .defnInfo d => pure (.defnDecl d)
    | .thmInfo t => pure (.thmDecl t)
    | .opaqueInfo d => pure (.opaqueDecl d)
    | .inductInfo d =>
      let types ← d.all.mapM fun ind => do
        let i := decls[ind]!.inductiveVal!
        let ctors ← i.ctors.mapM fun c => do
          let .ctorInfo ctor := decls[c]! | throwError "missing constructor {c}"
          for dep in ctor.type.getUsedConstants do addSyntaxConstant decls dep
          return {name := c, type := ctor.type : Constructor}
        return {name := ind, type := i.type, ctors : InductiveType}
      pure (.inductDecl d.levelParams d.numParams types false)
    | .ctorInfo _ | .recInfo _ => return
    | _ => throwError "unsupported syntax dependency {n}"
  Lean.addDecl decl (forceExpose := true)

private def nativeClosure (original : Environment) (roots : List Name) : IO (NameMap IR.Decl) := do
  let mut pending := roots
  let mut result : NameMap IR.Decl := {}
  while let n :: rest := pending do
    pending := rest
    if result.contains n then continue
    let some code := IR.findEnvDecl original n | throw <| IO.userError s!"missing native syntax operation {n}"
    if let .extern .. := code then
      let some idx := original.getModuleIdxFor? n | throw <| IO.userError s!"missing native owner {n}"
      unless (original.getModulePackageByIdx? idx).isNone do throw <| IO.userError s!"unexpected native package {n}"
    result := result.insert n code
    pending := (IR.collectUsedDecls original [code]).toList ++ pending
  return result

/-- Reuse native declarations already exported by the strict prelude. -/
private def preludeNative (env : Environment) : NameSet := Id.run do
  let some idx := env.getModuleIdx? `OmegaInit.Prelude | return {}
  return (IR.declMapExt.getModuleEntries env idx).foldl (fun out d => out.insert d.name) {}

private def installDeclarations (isolated : Environment) (decls : Decls) : CoreM Unit := do
  let _ ← isolated.toKernelEnv.replay decls
  let _ ← (decls.toList.forM fun (n, _) => addSyntaxConstant decls n).run {}
  for (n, expected) in decls do
    let current ← getEnv
    let found := (current.setExporting false).find? n <|> current.toKernelEnv.find? n
    unless found == some expected do
      throwError "syntax declaration differs at {n}: elaborator {((current.setExporting false).find? n).isSome}, kernel {(current.toKernelEnv.find? n).isSome}"

/-- Lean's private table of the declarations written with `meta`. -/
public def metaTable : Name := metaExt.name

/-- Install a checked copy of the literal syntax type and the closed interpreter expression. -/
public def install : CoreM Unit := do
  let original ← importModules sources {} (level := .private)
  let isolated := (← getEnv).setExporting false
  installDeclarations isolated (← syntaxClosure original isolated tacticRoots)
  -- The interpreter resolves pinned external calls by their original, unprefixed native symbols.
  -- This prelude module contains type annotations and interpreter code only.
  modifyEnv fun e => frontendRoots.foldl markMeta (e.setModulePackage none)
  let some notationIdx := isolated.getModuleIdx? `OmegaInit.Notation
    | throwError "missing strict notation module"
  let shared := (IR.declMapExt.getModuleEntries isolated notationIdx).foldl
    (fun ns d => ns.insert d.name) (preludeNative isolated)
  for (n, code) in ← nativeClosure original frontendRoots.toList do
    if shared.contains n then continue
    modifyEnv fun env => IR.declMapExt.addEntry (declMetaExt.addEntry env n) code

/-- Keep each parser in its own topic and share only the support in Notation. -/
public def installStandalone : CoreM Unit := do
  let owner ← getMainModule
  let original ← importModules sources {} (level := .private)
  let isolated ← getEnv
  let decls ← syntaxClosure original isolated standaloneRoots.toList
  let select := fun n => (parserModule n).getD `OmegaInit.Notation == owner
  let decls := decls.toList.foldl (fun out (n, ci) => if select n then out.insert n ci else out) ({} : Decls)
  installDeclarations isolated decls
  modifyEnv fun e => (standaloneRoots.filter select).foldl markMeta (e.setModulePackage none)
  let shared := preludeNative isolated
  for (n, code) in ← nativeClosure original standaloneRoots.toList do
    if !select n || shared.contains n then continue
    modifyEnv fun env => IR.declMapExt.addEntry (declMetaExt.addEntry env n) code

public def annotate (name : Name) (type : Expr) : Expr := Id.run do
  let names := if name == `List.lex then [tactic] else
    ((defaultActions.lookup name).getD []).map (hosted ++ ·)
  let source := `Omega ++ name
  let pairs := if ringSignature name then
    ringFields.toList.map fun (field, action) => (`Omega ++ field, hosted ++ action)
  else if formatSignature name then
    [(`Omega.Float.Model.Format.hm._autoParam, hosted ++ `formatBound),
     (`Omega.Float.Model.Format.he._autoParam, hosted ++ `formatBound)]
  else if let some t := bitwiseTactics.find? (fun t => t.getPrefix == name) then
    [(`Omega ++ t, reflexivity)]
  else names.zipIdx.map fun (action, i) => (source.str s!"_auto_{2*i+1}", action)
  return type.replace fun e => do
    guard (e.isAppOfArity `Omega.autoParam 2)
    let action ← pairs.lookup (← e.appArg!.constName?)
    return mkApp2 (mkConst `autoParam e.getAppFn.constLevels!) e.appFn!.appArg! (mkConst action)

/-- A kernel-generated recursor derives its minor-premise binder name from the relocated
constructor. Compare the binder annotations and types in their original order. -/
private partial def recursorType (e : Expr) : Expr := e.replace fun
  | .forallE _ d b bi => some (.forallE .anonymous (recursorType d) (recursorType b) bi)
  | t => if t.isApp then some (mkApp (recursorType t.appFn!) (recursorType t.appArg!)) else none

/-- Frontend declarations checked against the translated pinned syntax and its dependencies. -/
public def checkedSupport (strict reference : Environment) : IO NameSet := do
  let shared ← (syntaxClosure reference strict standaloneRoots.toList true).toIO'
    {fileName := "<isolated frontend syntax>", fileMap := default} {env := strict}
  let closure ← if (strict.getModuleIdx? `OmegaInit.Tactics).isSome then
      (syntaxClosure reference strict tacticRoots true).toIO'
        {fileName := "<isolated frontend syntax>", fileMap := default} {env := strict}
    else pure {}
  let mut checked : NameSet := {}
  for (name, expected) in shared.toList ++ closure.toList.filter (fun (name, _) => !shared.contains name) do
    let owner := if shared.contains name then (parserModule name).getD `OmegaInit.Notation else `OmegaInit.Tactics
    let some idx := strict.getModuleIdx? owner | continue
    let some present := strict.find? name | throw <| IO.userError s!"missing syntax {name}"
    let sameType := present.type.equal expected.type || (present matches .recInfo _) &&
      (recursorType present.type).equal (recursorType expected.type)
    unless strict.getModuleIdxFor? name == some idx && present == expected && sameType &&
        (present.value? (allowOpaque := true)).map ExprStructEq.mk ==
          (expected.value? (allowOpaque := true)).map ExprStructEq.mk do
      throw <| IO.userError s!"incorrect isolated syntax dependency {name}"
    checked := checked.insert name
  return checked

private def indexNativeOperations (entries : Array IR.Decl) : NameMap (Array IR.Decl) :=
  entries.foldl (init := {}) fun byName decl =>
    byName.insert decl.name (((byName.find? decl.name).getD #[]).push decl)

private def checkNativeOperation (entries : Array IR.Decl) (name : Name) (code : IR.Decl) : IO Unit := do
  let #[actual] := entries.filter (·.name == name)
    | throw <| IO.userError s!"expected a unique native frontend operation {name}"
  -- Hash-cons both trees to compare all fields, including compiler annotations.
  let pair := ShareCommon.shareCommon' (actual, code)
  unless (unsafe ptrEq pair.1 pair.2) do throw <| IO.userError s!"incorrect native frontend operation {name}"

private def checkNativeSyntax (strict reference : Environment) : IO Unit := do
  let standalone ← nativeClosure reference standaloneRoots.toList
  let shared := preludeNative strict
  for (name, code) in standalone do
    let owner := if shared.contains name then `OmegaInit.Prelude else (parserModule name).getD `OmegaInit.Notation
    let some idx := strict.getModuleIdx? owner | continue
    checkNativeOperation (IR.declMapExt.getModuleEntries strict idx) name code
  let some owner := strict.getModuleIdx? `OmegaInit.Tactics | return
  let expected ← nativeClosure reference frontendRoots.toList
  let exported := IR.declMapExt.getModuleEntries strict owner
  let marked := declMetaExt.getModuleEntries strict owner (level := .private)
  -- Typed Omega descriptors compile their string constants to private lifted values.
  -- Count the exact module-local IR reachable from each checked public descriptor.
  let localCode : NameMap IR.Decl := exported.foldl (fun m d => m.insert d.name d) {}
  let roots := (pinnedTacticDescriptors reference strict).map (`Omega ++ ·)
  let mut queue := roots.toList
  let mut lifted : NameSet := {}
  while let head :: tail := queue do
    queue := tail
    if lifted.contains head then continue
    let some decl := localCode.find? head | continue
    unless roots.any (·.isPrefixOf head) do continue
    lifted := lifted.insert head
    queue := (IR.collectUsedDecls strict [decl]).toList ++ queue
  let owned := ((expected.toList.toArray.map Prod.fst).filter fun n =>
    !shared.contains n && !standalone.contains n) ++ lifted.toArray
  unless marked == owned.qsort Name.quickLt &&
      (metaExt.getModuleEntries strict owner).qsort Name.quickLt ==
        (frontendRoots ++ roots).qsort Name.quickLt do
    throw <| IO.userError s!"incorrect native frontend declaration set: missing {owned.filter (!marked.contains ·)}, extra {marked.filter (!owned.contains ·)}"
  let exportedByName := indexNativeOperations exported
  let preludeByName := (strict.getModuleIdx? `OmegaInit.Prelude).map fun idx =>
    indexNativeOperations (IR.declMapExt.getModuleEntries strict idx)
  for (name, code) in expected do
    if standalone.contains name then continue
    let entries ← if shared.contains name then do
      let some prelude := preludeByName | throw <| IO.userError "missing strict prelude"
      unless !exportedByName.contains name do
        throw <| IO.userError s!"incorrect owner for native frontend arithmetic {name}"
      pure prelude
    else pure exportedByName
    checkNativeOperation ((entries.find? name).getD #[]) name code

public def checkedNames (strict : Environment) : IO NameSet := do
  if (strict.getModuleIdx? `OmegaInit.Notation).isNone then return {}
  let reference ← importModules sources
    {} (level := .private)
  checkNativeSyntax strict reference
  checkedSupport strict reference

/-- Recover the strict signature for comparison with the pinned constant. Its frontend
annotation, syntax expression and original signature are checked independently. -/
public def originalInterface (strict reference : Environment) (actual : ConstantInfo)
    (originalType : Expr) : IO ConstantInfo := do
  if actual.type.equal originalType then return actual
  let name := actual.name.replacePrefix `Omega .anonymous
  -- The build and reference environments can store convertible levels, e.g. max 1 (u+1) and u+1.
  let normalize := fun (e : Expr) => e.replaceLevel (some ∘ Level.normalize)
  unless hasDefaults name && (normalize actual.type).equal (normalize (annotate name originalType)) &&
      (Kernel.check strict {} originalType).isOk && Kernel.isDefEqGuarded strict {} actual.type originalType do
    throw <| IO.userError s!"incorrect strict default annotation for {name}"
  if let some defaultTactic := bitwiseTactics.find? (fun n => actual.name == `Omega ++ n.getPrefix) then
    unless Kernel.isDefEqGuarded reference {} (mkConst defaultTactic)
        (mkConst `Nat.bitwise_div_two_pow._auto_9) do
      throw <| IO.userError s!"unexpected upstream default tactic for {actual.name}"
  discard <| checkedNames strict
  match actual with
  | .defnInfo d => return .defnInfo {d with type := originalType}
  | .thmInfo t => return .thmInfo {t with type := originalType}
  | .axiomInfo a => return .axiomInfo {a with type := originalType}
  | .ctorInfo c => return .ctorInfo {c with type := originalType}
  | .recInfo r => return .recInfo {r with type := originalType}
  | _ => throw <| IO.userError s!"unexpected default annotation on {name}"

end OmegaChecks.InitCompiler.AutoParam
