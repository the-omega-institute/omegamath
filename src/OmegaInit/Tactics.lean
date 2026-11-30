module
public import Init.Tactics
public meta import OmegaInit.Notation
public import OmegaInit.Prelude
public meta import OmegaInit.Prelude

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (autoParam tacticGet_elem_tactic tacticGet_elem_tactic_extensible tacticGet_elem_tactic_trivial «term‹_›»)
end Omega
namespace Omega.Lean.Parser.Attr
export _root_.Lean.Parser.Attr (method_specs_simp normCastLabel norm_cast simp wf_preprocess «cbv_eval»)
end Omega.Lean.Parser.Attr
namespace Omega.Lean.Parser.Syntax
export _root_.Lean.Parser.Syntax (exact?)
end Omega.Lean.Parser.Syntax
namespace Omega.Lean.Parser.Tactic
export _root_.Lean.Parser.Tactic (acNf0 acRfl allGoals anyGoals apply apply? applyAssumption applyRfl applyRules as_aux_lemma assumption bvCheck bvDecide bvNormalize bvTrace bvTypes case case' cases cbv change classical clear clearValue clearValueArg clearValueHyp clearValueStar config configItem congr constructor constructorBang contradiction dbgTrace decide decide_cbv delta discharger done dsimp dsimpArg dsimpArgs dsimpTrace dsimpTraceArgsRest elimTarget eqRefl exact exact? exposeNames extractLets fail failIfSuccess falseOrByContra first focus funCases funInduction generalize generalizeArg impossible induction inductionAlt inductionAltLHS inductionAlts injection injections intro intros left letToHave letrec liftLets location locationHyp locationType locationWildcard massumptionMacro mcasesMacro mclearMacro mconstructorMacro mexactMacro mexfalsoMacro mexistsMacro mframeMacro mhaveMacro mintroMacro mleaveMacro mleftMacro mpureIntroMacro mpureMacro mrefineMacro mrenameIMacro mreplaceMacro mrevertMacro mrightMacro mspecMacro mspecializeMacro mspecializePureMacro mstartMacro mstopMacro mvcgenMacro nativeDecide negConfigItem normCast0 normCastAddElim omega optConfig paren posConfigItem pushCast refine refine' rename renameI repeat' repeat1' replace revert rewriteSeq rewrites? rewrites_forbidden right rotateLeft rotateRight runTac rwRule rwRuleSeq rwSeq rwa rwaAt rwaAtLegacyLocation showTerm showTermElab simp simpAll simpAllTrace simpAllTraceArgsRest simpArg simpArgs simpErase simpLemma simpPost simpPre simpStar simpTrace simpTraceArgsRest simpa simpaArgsRest simpaUsingBang simpaUsingBangArgsRest skip sleep solveByElim specialize split subst substEqs substVars suggestions symm symmSaturate tacDepIfThenElse tacIfThenElse tacticAc_nf_ tacticAdmit tacticAnd_intros tacticAssumption_mod_cast_ tacticBv_omega tacticDsimp?!_ tacticExfalso tacticHave' tacticHaveI__ tacticHave__ tacticInfer_instance tacticLet'__ tacticLetI__ tacticLet__ tacticNofun tacticNorm_cast__ tacticRefine_lift'_ tacticRefine_lift_ tacticRepeat_ tacticRfl tacticRfl' tacticSimp?!_ tacticSimp_all?!_ tacticSimpa!_ tacticSimpa!__1 tacticSimpa?!_ tacticSimpa?!__1 tacticSimpa?_ tacticSimpa?__1 tacticSorry tacticStop_ tacticSuffices_ tacticTrivial tacticTry_ tacticUnhygienic_ traceMessage traceState unfold valConfigItem vcgenMacro withAnnotateState withImplicit withReducible withReducibleAndInstances withUnfoldingAll withUnfoldingNone «by?» «show» «tacticExists_,,» «tacticNext_=>_» «tacticNomatch_,,» «tactic_<;>_»)
end Omega.Lean.Parser.Tactic
namespace Omega.Lean.Parser.Tactic.SolveByElim
export _root_.Lean.Parser.Tactic.SolveByElim (arg args erase star using_)
end Omega.Lean.Parser.Tactic.SolveByElim
