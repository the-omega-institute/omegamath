module
public import Init.Core
public import OmegaInit.SizeOf
public import OmegaInit.Tactics

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Array.mk.inj Char.mk.inj Decidable.byCases.match_1 DoResultBC DoResultBC.break.elim DoResultBC.continue.elim DoResultPR DoResultPR.pure.elim DoResultPR.return.elim DoResultPRBC DoResultPRBC.break.elim DoResultPRBC.continue.elim DoResultPRBC.pure.elim DoResultPRBC.return.elim DoResultSBC DoResultSBC.break.elim DoResultSBC.continue.elim DoResultSBC.pureReturn.elim EmptyCollection Equivalence Exists Fin.mk.inj ForIn ForIn' ForInStep ForInStep.done.elim ForInStep.yield.elim ForInStep.yield.inj ForInStep.yield.noConfusion HasEquiv HasSSubset HasSubset Iff InvImage LawfulBEq Lean.Name.num.inj Lean.Name.str.inj List.cons.inj Nat.succ.inj Ne Ne.intro Ne.irrefl Ne.symm NonScalar Not.elim Not.imp Not.intro Option.some.inj PNonScalar PSigma PSum PSum.inl.elim PSum.inr.elim Prod.mk.inj Quot.exists_rep Quot.hrecOn Quot.indBeta Quot.indep Quot.inductionOn Quot.liftBeta Quotient Quotient.exists_rep Quotient.hrecOn Quotient.ind Quotient.inductionOn Quotient.inductionOn₂ Quotient.inductionOn₃ Quotient.ind₂ Quotient.lift Quotient.liftOn Quotient.liftOn₂ Quotient.lift₂ Quotient.mk Quotient.mk' ReflBEq Setoid Sigma Squash Squash.ind Squash.lift Squash.mk Subrelation Subsingleton Subtype.instDecidableEq.match_1 Subtype.mk.inj Sum Sum.inl.elim Sum.inl.inj Sum.inl.noConfusion Sum.inr.elim Sum.inr.inj Sum.inr.noConfusion Task Task.Priority.dedicated Task.Priority.default Task.Priority.max Thunk UInt16.ofBitVec.inj UInt32.ofBitVec.inj UInt64.ofBitVec.inj UInt8.ofBitVec.inj USize.ofBitVec.inj and_comm apply_eqRec beq_false_of_ne beq_iff_eq beq_of_eq bne cast_eq cast_heq decidable_of_decidable_of_eq decidable_of_decidable_of_iff decidable_of_decidable_of_iff.match_1 decide_false decide_true dif_neg dif_pos dite_eq_left dite_eq_right eagerReduce eqRec_heq eqRec_heq_iff eq_comm eq_self_iff_true equivalence_true false_iff_true false_imp_iff false_ne_true false_of_ne false_of_true_eq_false false_of_true_iff_false flip flip.eq_1 flip_flip ge_iff_le gt_iff_lt heq_comm heq_eqRec_iff heq_of_eqRec_eq heq_of_eq_of_heq heq_of_heq_of_eq heq_self_iff_true id.eq_1 id_def if_neg if_pos iff_comm iff_def iff_def' iff_false_intro iff_false_left iff_false_right iff_iff_implies_and_implies iff_not_self iff_of_eq iff_of_false iff_of_true iff_true_intro iff_true_left iff_true_right imp_congr imp_congr_ctx imp_congr_left imp_congr_right imp_false imp_iff_not imp_iff_right imp_imp_imp imp_intro imp_not_comm imp_not_self imp_self imp_true_iff inline inline.eq_1 instBEqOption instBEqOption.beq instBEqProd instDecidableDite instDecidableEqEmpty instDecidableEqOfLawfulBEq instDecidableEqOfLawfulBEq.match_1 instDecidableEqPEmpty instDecidableEqPSigma instDecidableEqPSigma.match_1 instDecidableEqPSigma.match_3 instDecidableEqPSigma.match_5 instDecidableEqPUnit instDecidableEqProd instDecidableEqProd.match_1 instDecidableEqProd.match_3 instDecidableEqSigma instDecidableEqSigma.match_1 instDecidableEqSigma.match_3 instDecidableEqSigma.match_5 instDecidableEqSum instDecidableEqSum.decEq instDecidableEqSum.decEq.match_1 instDecidableFalse instDecidableIff instDecidableIff.match_1 instDecidableTrue instHasEquivOfSetoid instInhabitedForInStep instInhabitedForInStep.default instInhabitedMProd instInhabitedNonScalar instInhabitedNonScalar.default instInhabitedPNonScalar instInhabitedPNonScalar.default instInhabitedPProd instInhabitedPUnit instInhabitedProd instInhabitedProp instInhabitedThunk instInhabitedTrue instInhabitedTrue.default instLawfulBEq instLawfulBEqChar instLawfulBEqString instNonemptyProd instSubsingletonDecidable instSubsingletonPUnit instTransIff iteInduction ite_eq_left ite_eq_right le_of_le_of_eq lt_of_eq_of_lt mt ne_comm ne_false_of_self ne_self_iff_false ne_true_of_not neq_of_not_iff noConfusionEnum noConfusionTypeEnum not_congr not_eq_of_beq_eq_false not_false not_false_iff not_iff_false_intro not_not_intro not_not_not not_not_of_not_imp not_of_iff_false not_of_not_imp not_true of_iff_true optParam_eq or_comm proof_irrel strictAnd strictOr toBoolUsing trivial true_eq_false_of_false true_iff_false true_imp_iff true_ne_false type_eq_of_heq)
end Omega
namespace Omega.And
export _root_.And (comm elim symm)
end Omega.And
namespace Omega.BEq
export _root_.BEq (refl rfl)
end Omega.BEq
namespace Omega.Bool
export _root_.Bool (of_not_eq_false of_not_eq_true)
end Omega.Bool
namespace Omega.Decidable
export _root_.Decidable (byCases byContradiction em not_and_iff_or_not of_not_not)
end Omega.Decidable
namespace Omega.DoResultBC
export _root_.DoResultBC (casesOn ctorElim ctorElimType ctorIdx rec recOn «break» «continue»)
end Omega.DoResultBC
namespace Omega.DoResultPR
export _root_.DoResultPR (casesOn ctorElim ctorElimType ctorIdx pure rec recOn «return»)
end Omega.DoResultPR
namespace Omega.DoResultPRBC
export _root_.DoResultPRBC (casesOn ctorElim ctorElimType ctorIdx pure rec recOn «break» «continue» «return»)
end Omega.DoResultPRBC
namespace Omega.DoResultSBC
export _root_.DoResultSBC (casesOn ctorElim ctorElimType ctorIdx pureReturn rec recOn «break» «continue»)
end Omega.DoResultSBC
namespace Omega.Empty
export _root_.Empty (elim)
end Omega.Empty
namespace Omega.EmptyCollection
export _root_.EmptyCollection (casesOn emptyCollection mk rec recOn)
end Omega.EmptyCollection
namespace Omega.Eq
export _root_.Eq (comm mp mpr ndrecOn substr to_iff)
end Omega.Eq
namespace Omega.Equivalence
export _root_.Equivalence (casesOn mk rec recOn refl symm trans)
end Omega.Equivalence
namespace Omega.Exists
export _root_.Exists (casesOn elim intro rec recOn)
end Omega.Exists
namespace Omega.ForIn
export _root_.ForIn (casesOn forIn mk rec recOn)
end Omega.ForIn
namespace Omega.ForIn'
export _root_.ForIn' (casesOn forIn' mk rec recOn)
end Omega.ForIn'
namespace Omega.ForInStep
export _root_.ForInStep (casesOn ctorElim ctorElimType ctorIdx done noConfusion noConfusionType rec recOn yield)
end Omega.ForInStep
namespace Omega.Function
export _root_.Function (comp_apply comp_const comp_def comp_id const_apply const_comp false_comp id_comp true_comp)
end Omega.Function
namespace Omega.HEq
export _root_.HEq (comm homo_ndrec ndrec ndrecOn subst symm trans)
end Omega.HEq
namespace Omega.HasEquiv
export _root_.HasEquiv (Equiv casesOn mk rec recOn)
end Omega.HasEquiv
namespace Omega.HasSSubset
export _root_.HasSSubset (SSubset casesOn mk rec recOn)
end Omega.HasSSubset
namespace Omega.HasSubset
export _root_.HasSubset (Subset casesOn mk rec recOn)
end Omega.HasSubset
namespace Omega.Iff
export _root_.Iff (casesOn comm elim intro mp mpr of_eq rec recOn refl rfl symm trans)
end Omega.Iff
namespace Omega.LawfulBEq
export _root_.LawfulBEq (casesOn eq_of_beq mk rec recOn toReflBEq)
end Omega.LawfulBEq
namespace Omega.Lean
export _root_.Lean (injEq_helper opaqueId)
end Omega.Lean
namespace Omega.Nat
export _root_.Nat (add_zero)
end Omega.Nat
namespace Omega.NonScalar
export _root_.NonScalar (casesOn mk rec recOn val)
end Omega.NonScalar
namespace Omega.Or
export _root_.Or (comm symm)
end Omega.Or
namespace Omega.PEmpty
export _root_.PEmpty (elim)
end Omega.PEmpty
namespace Omega.PNonScalar
export _root_.PNonScalar (casesOn mk rec recOn)
end Omega.PNonScalar
namespace Omega.PSigma
export _root_.PSigma (casesOn fst mk noConfusion noConfusionType rec recOn snd)
end Omega.PSigma
namespace Omega.PSum
export _root_.PSum (casesOn ctorElim ctorElimType ctorIdx inhabitedLeft inhabitedRight inl inr rec recOn)
end Omega.PSum
namespace Omega.PUnit
export _root_.PUnit (eq_punit ext subsingleton)
end Omega.PUnit
namespace Omega.Prod
export _root_.Prod (lexLt lexLtDec map)
end Omega.Prod
namespace Omega.ReflBEq
export _root_.ReflBEq (casesOn mk rec recOn rfl)
end Omega.ReflBEq
namespace Omega.Relation
export _root_.Relation (TransGen)
end Omega.Relation
namespace Omega.Relation.TransGen
export _root_.Relation.TransGen (casesOn rec recOn single tail trans)
end Omega.Relation.TransGen
namespace Omega.Setoid
export _root_.Setoid (casesOn iseqv mk r rec recOn refl symm trans trivial)
end Omega.Setoid
namespace Omega.Sigma
export _root_.Sigma (casesOn fst mk noConfusion noConfusionType rec recOn snd)
end Omega.Sigma
namespace Omega.Std
export _root_.Std (Antisymm Associative Asymm Commutative IdempotentOp Identity Irrefl LawfulCommIdentity LawfulIdentity LawfulLeftIdentity LawfulRightIdentity LeftIdentity Refl RightIdentity Symm Total Trichotomous)
end Omega.Std
namespace Omega.Std.Antisymm
export _root_.Std.Antisymm (antisymm casesOn mk rec recOn)
end Omega.Std.Antisymm
namespace Omega.Std.Associative
export _root_.Std.Associative (assoc casesOn mk rec recOn)
end Omega.Std.Associative
namespace Omega.Std.Asymm
export _root_.Std.Asymm (asymm casesOn mk rec recOn)
end Omega.Std.Asymm
namespace Omega.Std.Commutative
export _root_.Std.Commutative (casesOn comm mk rec recOn)
end Omega.Std.Commutative
namespace Omega.Std.IdempotentOp
export _root_.Std.IdempotentOp (casesOn idempotent mk rec recOn)
end Omega.Std.IdempotentOp
namespace Omega.Std.Identity
export _root_.Std.Identity (casesOn mk rec recOn toLeftIdentity toRightIdentity)
end Omega.Std.Identity
namespace Omega.Std.Irrefl
export _root_.Std.Irrefl (casesOn irrefl mk rec recOn)
end Omega.Std.Irrefl
namespace Omega.Std.LawfulCommIdentity
export _root_.Std.LawfulCommIdentity (casesOn mk rec recOn toLawfulIdentity)
end Omega.Std.LawfulCommIdentity
namespace Omega.Std.LawfulIdentity
export _root_.Std.LawfulIdentity (casesOn mk rec recOn toIdentity toLawfulLeftIdentity toLawfulRightIdentity)
end Omega.Std.LawfulIdentity
namespace Omega.Std.LawfulLeftIdentity
export _root_.Std.LawfulLeftIdentity (casesOn left_id mk rec recOn toLeftIdentity)
end Omega.Std.LawfulLeftIdentity
namespace Omega.Std.LawfulRightIdentity
export _root_.Std.LawfulRightIdentity (casesOn mk rec recOn right_id toRightIdentity)
end Omega.Std.LawfulRightIdentity
namespace Omega.Std.LeftIdentity
export _root_.Std.LeftIdentity (casesOn mk rec recOn)
end Omega.Std.LeftIdentity
namespace Omega.Std.Refl
export _root_.Std.Refl (casesOn mk rec recOn refl)
end Omega.Std.Refl
namespace Omega.Std.RightIdentity
export _root_.Std.RightIdentity (casesOn mk rec recOn)
end Omega.Std.RightIdentity
namespace Omega.Std.Symm
export _root_.Std.Symm (casesOn mk rec recOn symm)
end Omega.Std.Symm
namespace Omega.Std.Total
export _root_.Std.Total (casesOn mk rec recOn total)
end Omega.Std.Total
namespace Omega.Std.Trichotomous
export _root_.Std.Trichotomous (casesOn mk rec recOn trichotomous)
end Omega.Std.Trichotomous
namespace Omega.Subsingleton
export _root_.Subsingleton (allEq casesOn elim intro rec recOn)
end Omega.Subsingleton
namespace Omega.Subtype
export _root_.Subtype (eq ext instBEq instDecidableEq)
end Omega.Subtype
namespace Omega.Sum
export _root_.Sum (casesOn ctorElim ctorElimType ctorIdx inhabitedLeft inhabitedRight inl inr noConfusion noConfusionType nonemptyLeft nonemptyRight rec recOn)
end Omega.Sum
namespace Omega.Task
export _root_.Task (Priority bind casesOn get map pure rec recOn spawn)
end Omega.Task
namespace Omega.Thunk
export _root_.Thunk (bind casesOn fn fnImpl fn_eq_fnImpl get map mk pure rec recOn)
end Omega.Thunk
namespace Omega.imp
export _root_.imp (swap)
end Omega.imp
