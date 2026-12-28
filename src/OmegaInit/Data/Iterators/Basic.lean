module
public import Init.Data.Iterators.Basic
public import OmegaInit.Control.Id
public import OmegaInit.Data.Option.Basic
public import OmegaInit.SizeOf
public import OmegaInit.WF

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Std.Iter.IsPlausibleOutput.eq_1 Std.Iter.IsPlausibleStep.isPlausibleSuccessor_of_skip Std.Iter.IsPlausibleStep.isPlausibleSuccessor_of_yield Std.Iter.IsPlausibleSuccessorOf.eq_1 Std.Iter.Step.toMonadic Std.Iter.mk.inj Std.Iter.mk.noConfusion Std.Iter.mk.sizeOf_spec Std.IterM.IsPlausibleOutput.eq_1 Std.IterM.IsPlausibleSuccessorOf.eq_1 Std.IterM.Step.toPure Std.IterM.Step.toPure_done Std.IterM.Step.toPure_skip Std.IterM.Step.toPure_yield Std.IterM.Step.val_toPure Std.IterM.TerminationMeasures.Finite.Rel.eq_1 Std.IterM.TerminationMeasures.Finite.Rel.of_productive Std.IterM.TerminationMeasures.Finite.mk.inj Std.IterM.TerminationMeasures.Finite.mk.noConfusion Std.IterM.TerminationMeasures.Finite.mk.sizeOf_spec Std.IterM.TerminationMeasures.Productive.Rel.eq_1 Std.IterM.TerminationMeasures.Productive.mk.inj Std.IterM.TerminationMeasures.Productive.mk.noConfusion Std.IterM.TerminationMeasures.Productive.mk.sizeOf_spec Std.IterM.mk.inj Std.IterM.mk.noConfusion Std.IterM.mk.sizeOf_spec Std.IterStep.done.elim Std.IterStep.done.sizeOf_spec Std.IterStep.skip.elim Std.IterStep.skip.inj Std.IterStep.skip.noConfusion Std.IterStep.skip.sizeOf_spec Std.IterStep.successor.eq_1 Std.IterStep.successor.eq_2 Std.IterStep.successor.eq_3 Std.IterStep.successor.match_1 Std.IterStep.yield.elim Std.IterStep.yield.inj Std.IterStep.yield.noConfusion Std.IterStep.yield.sizeOf_spec Std.Iterator.mk.noConfusion Std.Iterators.FinitenessRelation.mk.inj Std.Iterators.FinitenessRelation.mk.noConfusion Std.Iterators.FinitenessRelation.mk.sizeOf_spec Std.Iterators.ProductivenessRelation.mk.inj Std.Iterators.ProductivenessRelation.mk.noConfusion Std.Iterators.ProductivenessRelation.mk.sizeOf_spec Std.PlausibleIterStep.casesOn Std.PlausibleIterStep.casesOn.match_1 Std.PlausibleIterStep.done Std.PlausibleIterStep.done.congr_simp Std.PlausibleIterStep.done.eq_1 Std.PlausibleIterStep.skip Std.PlausibleIterStep.skip.congr_simp Std.PlausibleIterStep.skip.eq_1 Std.PlausibleIterStep.yield Std.PlausibleIterStep.yield.eq_1 Std.PlausibleIterStep.yield.eq_def Std.Shrink.deflate Std.Shrink.deflate_inflate Std.Shrink.deflate_inj Std.Shrink.inflate Std.Shrink.inflate_deflate Std.Shrink.inflate_inj cast.congr_simp)
end Omega
namespace Omega.Std
export _root_.Std (Iter IterM IterStep Iterator LawfulDeterministicIterator PlausibleIterStep Shrink)
end Omega.Std
namespace Omega.Std.Iter
export _root_.Std.Iter (IsPlausibleIndirectOutput IsPlausibleIndirectSuccessorOf IsPlausibleOutput IsPlausibleSkipSuccessorOf IsPlausibleStep IsPlausibleSuccessorOf Step casesOn ctorIdx finitelyManySkips finitelyManySkips! finitelyManySteps finitelyManySteps! internalState internalState_toIterM isPlausibleIndirectOutput_iff_isPlausibleIndirectOutput_toIterM isPlausibleIndirectSuccessor_iff_isPlausibleIndirectSuccessor_toIterM isPlausibleOutput_iff_exists isPlausibleSuccessorOf_eq_invImage isPlausibleSuccessorOf_iff_exists mk noConfusion noConfusionType rec recOn step step_eq toIterM toIterM_comp_toIter toIterM_mk toIterM_toIter toIter_comp_toIterM toIter_toIterM)
end Omega.Std.Iter
namespace Omega.Std.Iter.IsPlausibleIndirectOutput
export _root_.Std.Iter.IsPlausibleIndirectOutput (below brecOn casesOn direct indirect rec recOn trans)
end Omega.Std.Iter.IsPlausibleIndirectOutput
namespace Omega.Std.Iter.IsPlausibleIndirectOutput.below
export _root_.Std.Iter.IsPlausibleIndirectOutput.below (casesOn direct indirect rec)
end Omega.Std.Iter.IsPlausibleIndirectOutput.below
namespace Omega.Std.Iter.IsPlausibleIndirectSuccessorOf
export _root_.Std.Iter.IsPlausibleIndirectSuccessorOf (below brecOn casesOn cons_right rec recOn refl trans)
end Omega.Std.Iter.IsPlausibleIndirectSuccessorOf
namespace Omega.Std.Iter.IsPlausibleIndirectSuccessorOf.below
export _root_.Std.Iter.IsPlausibleIndirectSuccessorOf.below (casesOn cons_right rec refl)
end Omega.Std.Iter.IsPlausibleIndirectSuccessorOf.below
namespace Omega.Std.Iter.TerminationMeasures.Finite
export _root_.Std.Iter.TerminationMeasures.Finite (rel_of_skip rel_of_yield)
end Omega.Std.Iter.TerminationMeasures.Finite
namespace Omega.Std.Iter.TerminationMeasures.Productive
export _root_.Std.Iter.TerminationMeasures.Productive (rel_of_skip)
end Omega.Std.Iter.TerminationMeasures.Productive
namespace Omega.Std.IterM
export _root_.Std.IterM (IsPlausibleIndirectOutput IsPlausibleIndirectSuccessorOf IsPlausibleOutput IsPlausibleSkipSuccessorOf IsPlausibleStep IsPlausibleSuccessorOf Step casesOn ctorIdx ext ext_iff finitelyManySkips finitelyManySkips! finitelyManySteps finitelyManySteps! internalState internalState_mk isPlausibleSuccessorOf_of_skip isPlausibleSuccessorOf_of_yield mk mk' mk_internalState noConfusion noConfusionType rec recOn step step_eq step_mk toIter toIter_mk)
end Omega.Std.IterM
namespace Omega.Std.IterM.IsPlausibleIndirectOutput
export _root_.Std.IterM.IsPlausibleIndirectOutput (below brecOn casesOn direct indirect rec recOn trans)
end Omega.Std.IterM.IsPlausibleIndirectOutput
namespace Omega.Std.IterM.IsPlausibleIndirectOutput.below
export _root_.Std.IterM.IsPlausibleIndirectOutput.below (casesOn direct indirect rec)
end Omega.Std.IterM.IsPlausibleIndirectOutput.below
namespace Omega.Std.IterM.IsPlausibleIndirectSuccessorOf
export _root_.Std.IterM.IsPlausibleIndirectSuccessorOf (below brecOn casesOn cons_right rec recOn refl single trans)
end Omega.Std.IterM.IsPlausibleIndirectSuccessorOf
namespace Omega.Std.IterM.IsPlausibleIndirectSuccessorOf.below
export _root_.Std.IterM.IsPlausibleIndirectSuccessorOf.below (casesOn cons_right rec refl)
end Omega.Std.IterM.IsPlausibleIndirectSuccessorOf.below
namespace Omega.Std.IterM.TerminationMeasures
export _root_.Std.IterM.TerminationMeasures (Finite Productive instWellFoundedRelationFinite instWellFoundedRelationProductive)
end Omega.Std.IterM.TerminationMeasures
namespace Omega.Std.IterM.TerminationMeasures.Finite
export _root_.Std.IterM.TerminationMeasures.Finite (Rel casesOn ctorIdx it mk noConfusion noConfusionType rec recOn rel_of_skip rel_of_yield rel_trans)
end Omega.Std.IterM.TerminationMeasures.Finite
namespace Omega.Std.IterM.TerminationMeasures.Productive
export _root_.Std.IterM.TerminationMeasures.Productive (Rel casesOn ctorIdx it mk noConfusion noConfusionType rec recOn rel_of_skip)
end Omega.Std.IterM.TerminationMeasures.Productive
namespace Omega.Std.IterStep
export _root_.Std.IterStep (casesOn ctorElim ctorElimType ctorIdx done mapIterator mapIterator_done mapIterator_id mapIterator_id' mapIterator_mapIterator mapIterator_skip mapIterator_yield noConfusion noConfusionType rec recOn skip successor successor_done successor_skip successor_yield yield)
end Omega.Std.IterStep
namespace Omega.Std.Iterator
export _root_.Std.Iterator (IsPlausibleStep casesOn ctorIdx mk noConfusion noConfusionType rec recOn step)
end Omega.Std.Iterator
namespace Omega.Std.Iterators
export _root_.Std.Iterators (Finite FinitenessRelation Productive ProductivenessRelation instProductiveOfFinte toIterM)
end Omega.Std.Iterators
namespace Omega.Std.Iterators.Finite
export _root_.Std.Iterators.Finite (casesOn mk of_finitenessRelation rec recOn wf wf_of_id)
end Omega.Std.Iterators.Finite
namespace Omega.Std.Iterators.FinitenessRelation
export _root_.Std.Iterators.FinitenessRelation (Rel casesOn ctorIdx mk noConfusion noConfusionType rec recOn subrelation wf)
end Omega.Std.Iterators.FinitenessRelation
namespace Omega.Std.Iterators.Productive
export _root_.Std.Iterators.Productive (casesOn mk of_productivenessRelation rec recOn wf)
end Omega.Std.Iterators.Productive
namespace Omega.Std.Iterators.ProductivenessRelation
export _root_.Std.Iterators.ProductivenessRelation (Rel casesOn ctorIdx mk noConfusion noConfusionType rec recOn subrelation wf)
end Omega.Std.Iterators.ProductivenessRelation
namespace Omega.Std.LawfulDeterministicIterator
export _root_.Std.LawfulDeterministicIterator (casesOn isPlausibleStep_eq_eq mk rec recOn)
end Omega.Std.LawfulDeterministicIterator
