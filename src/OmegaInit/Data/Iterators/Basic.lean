module
public import Init.Data.Iterators.Basic
public import OmegaInit.Control.Id
public import OmegaInit.Data.Option.Basic
public import OmegaInit.WF

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Std.Iter.Step.toMonadic Std.IterM.Step.toPure Std.IterM.Step.toPure_done Std.IterM.Step.toPure_skip Std.IterM.Step.toPure_yield Std.IterM.Step.val_toPure Std.IterStep.successor.match_1 Std.PlausibleIterStep.casesOn Std.PlausibleIterStep.casesOn.match_1 Std.PlausibleIterStep.done Std.PlausibleIterStep.skip Std.PlausibleIterStep.yield Std.Shrink.deflate Std.Shrink.deflate_inflate Std.Shrink.deflate_inj Std.Shrink.inflate Std.Shrink.inflate_deflate Std.Shrink.inflate_inj)
end Omega
namespace Omega.Std
export _root_.Std (Iter IterM IterStep Iterator LawfulDeterministicIterator PlausibleIterStep Shrink)
end Omega.Std
namespace Omega.Std.Iter
export _root_.Std.Iter (IsPlausibleIndirectOutput IsPlausibleIndirectSuccessorOf IsPlausibleOutput IsPlausibleSkipSuccessorOf IsPlausibleStep IsPlausibleSuccessorOf Step casesOn finitelyManySkips finitelyManySkips! finitelyManySteps finitelyManySteps! internalState internalState_toIterM mk rec recOn step step_eq toIterM toIterM_comp_toIter toIterM_mk toIterM_toIter toIter_comp_toIterM toIter_toIterM)
end Omega.Std.Iter
namespace Omega.Std.Iter.IsPlausibleIndirectOutput
export _root_.Std.Iter.IsPlausibleIndirectOutput (casesOn direct indirect rec recOn trans)
end Omega.Std.Iter.IsPlausibleIndirectOutput
namespace Omega.Std.Iter.IsPlausibleIndirectSuccessorOf
export _root_.Std.Iter.IsPlausibleIndirectSuccessorOf (casesOn cons_right rec recOn refl trans)
end Omega.Std.Iter.IsPlausibleIndirectSuccessorOf
namespace Omega.Std.Iter.TerminationMeasures.Finite
export _root_.Std.Iter.TerminationMeasures.Finite (rel_of_skip rel_of_yield)
end Omega.Std.Iter.TerminationMeasures.Finite
namespace Omega.Std.Iter.TerminationMeasures.Productive
export _root_.Std.Iter.TerminationMeasures.Productive (rel_of_skip)
end Omega.Std.Iter.TerminationMeasures.Productive
namespace Omega.Std.IterM
export _root_.Std.IterM (IsPlausibleIndirectOutput IsPlausibleIndirectSuccessorOf IsPlausibleOutput IsPlausibleSkipSuccessorOf IsPlausibleStep IsPlausibleSuccessorOf Step casesOn ext ext_iff finitelyManySkips finitelyManySkips! finitelyManySteps finitelyManySteps! internalState internalState_mk isPlausibleSuccessorOf_of_skip isPlausibleSuccessorOf_of_yield mk mk' mk_internalState rec recOn step step_eq step_mk toIter toIter_mk)
end Omega.Std.IterM
namespace Omega.Std.IterM.IsPlausibleIndirectOutput
export _root_.Std.IterM.IsPlausibleIndirectOutput (casesOn direct indirect rec recOn trans)
end Omega.Std.IterM.IsPlausibleIndirectOutput
namespace Omega.Std.IterM.IsPlausibleIndirectSuccessorOf
export _root_.Std.IterM.IsPlausibleIndirectSuccessorOf (casesOn cons_right rec recOn refl single trans)
end Omega.Std.IterM.IsPlausibleIndirectSuccessorOf
namespace Omega.Std.IterM.TerminationMeasures
export _root_.Std.IterM.TerminationMeasures (Finite Productive instWellFoundedRelationFinite instWellFoundedRelationProductive)
end Omega.Std.IterM.TerminationMeasures
namespace Omega.Std.IterM.TerminationMeasures.Finite
export _root_.Std.IterM.TerminationMeasures.Finite (Rel casesOn it mk rec recOn rel_of_skip rel_of_yield rel_trans)
end Omega.Std.IterM.TerminationMeasures.Finite
namespace Omega.Std.IterM.TerminationMeasures.Productive
export _root_.Std.IterM.TerminationMeasures.Productive (Rel casesOn it mk rec recOn rel_of_skip)
end Omega.Std.IterM.TerminationMeasures.Productive
namespace Omega.Std.IterStep
export _root_.Std.IterStep (casesOn done mapIterator mapIterator_done mapIterator_id mapIterator_id' mapIterator_mapIterator mapIterator_skip mapIterator_yield rec recOn skip successor successor_done successor_skip successor_yield yield)
end Omega.Std.IterStep
namespace Omega.Std.Iterator
export _root_.Std.Iterator (IsPlausibleStep casesOn mk rec recOn step)
end Omega.Std.Iterator
namespace Omega.Std.Iterators
export _root_.Std.Iterators (Finite FinitenessRelation Productive ProductivenessRelation instProductiveOfFinte toIterM)
end Omega.Std.Iterators
namespace Omega.Std.Iterators.Finite
export _root_.Std.Iterators.Finite (casesOn mk of_finitenessRelation rec recOn wf wf_of_id)
end Omega.Std.Iterators.Finite
namespace Omega.Std.Iterators.FinitenessRelation
export _root_.Std.Iterators.FinitenessRelation (Rel casesOn mk rec recOn subrelation wf)
end Omega.Std.Iterators.FinitenessRelation
namespace Omega.Std.Iterators.Productive
export _root_.Std.Iterators.Productive (casesOn mk of_productivenessRelation rec recOn wf)
end Omega.Std.Iterators.Productive
namespace Omega.Std.Iterators.ProductivenessRelation
export _root_.Std.Iterators.ProductivenessRelation (Rel casesOn mk rec recOn subrelation wf)
end Omega.Std.Iterators.ProductivenessRelation
namespace Omega.Std.LawfulDeterministicIterator
export _root_.Std.LawfulDeterministicIterator (casesOn isPlausibleStep_eq_eq mk rec recOn)
end Omega.Std.LawfulDeterministicIterator
