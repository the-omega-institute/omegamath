module
public import Init.Data.Iterators.Basic
public import OmegaInit.Control.Id
public import OmegaInit.Data.Option.Basic
public import OmegaInit.SizeOf
public import OmegaInit.WF

public section
namespace Omega.Std
export _root_.Std (Iter IterM IterStep Iterator LawfulDeterministicIterator PlausibleIterStep
  Shrink)
end Omega.Std
namespace Omega.Std.Iter
export _root_.Std.Iter (IsPlausibleIndirectOutput IsPlausibleIndirectSuccessorOf IsPlausibleOutput
  IsPlausibleSkipSuccessorOf IsPlausibleStep IsPlausibleSuccessorOf Step _sizeOf_1 _sizeOf_inst
  casesOn ctorIdx finitelyManySkips finitelyManySkips! finitelyManySteps finitelyManySteps!
  internalState internalState_toIterM mk noConfusion noConfusionType rec recOn step step_eq
  toIterM toIterM_comp_toIter toIterM_mk toIterM_toIter toIter_comp_toIterM toIter_toIterM)
end Omega.Std.Iter
namespace Omega.Std.Iter.IsPlausibleIndirectOutput
export _root_.Std.Iter.IsPlausibleIndirectOutput (below brecOn casesOn direct indirect rec recOn
  trans)
end Omega.Std.Iter.IsPlausibleIndirectOutput
namespace Omega.Std.Iter.IsPlausibleIndirectOutput.below
export _root_.Std.Iter.IsPlausibleIndirectOutput.below (casesOn direct indirect rec)
end Omega.Std.Iter.IsPlausibleIndirectOutput.below
namespace Omega.Std.Iter.IsPlausibleIndirectSuccessorOf
export _root_.Std.Iter.IsPlausibleIndirectSuccessorOf (below brecOn casesOn cons_right rec recOn
  refl trans)
end Omega.Std.Iter.IsPlausibleIndirectSuccessorOf
namespace Omega.Std.Iter.IsPlausibleIndirectSuccessorOf.below
export _root_.Std.Iter.IsPlausibleIndirectSuccessorOf.below (casesOn cons_right rec refl)
end Omega.Std.Iter.IsPlausibleIndirectSuccessorOf.below
namespace Omega
export _root_ (Std.Iter.IsPlausibleOutput.eq_1)
end Omega
namespace Omega
export _root_ (Std.Iter.IsPlausibleSuccessorOf.eq_1)
end Omega
namespace Omega.Std.Iter.Step
export _root_.Std.Iter.Step (toMonadic)
end Omega.Std.Iter.Step
namespace Omega.Std.Iter.TerminationMeasures.Finite
export _root_.Std.Iter.TerminationMeasures.Finite (rel_of_skip rel_of_yield)
end Omega.Std.Iter.TerminationMeasures.Finite
namespace Omega.Std.Iter.TerminationMeasures.Productive
export _root_.Std.Iter.TerminationMeasures.Productive (rel_of_skip)
end Omega.Std.Iter.TerminationMeasures.Productive
namespace Omega.Std.Iter.mk
export _root_.Std.Iter.mk (_flat_ctor inj noConfusion sizeOf_spec)
end Omega.Std.Iter.mk
namespace Omega.Std.IterM
export _root_.Std.IterM (IsPlausibleIndirectOutput IsPlausibleIndirectSuccessorOf
  IsPlausibleOutput IsPlausibleSkipSuccessorOf IsPlausibleStep IsPlausibleSuccessorOf Step
  _sizeOf_1 _sizeOf_inst casesOn ctorIdx ext ext_iff finitelyManySkips finitelyManySkips!
  finitelyManySteps finitelyManySteps! internalState internalState_mk
  isPlausibleSuccessorOf_of_skip isPlausibleSuccessorOf_of_yield mk mk' mk_internalState
  noConfusion noConfusionType rec recOn step step_eq step_mk toIter toIter_mk)
end Omega.Std.IterM
namespace Omega.Std.IterM.IsPlausibleIndirectOutput
export _root_.Std.IterM.IsPlausibleIndirectOutput (below brecOn casesOn direct indirect rec recOn
  trans)
end Omega.Std.IterM.IsPlausibleIndirectOutput
namespace Omega.Std.IterM.IsPlausibleIndirectOutput.below
export _root_.Std.IterM.IsPlausibleIndirectOutput.below (casesOn direct indirect rec)
end Omega.Std.IterM.IsPlausibleIndirectOutput.below
namespace Omega.Std.IterM.IsPlausibleIndirectSuccessorOf
export _root_.Std.IterM.IsPlausibleIndirectSuccessorOf (below brecOn casesOn cons_right rec recOn
  refl single trans)
end Omega.Std.IterM.IsPlausibleIndirectSuccessorOf
namespace Omega.Std.IterM.IsPlausibleIndirectSuccessorOf.below
export _root_.Std.IterM.IsPlausibleIndirectSuccessorOf.below (casesOn cons_right rec refl)
end Omega.Std.IterM.IsPlausibleIndirectSuccessorOf.below
namespace Omega
export _root_ (Std.IterM.IsPlausibleOutput.eq_1)
end Omega
namespace Omega
export _root_ (Std.IterM.IsPlausibleSuccessorOf.eq_1)
end Omega
namespace Omega.Std.IterM.Step
export _root_.Std.IterM.Step (toPure toPure_done toPure_skip toPure_yield val_toPure)
end Omega.Std.IterM.Step
namespace Omega.Std.IterM.TerminationMeasures
export _root_.Std.IterM.TerminationMeasures (Finite Productive instWellFoundedRelationFinite
  instWellFoundedRelationProductive)
end Omega.Std.IterM.TerminationMeasures
namespace Omega.Std.IterM.TerminationMeasures.Finite
export _root_.Std.IterM.TerminationMeasures.Finite (Rel _sizeOf_1 _sizeOf_inst casesOn ctorIdx it
  mk noConfusion noConfusionType rec recOn rel_of_skip rel_of_yield rel_trans)
end Omega.Std.IterM.TerminationMeasures.Finite
namespace Omega.Std.IterM.TerminationMeasures.Finite.Rel
export _root_.Std.IterM.TerminationMeasures.Finite.Rel (eq_1)
end Omega.Std.IterM.TerminationMeasures.Finite.Rel
namespace Omega.Std.IterM.TerminationMeasures.Finite.mk
export _root_.Std.IterM.TerminationMeasures.Finite.mk (_flat_ctor inj noConfusion sizeOf_spec)
end Omega.Std.IterM.TerminationMeasures.Finite.mk
namespace Omega.Std.IterM.TerminationMeasures.Productive
export _root_.Std.IterM.TerminationMeasures.Productive (Rel _sizeOf_1 _sizeOf_inst casesOn ctorIdx
  it mk noConfusion noConfusionType rec recOn rel_of_skip)
end Omega.Std.IterM.TerminationMeasures.Productive
namespace Omega
export _root_ (Std.IterM.TerminationMeasures.Productive.Rel.eq_1)
end Omega
namespace Omega.Std.IterM.TerminationMeasures.Productive.mk
export _root_.Std.IterM.TerminationMeasures.Productive.mk (_flat_ctor inj noConfusion sizeOf_spec)
end Omega.Std.IterM.TerminationMeasures.Productive.mk
namespace Omega.Std.IterM.mk
export _root_.Std.IterM.mk (_flat_ctor inj noConfusion sizeOf_spec)
end Omega.Std.IterM.mk
namespace Omega.Std.IterStep
export _root_.Std.IterStep (_sizeOf_1 _sizeOf_inst casesOn ctorElim ctorElimType ctorIdx done
  mapIterator mapIterator_done mapIterator_id mapIterator_id' mapIterator_mapIterator
  mapIterator_skip mapIterator_yield noConfusion noConfusionType rec recOn skip successor
  successor_done successor_skip successor_yield yield)
end Omega.Std.IterStep
namespace Omega.Std.IterStep.done
export _root_.Std.IterStep.done (elim sizeOf_spec)
end Omega.Std.IterStep.done
namespace Omega.Std.IterStep.skip
export _root_.Std.IterStep.skip (elim inj noConfusion sizeOf_spec)
end Omega.Std.IterStep.skip
namespace Omega.Std.IterStep.successor
export _root_.Std.IterStep.successor (eq_1 eq_2 eq_3 match_1)
end Omega.Std.IterStep.successor
namespace Omega.Std.IterStep.yield
export _root_.Std.IterStep.yield (elim inj noConfusion sizeOf_spec)
end Omega.Std.IterStep.yield
namespace Omega.Std.Iterator
export _root_.Std.Iterator (IsPlausibleStep casesOn ctorIdx mk noConfusion noConfusionType rec
  recOn step)
end Omega.Std.Iterator
namespace Omega.Std.Iterator.mk
export _root_.Std.Iterator.mk (_flat_ctor noConfusion)
end Omega.Std.Iterator.mk
namespace Omega.Std.Iterators
export _root_.Std.Iterators (Finite FinitenessRelation Productive ProductivenessRelation
  instProductiveOfFinte toIterM)
end Omega.Std.Iterators
namespace Omega.Std.Iterators.Finite
export _root_.Std.Iterators.Finite (casesOn mk of_finitenessRelation rec recOn wf wf_of_id)
end Omega.Std.Iterators.Finite
namespace Omega.Std.Iterators.FinitenessRelation
export _root_.Std.Iterators.FinitenessRelation (Rel _sizeOf_1 _sizeOf_inst casesOn ctorIdx mk
  noConfusion noConfusionType rec recOn subrelation wf)
end Omega.Std.Iterators.FinitenessRelation
namespace Omega.Std.Iterators.FinitenessRelation.mk
export _root_.Std.Iterators.FinitenessRelation.mk (_flat_ctor inj noConfusion sizeOf_spec)
end Omega.Std.Iterators.FinitenessRelation.mk
namespace Omega.Std.Iterators.Productive
export _root_.Std.Iterators.Productive (casesOn mk of_productivenessRelation rec recOn wf)
end Omega.Std.Iterators.Productive
namespace Omega.Std.Iterators.ProductivenessRelation
export _root_.Std.Iterators.ProductivenessRelation (Rel _sizeOf_1 _sizeOf_inst casesOn ctorIdx mk
  noConfusion noConfusionType rec recOn subrelation wf)
end Omega.Std.Iterators.ProductivenessRelation
namespace Omega.Std.Iterators.ProductivenessRelation.mk
export _root_.Std.Iterators.ProductivenessRelation.mk (_flat_ctor inj noConfusion sizeOf_spec)
end Omega.Std.Iterators.ProductivenessRelation.mk
namespace Omega.Std.LawfulDeterministicIterator
export _root_.Std.LawfulDeterministicIterator (casesOn isPlausibleStep_eq_eq mk rec recOn)
end Omega.Std.LawfulDeterministicIterator
namespace Omega.Std.PlausibleIterStep
export _root_.Std.PlausibleIterStep (casesOn done skip yield)
end Omega.Std.PlausibleIterStep
namespace Omega.Std.PlausibleIterStep.casesOn
export _root_.Std.PlausibleIterStep.casesOn (match_1)
end Omega.Std.PlausibleIterStep.casesOn
namespace Omega
export _root_ (Std.PlausibleIterStep.done.eq_1)
end Omega
namespace Omega
export _root_ (Std.PlausibleIterStep.skip.eq_1)
end Omega
namespace Omega
export _root_ (Std.PlausibleIterStep.yield.eq_1)
export _root_ (Std.PlausibleIterStep.yield.eq_def)
end Omega
namespace Omega.Std.Shrink
export _root_.Std.Shrink (deflate deflate_inflate deflate_inj inflate inflate_deflate inflate_inj)
end Omega.Std.Shrink

namespace Omega
export _root_ (Std.Iterators.Finite.mk._flat_ctor)
export _root_ (Std.LawfulDeterministicIterator.mk._flat_ctor)
export _root_ (Std.IterM.TerminationMeasures.instWellFoundedRelationFinite._proof_1)
export _root_ (Std.Iterators.Productive.mk._flat_ctor)
export _root_ (Std.Iter.Step.toMonadic._proof_1)
export _root_ (Std.IterM.TerminationMeasures.instWellFoundedRelationProductive._proof_1)
export _root_ (Std.IterM.Step.toPure._proof_1)
end Omega

namespace Omega
export _root_ (Std.Iter.IsPlausibleStep.isPlausibleSuccessor_of_skip)
export _root_ (Std.Iter.IsPlausibleStep.isPlausibleSuccessor_of_yield)
export _root_ (Std.Iter.isPlausibleIndirectOutput_iff_isPlausibleIndirectOutput_toIterM)
export _root_ (Std.Iter.isPlausibleIndirectSuccessor_iff_isPlausibleIndirectSuccessor_toIterM)
export _root_ (Std.Iter.isPlausibleOutput_iff_exists)
export _root_ (Std.Iter.isPlausibleSuccessorOf_eq_invImage)
export _root_ (Std.Iter.isPlausibleSuccessorOf_iff_exists)
export _root_ (Std.IterM.TerminationMeasures.Finite.Rel.of_productive)
export _root_ (Std.PlausibleIterStep.done.congr_simp)
export _root_ (Std.PlausibleIterStep.skip.congr_simp)
end Omega
