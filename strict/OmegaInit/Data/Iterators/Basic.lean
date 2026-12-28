/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Control.Id
public import OmegaInit.Data.Option.Basic
public import OmegaInit.SizeOf
public import OmegaInit.WF

private opaque Omega.Std.Internal.idOpaque {α : Sort u} :
    Omega.Subtype (fun f : α → α => Eq f (@Omega.id α)) :=
  Omega.Subtype.mk Omega.id (Eq.refl _)

public def Omega.Std.Shrink (α : Type u) : Type u :=
  Omega.Subtype.val (@Omega.Std.Internal.idOpaque (Type u)) α

namespace Omega.Std.Shrink
public def deflate {α : Type u} (x : α) : Std.Shrink α :=
  cast (Omega.congrFun (Eq.symm (Omega.Subtype.property (@Omega.Std.Internal.idOpaque (Type u)))) α) x
public def inflate {α : Type u} (x : Std.Shrink α) : α :=
  cast (Omega.congrFun (Omega.Subtype.property (@Omega.Std.Internal.idOpaque (Type u))) α) x

private theorem cancelCast {α β : Type u} (e : Eq α β) (x : α) :
    Eq (cast e.symm (cast e x)) x :=
  Eq.rec (motive := fun _ e => Eq (cast (Eq.symm e) (cast e x)) x) (Eq.refl x) e

public theorem inflate_deflate {α : Type u} {x : α} : Eq (inflate (deflate x)) x :=
  cancelCast (Omega.congrFun (Eq.symm (Omega.Subtype.property (@Omega.Std.Internal.idOpaque (Type u)))) α) x

public theorem deflate_inflate {α : Type u} {x : Std.Shrink α} : Eq (deflate (inflate x)) x :=
  cancelCast (Omega.congrFun (Omega.Subtype.property (@Omega.Std.Internal.idOpaque (Type u))) α) x

public theorem inflate_inj {α : Type u} {x y : Std.Shrink α} :
    Omega.Iff (Eq (inflate x) (inflate y)) (Eq x y) :=
  Omega.Iff.intro (fun h => (deflate_inflate (x := x)).symm.trans
    ((Omega.congrArg deflate h).trans deflate_inflate)) (Omega.congrArg inflate)

public theorem deflate_inj {α : Type u} {x y : α} :
    Omega.Iff (Eq (deflate x) (deflate y)) (Eq x y) :=
  Omega.Iff.intro (fun h => (inflate_deflate (x := x)).symm.trans
    ((Omega.congrArg inflate h).trans inflate_deflate)) (Omega.congrArg deflate)
end Omega.Std.Shrink

attribute [irreducible] Omega.Std.Shrink Omega.Std.Shrink.deflate Omega.Std.Shrink.inflate

port_native_records Std.IterM, Std.Iter
port_inductive Std.IterStep
port_definition Std.Iter.toIterM with_native_code
port_definition Std.IterM.toIter with_native_code
port_proof Std.Iter.toIter_toIterM
port_proof Std.Iter.toIter_comp_toIterM
port_proof Std.Iter.toIterM_toIter
port_proof Std.Iter.toIterM_comp_toIter

port_definition Std.IterStep.successor.match_1 with_native_code
port_definition Std.IterStep.successor with_native_code
port_proof Std.IterStep.successor_yield
port_proof Std.IterStep.successor_skip
port_proof Std.IterStep.successor_done
port_definition Std.IterStep.mapIterator with_native_code
port_proof Std.IterStep.mapIterator_yield
port_proof Std.IterStep.mapIterator_skip
port_proof Std.IterStep.mapIterator_done
port_proof Std.IterStep.mapIterator_mapIterator
port_proof Std.IterStep.mapIterator_id
port_proof Std.IterStep.mapIterator_id'

port_definition Std.PlausibleIterStep
port_definition Std.PlausibleIterStep.yield with_native_code
port_definition Std.PlausibleIterStep.skip with_native_code
port_definition Std.PlausibleIterStep.done with_native_code
port_definition Std.PlausibleIterStep.casesOn.match_1 with_native_code
port_definition Std.PlausibleIterStep.casesOn
port_definition Std.IterM.mk' with_native_code
port_proof Std.IterM.mk_internalState by_reflexivity
port_proof Std.IterM.internalState_mk
port_proof Std.Iter.internalState_toIterM
port_proof Std.Iter.toIterM_mk
port_proof Std.IterM.toIter_mk

port_native_records Std.Iterator
port_definition Std.IterM.IsPlausibleStep
port_definition Std.IterM.Step
port_definition Std.IterM.step with_native_code
port_definition Std.Iter.IsPlausibleStep
port_definition Std.Iter.Step

namespace Omega.Std.Iter.Step
@[expose] public def toMonadic {α β : Type u} [Std.Iterator α Omega.Id β]
    {it : Std.Iter (α := α) β} (step : Std.Iter.Step it) : Std.IterM.Step (Std.Iter.toIterM it) :=
  Omega.Subtype.mk (Std.IterStep.mapIterator Std.Iter.toIterM (Omega.Subtype.val step))
    (Omega.Subtype.property step)
end Omega.Std.Iter.Step

namespace Omega.Std.IterM.Step
@[expose] public def toPure {α β : Type u} [Std.Iterator α Omega.Id β]
    {it : Std.IterM (α := α) Omega.Id β} (step : Std.IterM.Step it) : Std.Iter.Step (Std.IterM.toIter it) :=
  Omega.Subtype.mk (Std.IterStep.mapIterator Std.IterM.toIter (Omega.Subtype.val step))
    (Eq.mpr (Omega.congrArg (Std.IterM.IsPlausibleStep it)
      ((Std.IterStep.mapIterator_mapIterator).trans Std.IterStep.mapIterator_id))
      (Omega.Subtype.property step))
end Omega.Std.IterM.Step

port_proof Std.IterM.Step.val_toPure
port_proof Std.IterM.Step.toPure_yield
port_proof Std.IterM.Step.toPure_skip
port_proof Std.IterM.Step.toPure_done
port_definition Std.Iter.step with_native_code

port_definition Std.Iterators.toIterM with_native_code
port_proof Std.IterM.step_eq
port_proof Std.IterM.step_mk by_reflexivity
port_proof Std.Iter.step_eq
port_definition Std.IterM.IsPlausibleOutput
port_definition Std.IterM.IsPlausibleSuccessorOf
port_definition Std.IterM.IsPlausibleSkipSuccessorOf
port_definition Std.Iter.IsPlausibleOutput
port_definition Std.Iter.IsPlausibleSuccessorOf
port_definition Std.Iter.IsPlausibleSkipSuccessorOf
port_inductive Std.IterM.IsPlausibleIndirectOutput
port_inductive Std.IterM.IsPlausibleIndirectSuccessorOf
port_inductive Std.Iter.IsPlausibleIndirectOutput
port_inductive Std.Iter.IsPlausibleIndirectSuccessorOf
port_proof Std.IterM.IsPlausibleIndirectSuccessorOf.trans
port_proof Std.IterM.IsPlausibleIndirectSuccessorOf.single
port_proof Std.IterM.IsPlausibleIndirectOutput.trans
port_proof Std.Iter.IsPlausibleIndirectSuccessorOf.trans
port_proof Std.Iter.IsPlausibleIndirectOutput.trans
port_prop_record Std.Iterators.Finite
port_prop_record Std.Iterators.Productive
port_native_records Std.IterM.TerminationMeasures.Finite, Std.IterM.TerminationMeasures.Productive
port_definition Std.IterM.TerminationMeasures.Finite.Rel
port_definition Std.IterM.TerminationMeasures.Productive.Rel
port_definition Std.IterM.finitelyManySteps with_native_code
port_definition Std.IterM.finitelyManySteps! with_native_code
port_definition Std.IterM.finitelyManySkips with_native_code
port_definition Std.IterM.finitelyManySkips! with_native_code
port_definition Std.Iter.finitelyManySteps with_native_code
port_definition Std.Iter.finitelyManySteps! with_native_code
port_definition Std.Iter.finitelyManySkips with_native_code
port_definition Std.Iter.finitelyManySkips! with_native_code

port_prop_record Std.LawfulDeterministicIterator
port_native_records Std.Iterators.FinitenessRelation, Std.Iterators.ProductivenessRelation
port_definition Std.Iterators.Finite.mk._flat_ctor
port_definition Std.Iterators.Productive.mk._flat_ctor
port_definition Std.LawfulDeterministicIterator.mk._flat_ctor
port_proof Std.IterM.TerminationMeasures.instWellFoundedRelationFinite._proof_1
port_definition Std.IterM.TerminationMeasures.instWellFoundedRelationFinite with_native_code
port_proof Std.IterM.TerminationMeasures.instWellFoundedRelationProductive._proof_1
port_definition Std.IterM.TerminationMeasures.instWellFoundedRelationProductive with_native_code
port_proof Std.IterM.ext
port_proof Std.IterM.ext_iff
port_proof Std.Iterators.Finite.wf_of_id
port_proof Std.Iterators.Finite.of_finitenessRelation
port_proof Std.Iterators.Productive.of_productivenessRelation
port_proof Std.IterM.TerminationMeasures.Finite.rel_trans
port_proof Std.IterM.TerminationMeasures.Finite.rel_of_skip
port_proof Std.IterM.TerminationMeasures.Finite.rel_of_yield
port_proof Std.IterM.TerminationMeasures.Productive.rel_of_skip
port_proof Std.Iter.TerminationMeasures.Finite.rel_of_skip
port_proof Std.Iter.TerminationMeasures.Finite.rel_of_yield
port_proof Std.Iter.TerminationMeasures.Productive.rel_of_skip
port_proof Std.IterM.isPlausibleSuccessorOf_of_skip
port_proof Std.IterM.isPlausibleSuccessorOf_of_yield
port_proof Std.Iterators.instProductiveOfFinte
attribute [instance] Omega.Std.Iterators.instProductiveOfFinte

port_inductive Std.Iter.IsPlausibleIndirectOutput.below
port_inductive Std.Iter.IsPlausibleIndirectSuccessorOf.below
port_inductive Std.IterM.IsPlausibleIndirectOutput.below
port_inductive Std.IterM.IsPlausibleIndirectSuccessorOf.below
port_proof Std.Iter.IsPlausibleIndirectOutput.brecOn
port_proof Std.Iter.IsPlausibleIndirectSuccessorOf.brecOn
port_proof Std.IterM.IsPlausibleIndirectOutput.brecOn
port_proof Std.IterM.IsPlausibleIndirectSuccessorOf.brecOn
port_definition Std.Iter.ctorIdx with_native_code
port_definition Std.IterM.TerminationMeasures.Finite.ctorIdx with_native_code
port_definition Std.IterM.TerminationMeasures.Productive.ctorIdx with_native_code
port_definition Std.IterM.ctorIdx with_native_code
port_definition Std.Iterator.ctorIdx with_native_code
port_definition Std.Iterators.FinitenessRelation.ctorIdx with_native_code
port_definition Std.Iterators.ProductivenessRelation.ctorIdx with_native_code
port_constructor_eliminators Std.IterStep
port_definition Std.Iter._sizeOf_1
port_structural_code Std.Iter._sizeOf_1 on_arg 5 using
  fun {_ _} [_] [_] x => Omega.Nat.add (Omega.Nat.succ Omega.Nat.zero) (Omega.sizeOf x.internalState)
port_definition Std.Iter._sizeOf_inst with_native_code
port_definition Std.IterM._sizeOf_1
port_structural_code Std.IterM._sizeOf_1 on_arg 7 using
  fun {_ _ _} [_] [_] [_] x => Omega.Nat.add (Omega.Nat.succ Omega.Nat.zero) (Omega.sizeOf x.internalState)
port_definition Std.IterM._sizeOf_inst with_native_code
port_definition Std.IterStep._sizeOf_1
port_structural_code Std.IterStep._sizeOf_1 on_arg 5 using
  fun {_ _} [_] [_] x => Omega.Std.IterStep.casesOn (motive := fun _ => Omega.Nat) x
      (fun it out => Omega.Nat.add (Omega.Nat.add (Omega.Nat.succ Omega.Nat.zero) (Omega.sizeOf it)) (Omega.sizeOf out))
      (fun it => Omega.Nat.add (Omega.Nat.succ Omega.Nat.zero) (Omega.sizeOf it)) (Omega.Nat.succ Omega.Nat.zero)
port_definition Std.IterStep._sizeOf_inst with_native_code
port_definition Std.Iterators.FinitenessRelation._sizeOf_1
port_structural_code Std.Iterators.FinitenessRelation._sizeOf_1 on_arg 8 using
  fun {_ _ _ _} [_] [_] [_] _ => Omega.Nat.succ Omega.Nat.zero
port_definition Std.Iterators.FinitenessRelation._sizeOf_inst with_native_code
port_definition Std.Iterators.ProductivenessRelation._sizeOf_1
port_structural_code Std.Iterators.ProductivenessRelation._sizeOf_1 on_arg 8 using
  fun {_ _ _ _} [_] [_] [_] _ => Omega.Nat.succ Omega.Nat.zero
port_definition Std.Iterators.ProductivenessRelation._sizeOf_inst with_native_code
port_definition Std.IterM.TerminationMeasures.Finite._sizeOf_1
port_structural_code Std.IterM.TerminationMeasures.Finite._sizeOf_1 on_arg 8 using
  fun {_ _ _ _} [_] [_] [_] x => Omega.Nat.add (Omega.Nat.succ Omega.Nat.zero) (Omega.Std.IterM._sizeOf_1 x.it)
port_definition Std.IterM.TerminationMeasures.Finite._sizeOf_inst with_native_code
port_definition Std.IterM.TerminationMeasures.Productive._sizeOf_1
port_structural_code Std.IterM.TerminationMeasures.Productive._sizeOf_1 on_arg 8 using
  fun {_ _ _ _} [_] [_] [_] x => Omega.Nat.add (Omega.Nat.succ Omega.Nat.zero) (Omega.Std.IterM._sizeOf_1 x.it)
port_definition Std.IterM.TerminationMeasures.Productive._sizeOf_inst with_native_code
port_definition Std.Iter.noConfusionType
port_definition Std.IterM.noConfusionType
port_definition Std.IterStep.noConfusionType
port_definition Std.Iterator.noConfusionType
port_definition Std.Iterators.FinitenessRelation.noConfusionType
port_definition Std.Iterators.ProductivenessRelation.noConfusionType
port_definition Std.IterM.TerminationMeasures.Finite.noConfusionType
port_definition Std.IterM.TerminationMeasures.Productive.noConfusionType
port_definition Std.Iter.noConfusion
port_definition Std.IterM.noConfusion
port_definition Std.IterStep.noConfusion
port_definition Std.Iterator.noConfusion
port_definition Std.Iter.mk.noConfusion
port_definition Std.IterM.mk.noConfusion
port_definition Std.IterStep.skip.noConfusion
port_definition Std.IterStep.yield.noConfusion
port_definition Std.Iterator.mk.noConfusion
port_definition Std.Iterators.FinitenessRelation.noConfusion
port_definition Std.Iterators.ProductivenessRelation.noConfusion
port_definition Std.IterM.TerminationMeasures.Finite.noConfusion
port_definition Std.IterM.TerminationMeasures.Productive.noConfusion
port_definition Std.Iterators.FinitenessRelation.mk.noConfusion
port_definition Std.Iterators.ProductivenessRelation.mk.noConfusion
port_definition Std.IterM.TerminationMeasures.Finite.mk.noConfusion
port_definition Std.IterM.TerminationMeasures.Productive.mk.noConfusion
port_proof Std.Iter.mk.inj
port_proof Std.IterM.mk.inj
port_proof Std.IterStep.skip.inj
port_proof Std.IterStep.yield.inj
port_proof Std.Iterators.FinitenessRelation.mk.inj
port_proof Std.Iterators.ProductivenessRelation.mk.inj
port_proof Std.IterM.TerminationMeasures.Finite.mk.inj
port_proof Std.IterM.TerminationMeasures.Productive.mk.inj
port_proof Std.Iter.mk.sizeOf_spec
port_proof Std.IterM.mk.sizeOf_spec
port_proof Std.IterStep.done.sizeOf_spec
port_proof Std.IterStep.skip.sizeOf_spec
port_proof Std.IterStep.yield.sizeOf_spec
port_proof Std.Iterators.FinitenessRelation.mk.sizeOf_spec
port_proof Std.Iterators.ProductivenessRelation.mk.sizeOf_spec
port_proof Std.IterM.TerminationMeasures.Finite.mk.sizeOf_spec
port_proof Std.IterM.TerminationMeasures.Productive.mk.sizeOf_spec
port_proof Std.Iter.IsPlausibleOutput.eq_1 by_reflexivity
port_proof Std.Iter.IsPlausibleSuccessorOf.eq_1 by_reflexivity
port_proof Std.IterM.IsPlausibleOutput.eq_1 by_reflexivity
port_proof Std.IterM.IsPlausibleSuccessorOf.eq_1 by_reflexivity
port_proof Std.IterM.TerminationMeasures.Finite.Rel.eq_1 by_reflexivity
port_proof Std.IterM.TerminationMeasures.Productive.Rel.eq_1 by_reflexivity
port_proof Std.IterStep.successor.eq_1 by_reflexivity
port_proof Std.IterStep.successor.eq_2 by_reflexivity
port_proof Std.IterStep.successor.eq_3 by_reflexivity
port_proof Std.PlausibleIterStep.done.eq_1 by_reflexivity
port_proof Std.PlausibleIterStep.skip.eq_1 by_reflexivity
port_proof Std.PlausibleIterStep.yield.eq_1 by_reflexivity
port_proof Std.PlausibleIterStep.yield.eq_def by_reflexivity

port_alternative_proof Std.Iter.IsPlausibleStep.isPlausibleSuccessor_of_skip from OmegaChecks.InitPort.Alternatives.Collect.Steps
port_alternative_proof Std.Iter.IsPlausibleStep.isPlausibleSuccessor_of_yield from OmegaChecks.InitPort.Alternatives.Collect.Steps
port_proof Std.Iter.isPlausibleIndirectOutput_iff_isPlausibleIndirectOutput_toIterM
port_proof Std.Iter.isPlausibleIndirectSuccessor_iff_isPlausibleIndirectSuccessor_toIterM
port_proof Std.Iter.isPlausibleOutput_iff_exists
port_proof Std.Iter.isPlausibleSuccessorOf_eq_invImage
port_alternative_proof Std.Iter.isPlausibleSuccessorOf_iff_exists from OmegaChecks.InitPort.Alternatives.Collect.Steps
port_alternative_proof Std.IterM.TerminationMeasures.Finite.Rel.of_productive from OmegaChecks.InitPort.Alternatives.Collect.Steps
port_proof Std.PlausibleIterStep.done.congr_simp
port_proof Std.PlausibleIterStep.skip.congr_simp
port_private_declaration Std.IterStep.successor.match_1.eq_1
port_private_declaration Std.IterStep.successor.match_1.eq_2
port_private_declaration Std.IterStep.successor.match_1.eq_3
port_private_declaration Std.IterStep.successor.match_1.splitter
port_private_declaration Std.Shrink.eq_1 by_reflexivity
port_private_declaration Std.Shrink.deflate.eq_1 by_reflexivity
port_private_declaration Std.Shrink.inflate.eq_1 by_reflexivity
port_proof cast.congr_simp

namespace Omega.cast
export _root_.cast (congr_simp)
end Omega.cast

/- The composition theorem below equates functions on iterator steps. Its pinned
proof applies function extensionality. The pointwise composition theorem above
is available for every step.

Std.IterStep.mapIterator_comp

The eight constructor injection equations equate propositions. Their pinned
proofs use propositional extensionality. Their original types remain open.

Std.Iter.mk.injEq
Std.IterM.mk.injEq
Std.IterStep.skip.injEq
Std.IterStep.yield.injEq
Std.Iterators.FinitenessRelation.mk.injEq
Std.Iterators.ProductivenessRelation.mk.injEq
Std.IterM.TerminationMeasures.Finite.mk.injEq
Std.IterM.TerminationMeasures.Productive.mk.injEq

Two private simp helpers equate the monadic and pure existential formulations
of plausible succession. The pinned proofs use propositional extensionality.
Their public callers above have direct constructive proofs.

_private.Init.Data.Iterators.Basic.0.Std.Iter.IsPlausibleStep.isPlausibleSuccessor_of_yield._simp_1_1
_private.Init.Data.Iterators.Basic.0.Std.Iter.IsPlausibleStep.isPlausibleSuccessor_of_skip._simp_1_1
-/

/- The generated iterator module installs these four handlers together with
their Lean.Macro dependencies. OmegaChecks.InitPort.IteratorMacroCheck
checks their official types and bodies under ordinary import and empty-kernel replay.
Std._aux_Init_Data_Iterators_Basic___macroRules_tacticDecreasing_trivial_1
Std._aux_Init_Data_Iterators_Basic___macroRules_tacticDecreasing_trivial_2
Std._aux_Init_Data_Iterators_Basic___macroRules_tacticDecreasing_trivial_3
Std._aux_Init_Data_Iterators_Basic___macroRules_tacticDecreasing_trivial_4
-/
