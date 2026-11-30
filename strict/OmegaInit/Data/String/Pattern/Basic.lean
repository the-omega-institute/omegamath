/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henrik Böving, Markus Himmel
-/
module

prelude
public import OmegaInit.Data.Iterators.Consumers.Monadic.Loop
public import OmegaInit.Data.String.Defs
public import OmegaInit.Data.String.Basic
public import OmegaInit.Data.String.FindPos
import all OmegaInit.Data.String.Basic
import OmegaInit.Data.Order.Lemmas
import OmegaInit.Data.String.Lemmas.Order
import OmegaInit.Data.String.OrderInstances
import OmegaInit.Data.String.Termination
import OmegaInit.Data.String.Lemmas.FindPos
import OmegaInit.Data.String.Lemmas.IsEmpty

port_inductive String.Slice.Pattern.SearchStep
port_private_declaration String.Slice.Pattern.SearchStep.startPos.match_1 by_constructive_rules keeping_private_names
port_definition String.Slice.Pattern.SearchStep.startPos with_native_code keeping_private_names with_pinned_visibility
port_proof String.Slice.Pattern.SearchStep.startPos_rejected by_reflexivity with_pinned_visibility
port_proof String.Slice.Pattern.SearchStep.startPos_matched by_reflexivity with_pinned_visibility
port_definition String.Slice.Pattern.SearchStep.endPos with_native_code keeping_private_names with_pinned_visibility
port_proof String.Slice.Pattern.SearchStep.endPos_rejected by_reflexivity with_pinned_visibility
port_proof String.Slice.Pattern.SearchStep.endPos_matched by_reflexivity with_pinned_visibility

port_private_declaration String.Slice.Pattern.SearchStep.ofSliceFrom.match_1 by_constructive_rules keeping_private_names
port_definition String.Slice.Pattern.SearchStep.ofSliceFrom with_native_code keeping_private_names with_pinned_visibility
port_proof String.Slice.Pattern.SearchStep.startPos_ofSliceFrom by_constructive_rules keeping_private_names with_pinned_visibility
port_proof String.Slice.Pattern.SearchStep.endPos_ofSliceFrom by_constructive_rules keeping_private_names with_pinned_visibility

port_native_records String.Slice.Pattern.ForwardPattern
port_prop_record String.Slice.Pattern.LawfulForwardPattern
port_prop_record String.Slice.Pattern.StrictForwardPattern
port_native_records String.Slice.Pattern.ToForwardSearcher
port_native_records String.Slice.Pattern.ToForwardSearcher.DefaultForwardSearcher
port_definition String.Slice.Pattern.ToForwardSearcher.DefaultForwardSearcher.iter with_native_code keeping_private_names with_pinned_visibility
port_definition String.Slice.Pattern.ToForwardSearcher.instInhabitedDefaultForwardSearcher.default with_native_code keeping_private_names with_pinned_visibility
port_definition String.Slice.Pattern.ToForwardSearcher.instInhabitedDefaultForwardSearcher with_native_code keeping_private_names with_pinned_visibility
attribute [inline] Omega.String.Slice.Pattern.ToForwardSearcher.DefaultForwardSearcher.iter

port_definition String.Slice.Pattern.ToForwardSearcher.defaultImplementation with_native_code keeping_private_names with_pinned_visibility
attribute [inline] Omega.String.Slice.Pattern.ToForwardSearcher.defaultImplementation

port_native_records String.Slice.Pattern.BackwardPattern
port_prop_record String.Slice.Pattern.LawfulBackwardPattern
port_prop_record String.Slice.Pattern.StrictBackwardPattern
port_native_records String.Slice.Pattern.ToBackwardSearcher
port_native_records String.Slice.Pattern.ToBackwardSearcher.DefaultBackwardSearcher
port_definition String.Slice.Pattern.ToBackwardSearcher.DefaultBackwardSearcher.iter with_native_code keeping_private_names with_pinned_visibility
port_definition String.Slice.Pattern.ToBackwardSearcher.instInhabitedDefaultBackwardSearcher.default with_native_code keeping_private_names with_pinned_visibility
port_definition String.Slice.Pattern.ToBackwardSearcher.instInhabitedDefaultBackwardSearcher with_native_code keeping_private_names with_pinned_visibility
attribute [inline] Omega.String.Slice.Pattern.ToBackwardSearcher.DefaultBackwardSearcher.iter

port_definition String.Slice.Pattern.ToBackwardSearcher.defaultImplementation with_native_code keeping_private_names with_pinned_visibility
attribute [inline] Omega.String.Slice.Pattern.ToBackwardSearcher.defaultImplementation

port_alternative_proof String.Slice.Pattern.ToForwardSearcher.DefaultForwardSearcher.instIteratorIdSearchStepOfForwardPattern._proof_7 from OmegaChecks.InitPort.Alternatives.StringSlice by_constructive_rules keeping_private_names
port_definition String.Slice.Pattern.ToForwardSearcher.DefaultForwardSearcher.instIteratorIdSearchStepOfForwardPattern.match_1 with_native_code keeping_private_names with_pinned_visibility
port_alternative_proof String.Slice.Pattern.ToForwardSearcher.DefaultForwardSearcher.instIteratorIdSearchStepOfForwardPattern._proof_5 from OmegaChecks.InitPort.Alternatives.StringSlice by_constructive_rules keeping_private_names
port_alternative_proof String.Slice.Pattern.ToForwardSearcher.DefaultForwardSearcher.instIteratorIdSearchStepOfForwardPattern._proof_10 from OmegaChecks.InitPort.Alternatives.StringSlice by_constructive_rules keeping_private_names
port_proof String.Slice.Pattern.ToForwardSearcher.DefaultForwardSearcher.instIteratorIdSearchStepOfForwardPattern._proof_6 by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof String.Slice.Pattern.ToForwardSearcher.DefaultForwardSearcher.instIteratorIdSearchStepOfForwardPattern._proof_9 from OmegaChecks.InitPort.Alternatives.StringSlice by_constructive_rules keeping_private_names
port_definition String.Slice.Pattern.ToForwardSearcher.DefaultForwardSearcher.instIteratorIdSearchStepOfForwardPattern.match_3 with_native_code keeping_private_names with_pinned_visibility
port_definition String.Slice.Pattern.ToForwardSearcher.DefaultForwardSearcher.instIteratorIdSearchStepOfForwardPattern with_native_code keeping_private_names with_pinned_visibility
port_alternative_proof String.Slice.Pattern.ToBackwardSearcher.DefaultBackwardSearcher.instIteratorIdSearchStepOfBackwardPattern._proof_5 from OmegaChecks.InitPort.Alternatives.StringSlice by_constructive_rules keeping_private_names
port_alternative_proof String.Slice.Pattern.ToBackwardSearcher.DefaultBackwardSearcher.instIteratorIdSearchStepOfBackwardPattern._proof_7 from OmegaChecks.InitPort.Alternatives.StringSlice by_constructive_rules keeping_private_names
port_definition String.Slice.Pattern.ToBackwardSearcher.DefaultBackwardSearcher.instIteratorIdSearchStepOfBackwardPattern.match_1 with_native_code keeping_private_names with_pinned_visibility
port_alternative_proof String.Slice.Pattern.ToBackwardSearcher.DefaultBackwardSearcher.instIteratorIdSearchStepOfBackwardPattern._proof_9 from OmegaChecks.InitPort.Alternatives.StringSlice by_constructive_rules keeping_private_names
port_alternative_proof String.Slice.Pattern.ToBackwardSearcher.DefaultBackwardSearcher.instIteratorIdSearchStepOfBackwardPattern._proof_10 from OmegaChecks.InitPort.Alternatives.StringSlice by_constructive_rules keeping_private_names
port_proof String.Slice.Pattern.ToBackwardSearcher.DefaultBackwardSearcher.instIteratorIdSearchStepOfBackwardPattern._proof_6 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition String.Slice.Pattern.ToBackwardSearcher.DefaultBackwardSearcher.instIteratorIdSearchStepOfBackwardPattern.match_3 with_native_code keeping_private_names with_pinned_visibility
port_definition String.Slice.Pattern.ToBackwardSearcher.DefaultBackwardSearcher.instIteratorIdSearchStepOfBackwardPattern with_native_code keeping_private_names with_pinned_visibility

port_private_declaration String.Slice.Pattern.ToForwardSearcher.DefaultForwardSearcher.finitenessRelation.match_3 by_constructive_rules keeping_private_names
port_private_declaration String.Slice.Pattern.ToForwardSearcher.DefaultForwardSearcher.finitenessRelation._proof_2 by_constructive_rules keeping_private_names
port_private_declaration String.Slice.Pattern.ToForwardSearcher.DefaultForwardSearcher.finitenessRelation._proof_1 by_constructive_rules keeping_private_names
port_private_declaration String.Slice.Pattern.ToForwardSearcher.DefaultForwardSearcher.finitenessRelation by_constructive_rules keeping_private_names
port_proof String.Slice.Pattern.ToForwardSearcher.DefaultForwardSearcher.instFiniteIdSearchStepOfStrictForwardPattern by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration String.Slice.Pattern.ToBackwardSearcher.DefaultBackwardSearcher.finitenessRelation._proof_1 by_constructive_rules keeping_private_names
port_private_declaration String.Slice.Pattern.ToBackwardSearcher.DefaultBackwardSearcher.finitenessRelation._proof_2 keeping_private_names from OmegaChecks.InitPort.Alternatives.StringSearch
port_private_declaration String.Slice.Pattern.ToBackwardSearcher.DefaultBackwardSearcher.finitenessRelation by_constructive_rules keeping_private_names
port_proof String.Slice.Pattern.ToBackwardSearcher.DefaultBackwardSearcher.instFiniteIdSearchStepOfStrictBackwardPattern by_constructive_rules keeping_private_names with_pinned_visibility

attribute [instance] Omega.String.Slice.Pattern.ToForwardSearcher.instInhabitedDefaultForwardSearcher
attribute [instance] Omega.String.Slice.Pattern.ToForwardSearcher.DefaultForwardSearcher.instIteratorIdSearchStepOfForwardPattern
attribute [instance] Omega.String.Slice.Pattern.ToForwardSearcher.DefaultForwardSearcher.instFiniteIdSearchStepOfStrictForwardPattern

namespace Omega.String.Slice.Pattern
/-- Run the default forward searcher using its finite traversal witness. -/
public instance (priority := 100) ToForwardSearcher.DefaultForwardSearcher._finiteIteratorLoop.{u_1}
    {ρ : Type} (pat : ρ) {s : String.Slice} [ForwardPattern pat]
    [Std.Iterators.Finite (ToForwardSearcher.DefaultForwardSearcher pat s) Id] :
    Std.IteratorLoop (ToForwardSearcher.DefaultForwardSearcher pat s) Id Id.{u_1} :=
  let loop {α β : Type} [Std.Iterator α Id β] [Std.Iterators.Finite α Id] :
      Std.IteratorLoop α Id Id.{u_1} := {
    forIn := fun liftStep acc p it init =>
      Std.IterM.DefaultConsumers.forIn'.wf liftStep acc p Std.IteratorLoop.wellFounded_of_finite
        it init _ (fun _ h => h) }
  loop
end Omega.String.Slice.Pattern

attribute [instance] Omega.String.Slice.Pattern.ToBackwardSearcher.instInhabitedDefaultBackwardSearcher
attribute [instance] Omega.String.Slice.Pattern.ToBackwardSearcher.DefaultBackwardSearcher.instIteratorIdSearchStepOfBackwardPattern
attribute [instance] Omega.String.Slice.Pattern.ToBackwardSearcher.DefaultBackwardSearcher.instFiniteIdSearchStepOfStrictBackwardPattern

namespace Omega.String.Slice.Pattern
/-- Run the default backward searcher using its finite traversal witness. -/
public instance (priority := 100) ToBackwardSearcher.DefaultBackwardSearcher._finiteIteratorLoop.{u_1}
    {ρ : Type} (pat : ρ) {s : String.Slice} [BackwardPattern pat]
    [Std.Iterators.Finite (ToBackwardSearcher.DefaultBackwardSearcher pat s) Id] :
    Std.IteratorLoop (ToBackwardSearcher.DefaultBackwardSearcher pat s) Id Id.{u_1} :=
  let loop {α β : Type} [Std.Iterator α Id β] [Std.Iterators.Finite α Id] :
      Std.IteratorLoop α Id Id.{u_1} := {
    forIn := fun liftStep acc p it init =>
      Std.IterM.DefaultConsumers.forIn'.wf liftStep acc p Std.IteratorLoop.wellFounded_of_finite
        it init _ (fun _ h => h) }
  loop
end Omega.String.Slice.Pattern

/- Open: ToForwardSearcher.DefaultForwardSearcher.instIteratorLoopIdSearchStep and
ToBackwardSearcher.DefaultBackwardSearcher.instIteratorLoopIdSearchStep (in String.Slice.Pattern)
accept patterns that can match zero bytes forever. The checked reductions
OmegaChecks.InitBoundaries.Collector.limitedOmniscienceFromForwardSearchLoop and
limitedOmniscienceFromBackwardSearchLoop turn an implementation agreeing with the
official well-founded callbacks into a decision procedure for signals in arbitrary
Boolean streams. The finite instances require a termination witness at the call. -/

port_private_declaration String.Slice.Pattern.Internal.memcmpSlice._simp_1 by_reflexivity
port_private_declaration String.Slice.Pattern.Internal.memcmpStr._simp_1 by_reflexivity
port_private_declaration String.Slice.Pattern.Internal.memcmpSlice._proof_3 by_constructive_rules keeping_private_names
port_private_declaration String.Slice.Pattern.Internal.memcmpSlice._proof_4 by_constructive_rules keeping_private_names
port_private_declaration String.Slice.Pattern.Internal.memcmpStr._simp_2 by_reflexivity
port_private_declaration String.Slice.Pattern.Internal.memcmpStr._proof_3 by_constructive_rules keeping_private_names
port_private_declaration String.Slice.Pattern.Internal.memcmpStr.go._proof_2 by_constructive_rules keeping_private_names
port_private_declaration String.Slice.Pattern.Internal.memcmpStr.go._proof_1 by_constructive_rules keeping_private_names
port_private_declaration String.Slice.Pattern.Internal.memcmpStr.go._proof_3 by_constructive_rules keeping_private_names
port_private_declaration String.Slice.Pattern.Internal.memcmpStr.go by_constructive_rules keeping_private_names
port_definition String.Slice.Pattern.Internal.memcmpStr with_native_code keeping_private_names with_pinned_visibility
port_private_declaration String.Slice.Pattern.Internal.memcmpSlice._proof_2 by_constructive_rules keeping_private_names
port_private_declaration String.Slice.Pattern.Internal.memcmpSlice._proof_1 by_constructive_rules keeping_private_names
port_definition String.Slice.Pattern.Internal.memcmpSlice with_native_code keeping_private_names with_pinned_visibility

port_private_declaration String.Slice.Pattern.Internal.memcmpStr.go._proof_4 by_constructive_rules keeping_private_names
port_private_declaration String.Slice.Pattern.Internal.memcmpStr.go._proof_5 by_constructive_rules keeping_private_names
port_private_declaration String.Slice.Pattern.Internal.memcmpStr.go.eq_def by_pointwise_recursion keeping_private_names

port_definition String.Slice.Pattern.SearchStep.ctorIdx with_native_code keeping_private_names with_pinned_visibility

port_defeq_tags

/- Open constructor proposition equalities at their pinned types.
String.Slice.Pattern.SearchStep.matched.injEq, String.Slice.Pattern.SearchStep.rejected.injEq,
String.Slice.Pattern.ToBackwardSearcher.DefaultBackwardSearcher.mk.injEq,
String.Slice.Pattern.ToForwardSearcher.DefaultForwardSearcher.mk.injEq.
The strict .inj declarations have the pinned types. Both implications of each listed equality are
checked by hasStrictConstructorIff. -/
