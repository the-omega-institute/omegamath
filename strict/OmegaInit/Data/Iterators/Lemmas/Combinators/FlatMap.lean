/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Iterators.Combinators.FlatMap
public import OmegaInit.Data.Iterators.Combinators.FilterMap
public import OmegaInit.Data.Iterators.Consumers.Collect
import all OmegaInit.Data.Iterators.Combinators.FlatMap
import all OmegaInit.Data.Iterators.Combinators.Monadic.FlatMap
import all OmegaInit.Data.Iterators.Combinators.FilterMap
import OmegaInit.Data.Iterators.Lemmas.Combinators.FilterMap
import OmegaInit.Data.Iterators.Lemmas.Combinators.Monadic.FilterMap
import OmegaInit.Data.Iterators.Lemmas.Combinators.Monadic.FlatMap
import OmegaInit.Data.List.Monadic
import OmegaInit.Data.Option.Lemmas
import OmegaInit.Data.Iterators.Lemmas.Basic
import OmegaInit.Data.Array.Bootstrap
import OmegaInit.Data.Array.Lemmas
import all OmegaInit.Data.Iterators.Consumers.Monadic.Collect
import all OmegaInit.Data.Iterators.Consumers.Collect

port_proof Std.Iterators.Types.Flatten.IsPlausibleStep.innerDone_flatMapM_pure
port_proof Std.Iterators.Types.Flatten.IsPlausibleStep.innerDone_flatMap_pure
port_proof Std.Iterators.Types.Flatten.IsPlausibleStep.innerSkip_flatMapM_pure
port_proof Std.Iterators.Types.Flatten.IsPlausibleStep.innerSkip_flatMap_pure
port_proof Std.Iterators.Types.Flatten.IsPlausibleStep.innerYield_flatMapM_pure
port_proof Std.Iterators.Types.Flatten.IsPlausibleStep.innerYield_flatMap_pure
port_proof Std.Iterators.Types.Flatten.IsPlausibleStep.outerDone_flatMapM_pure
port_proof Std.Iterators.Types.Flatten.IsPlausibleStep.outerDone_flatMap_pure
port_proof Std.Iterators.Types.Flatten.IsPlausibleStep.outerSkip_flatMapM_pure
port_proof Std.Iterators.Types.Flatten.IsPlausibleStep.outerSkip_flatMap_pure
port_alternative_proof Std.Iterators.Types.Flatten.IsPlausibleStep.outerYield_flatMapM_pure from OmegaChecks.InitPort.Alternatives.IteratorSlice
port_proof Std.Iterators.Types.Flatten.IsPlausibleStep.outerYield_flatMap_pure
port_proof Std.Iter.flatMap.eq_1 by_reflexivity
port_proof Std.Iter.flatMapM.eq_1 by_reflexivity
port_proof Std.Iter.step.eq_1 by_constructive_rules exposing_proof keeping_private_names with_pinned_visibility
port_definition Std.Iter.step_flatMapAfter.match_1 with_native_code with_pinned_visibility
port_definition Std.Iter.step_flatMapAfterM.match_1 with_native_code with_pinned_visibility
port_definition Std.Iter.step_flatMapAfterM.match_3 with_native_code with_pinned_visibility
port_definition Std.Iter.step_flatMapAfterM.match_5 with_native_code with_pinned_visibility
port_definition Std.Iter.toList_flatMapAfterM.match_1 with_native_code with_pinned_visibility

port_alternative_proof Std.Iter.step_flatMapAfter from OmegaChecks.InitPort.Alternatives.IteratorSlice
port_alternative_proof Std.Iter.step_flatMap from OmegaChecks.InitPort.Alternatives.IteratorSlice

port_private_declaration Std.Iter.flatMapAfter.eq_1 by_reflexivity exposing_proof
port_private_declaration Std.Iter.flatMapAfterM.eq_1 by_reflexivity exposing_proof
port_private_declaration Std.Iter.step_flatMapAfter.match_1.eq_1 by_reflexivity exposing_proof
port_private_declaration Std.Iter.step_flatMapAfter.match_1.eq_2 by_reflexivity exposing_proof
port_private_declaration Std.Iter.step_flatMapAfter.match_1.splitter by_constructive_rules keeping_private_names exposing_definition
port_private_declaration Std.Iter.step_flatMapAfterM.match_1.eq_1 by_reflexivity exposing_proof
port_private_declaration Std.Iter.step_flatMapAfterM.match_1.eq_2 by_reflexivity exposing_proof
port_private_declaration Std.Iter.step_flatMapAfterM.match_1.eq_3 by_reflexivity exposing_proof
port_private_declaration Std.Iter.step_flatMapAfterM.match_1.splitter by_constructive_rules keeping_private_names exposing_definition
port_private_declaration Std.Iter.step_flatMapAfterM.match_3.eq_1 by_reflexivity exposing_proof
port_private_declaration Std.Iter.step_flatMapAfterM.match_3.eq_2 by_reflexivity exposing_proof
port_private_declaration Std.Iter.step_flatMapAfterM.match_3.eq_3 by_reflexivity exposing_proof
port_private_declaration Std.Iter.step_flatMapAfterM.match_3.splitter by_constructive_rules keeping_private_names exposing_definition
port_private_declaration Std.Iter.step_flatMapAfterM.match_5.eq_1 by_reflexivity exposing_proof
port_private_declaration Std.Iter.step_flatMapAfterM.match_5.eq_2 by_reflexivity exposing_proof
port_private_declaration Std.Iter.step_flatMapAfterM.match_5.splitter by_constructive_rules keeping_private_names exposing_definition
port_private_declaration Std.Iter.toList_flatMapAfterM.match_1.eq_1 by_reflexivity exposing_proof
port_private_declaration Std.Iter.toList_flatMapAfterM.match_1.eq_2 by_reflexivity exposing_proof
port_private_declaration Std.Iter.toList_flatMapAfterM.match_1.splitter by_constructive_rules keeping_private_names exposing_definition
port_private_declaration Std.IterM.step_flatMapAfterM.match_1.eq_1 by_reflexivity exposing_proof
port_private_declaration Std.IterM.step_flatMapAfterM.match_1.eq_2 by_reflexivity exposing_proof
port_private_declaration Std.IterM.step_flatMapAfterM.match_1.eq_3 by_reflexivity exposing_proof
port_private_declaration Std.IterM.step_flatMapAfterM.match_1.splitter by_constructive_rules keeping_private_names exposing_definition
port_private_declaration Std.IterM.step_flatMapAfterM.match_3.eq_1 by_reflexivity exposing_proof
port_private_declaration Std.IterM.step_flatMapAfterM.match_3.eq_2 by_reflexivity exposing_proof
port_private_declaration Std.IterM.step_flatMapAfterM.match_3.splitter by_constructive_rules keeping_private_names exposing_definition
port_private_declaration Std.Iter.step_filterMapWithPostcondition.match_3.eq_1 by_reflexivity exposing_proof
port_private_declaration Std.Iter.step_filterMapWithPostcondition.match_3.eq_2 by_reflexivity exposing_proof
port_private_declaration Std.Iter.step_filterMapWithPostcondition.match_3.eq_3 by_reflexivity exposing_proof
port_private_declaration Std.Iter.step_filterMapWithPostcondition.match_3.splitter by_constructive_rules keeping_private_names exposing_definition

/- IteratorStepLift.pureFlatMapAfterIffInitial and pureFlatMapIff compare the
original step equations for a pure source and an arbitrary lawful target monad.
With an inner iterator present, the equation holds by reflexivity. The skip and
done branches use the monad laws and Shrink.inflate_deflate. For a yield,
pureFlatMapAfterOfBindCongruentAt proves the equation when binding the attached
callback result respects pointwise equality of continuations. This holds for
Option and Except. The yield branch for an arbitrary lawful target monad is open.
Std.Iter.step_flatMapAfterM
Std.Iter.step_flatMapM
-/

port_finite_proof Std.Iter.toList_flatMapAfter from OmegaChecks.InitPort.Alternatives.Collect expanding_rule Std.Iter.toList_eq_match_step
port_finite_proof Std.Iter.toList_flatMap from OmegaChecks.InitPort.Alternatives.Collect
port_finite_proof Std.Iter.toArray_flatMapAfter from OmegaChecks.InitPort.Alternatives.Collect expanding_rule Std.Iter.toList_eq_match_step
port_finite_proof Std.Iter.toArray_flatMap from OmegaChecks.InitPort.Alternatives.Collect

/- These effectful collection statements also refer to unrestricted collectors.
A proof of the corresponding interaction on finite input remains open.
Std.Iter.toArray_flatMapAfterM
Std.Iter.toArray_flatMapM
Std.Iter.toList_flatMapAfterM
Std.Iter.toList_flatMapM
-/

/- The original defining equations unfold the unrestricted collecting loop.
Std.Iter.toArray.eq_1
Std.Iter.toList.eq_1
-/

attribute [cbv_eval] Omega.Std.Iter.toList_flatMap Omega.Std.Iter.toArray_flatMap
port_defeq_tags
