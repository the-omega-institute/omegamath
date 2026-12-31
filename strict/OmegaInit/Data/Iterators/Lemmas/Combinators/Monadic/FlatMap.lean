/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Iterators.Combinators.Monadic.FlatMap
import all OmegaInit.Data.Iterators.Combinators.Monadic.FlatMap
public import OmegaInit.Data.Iterators.Consumers.Monadic.Collect
import all OmegaInit.Data.Iterators.Lemmas.Combinators.Monadic.FilterMap
import OmegaInit.Data.Array.Lemmas
import OmegaInit.Data.Iterators.Lemmas.Consumers.Monadic
import all OmegaInit.Data.Iterators.Lemmas.Consumers.Monadic.Collect
import all OmegaInit.Data.Iterators.Consumers.Monadic.Collect
import OmegaInit.Data.Iterators.Lemmas.Monadic.Basic

port_proof Std.Iterators.Types.Flatten.IsPlausibleStep.innerDone_flatMap
port_proof Std.Iterators.Types.Flatten.IsPlausibleStep.innerDone_flatMapM
port_proof Std.Iterators.Types.Flatten.IsPlausibleStep.innerSkip_flatMap
port_proof Std.Iterators.Types.Flatten.IsPlausibleStep.innerSkip_flatMapM
port_proof Std.Iterators.Types.Flatten.IsPlausibleStep.innerYield_flatMap
port_proof Std.Iterators.Types.Flatten.IsPlausibleStep.innerYield_flatMapM
port_proof Std.Iterators.Types.Flatten.IsPlausibleStep.outerDone_flatMap
port_proof Std.Iterators.Types.Flatten.IsPlausibleStep.outerDone_flatMapM
port_proof Std.Iterators.Types.Flatten.IsPlausibleStep.outerSkip_flatMap
port_proof Std.Iterators.Types.Flatten.IsPlausibleStep.outerSkip_flatMapM
port_proof Std.Iterators.Types.Flatten.IsPlausibleStep.outerYield_flatMap
port_proof Std.Iterators.Types.Flatten.IsPlausibleStep.outerYield_flatMapM
port_proof Std.IterM.flatMap.eq_1 by_reflexivity
port_proof Std.IterM.flatMapM.eq_1 by_reflexivity
port_definition Std.IterM.step_flatMapAfterM.match_1 with_native_code with_pinned_visibility
port_definition Std.IterM.step_flatMapAfterM.match_3 with_native_code with_pinned_visibility

port_private_declaration Std.IterM.flatMapAfter.eq_1 by_reflexivity exposing_proof
port_private_declaration Std.IterM.flatMapAfterM.eq_1 by_reflexivity exposing_proof
port_private_declaration Std.IterM.flattenAfter.eq_1 by_reflexivity
port_private_declaration Std.IterM.step_filterMapWithPostcondition.match_3.eq_1 by_reflexivity exposing_proof
port_private_declaration Std.IterM.step_filterMapWithPostcondition.match_3.eq_2 by_reflexivity exposing_proof
port_private_declaration Std.IterM.step_filterMapWithPostcondition.match_3.eq_3 by_reflexivity exposing_proof
port_private_declaration Std.IterM.step_filterMapWithPostcondition.match_3.splitter by_constructive_rules keeping_private_names exposing_definition
port_private_declaration Std.IterM.step_flatMapAfterM.match_1.eq_1 by_reflexivity exposing_proof
port_private_declaration Std.IterM.step_flatMapAfterM.match_1.eq_2 by_reflexivity exposing_proof
port_private_declaration Std.IterM.step_flatMapAfterM.match_1.eq_3 by_reflexivity exposing_proof
port_private_declaration Std.IterM.step_flatMapAfterM.match_1.splitter by_constructive_rules keeping_private_names exposing_definition
port_private_declaration Std.IterM.step_flatMapAfterM.match_3.eq_1 by_reflexivity exposing_proof
port_private_declaration Std.IterM.step_flatMapAfterM.match_3.eq_2 by_reflexivity exposing_proof
port_private_declaration Std.IterM.step_flatMapAfterM.match_3.splitter by_constructive_rules keeping_private_names exposing_definition
port_private_declaration Std.IterM.step_flattenAfter.match_1 by_constructive_rules keeping_private_names with_native_code
port_private_declaration Std.IterM.step_flattenAfter.match_1.eq_1 by_reflexivity
port_private_declaration Std.IterM.step_flattenAfter.match_1.eq_2 by_reflexivity
port_private_declaration Std.IterM.step_flattenAfter.match_1.eq_3 by_reflexivity
port_private_declaration Std.IterM.step_flattenAfter.match_1.splitter by_constructive_rules keeping_private_names
port_private_declaration Std.IterM.step_flattenAfter.match_3 by_constructive_rules keeping_private_names with_native_code
port_private_declaration Std.IterM.step_flattenAfter.match_3.eq_1 by_reflexivity
port_private_declaration Std.IterM.step_flattenAfter.match_3.eq_2 by_reflexivity
port_private_declaration Std.IterM.step_flattenAfter.match_3.eq_3 by_reflexivity
port_private_declaration Std.IterM.step_flattenAfter.match_3.splitter by_constructive_rules keeping_private_names
port_private_declaration Std.IterM.step_flattenAfter.match_5 by_constructive_rules keeping_private_names with_native_code
port_private_declaration Std.IterM.step_flattenAfter.match_5.eq_1 by_reflexivity
port_private_declaration Std.IterM.step_flattenAfter.match_5.eq_2 by_reflexivity
port_private_declaration Std.IterM.step_flattenAfter.match_5.splitter by_constructive_rules keeping_private_names
port_private_declaration Std.IterM.toArray_eq_match_step.match_1.eq_1 by_reflexivity exposing_proof
port_private_declaration Std.IterM.toArray_eq_match_step.match_1.eq_2 by_reflexivity exposing_proof
port_private_declaration Std.IterM.toArray_eq_match_step.match_1.eq_3 by_reflexivity exposing_proof
port_private_declaration Std.IterM.toArray_eq_match_step.match_1.splitter by_constructive_rules keeping_private_names exposing_definition
port_private_declaration Std.IterM.step_flattenAfter using (by
  intro α α₂ β m monad outer inner it₁ it₂
  cases it₂ <;>
    (delta Omega.Std.IterM.step Omega.Std.IterM.flattenAfter Omega.Std.Iterator.step
       Omega.Std.Iterators.Types.Flatten.instIterator
       Omega.Std.Iterators.Types.Flatten.instIterator.match_5
       Omega.Std.Iterators.Types.Flatten.instIterator.match_1
       Omega.Std.Iterators.Types.Flatten.instIterator.match_3
       Omega.Std.IterM.step_flattenAfter.match_5
       Omega.Std.IterM.step_flattenAfter.match_1
       Omega.Std.IterM.step_flattenAfter.match_3
     exact Omega.Eq.refl _))

port_private_finite_proof Std.IterM.toArray_flattenAfter._simp_1_1
port_private_finite_proof Std.IterM.toArray_flattenAfter._simp_1_3
port_private_finite_proof Std.IterM.toArray_flattenAfter._simp_1_4

/- Std.IterM.step_flatMapAfterM and Std.IterM.step_flatMapM imply function
extensionality on the paired continuation monad, by the checked reductions
OmegaChecks.InitBoundaries.IteratorStepLift.funextOfFlatMapAfterM and
OmegaChecks.InitBoundaries.IteratorStepLift.funextOfFlatMapM.
For the pure callback in an arbitrary lawful monad, zero-axiom proofs of
Std.IterM.step_flatMapAfter and Std.IterM.step_flatMap remain open. -/

/- The finite collection identities refer to the unrestricted collector at the
public type. The following equations remain open at that type.
Std.IterM.toList_flatMapAfterM
Std.IterM.toList_flatMapM
Std.IterM.toList_flatMapAfter
Std.IterM.toList_flatMap
Std.IterM.toArray_flatMapAfterM
Std.IterM.toArray_flatMapM
Std.IterM.toArray_flatMapAfter
Std.IterM.toArray_flatMap
-/

/- The list collector needs its monadic match-step theorem. The array collector uses
the list collector, and its last simp proof uses the monadic toList_map theorem.
Std.IterM.toList_flattenAfter
Std.IterM.toArray_flattenAfter
Std.IterM.toArray_flattenAfter._simp_1_5
-/
