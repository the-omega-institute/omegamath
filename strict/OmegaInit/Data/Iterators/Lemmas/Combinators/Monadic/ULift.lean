/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Iterators.Combinators.Monadic.ULift
import OmegaInit.Data.Array.Lemmas
import OmegaInit.Data.Iterators.Lemmas.Consumers.Monadic.Collect
import OmegaInit.Data.Iterators.Lemmas.Consumers.Monadic.Loop
import OmegaInit.Data.Iterators.Lemmas.Monadic.Basic

port_definition Std.IterM.step_uLift.match_1 with_native_code with_pinned_visibility
port_private_declaration Std.IterM.length_eq_match_step.match_1.eq_1 by_reflexivity exposing_proof
port_private_declaration Std.IterM.length_eq_match_step.match_1.eq_2 by_reflexivity exposing_proof
port_private_declaration Std.IterM.length_eq_match_step.match_1.eq_3 by_reflexivity exposing_proof
port_private_declaration Std.IterM.length_eq_match_step.match_1.splitter by_constructive_rules keeping_private_names exposing_definition
port_private_declaration Std.IterM.step_uLift.match_1.eq_1 by_reflexivity exposing_proof
port_private_declaration Std.IterM.step_uLift.match_1.eq_2 by_reflexivity exposing_proof
port_private_declaration Std.IterM.step_uLift.match_1.eq_3 by_reflexivity exposing_proof
port_private_declaration Std.IterM.step_uLift.match_1.splitter by_constructive_rules keeping_private_names exposing_definition
port_private_declaration Std.IterM.toArray_eq_match_step.match_1.eq_1 by_reflexivity exposing_proof
port_private_declaration Std.IterM.toArray_eq_match_step.match_1.eq_2 by_reflexivity exposing_proof
port_private_declaration Std.IterM.toArray_eq_match_step.match_1.eq_3 by_reflexivity exposing_proof
port_private_declaration Std.IterM.toArray_eq_match_step.match_1.splitter by_constructive_rules keeping_private_names exposing_definition
port_private_declaration Std.Iterators.Types.ULiftIterator.Monadic.modifyStep.match_1.eq_1 by_reflexivity exposing_proof
port_private_declaration Std.Iterators.Types.ULiftIterator.Monadic.modifyStep.match_1.eq_2 by_reflexivity exposing_proof
port_private_declaration Std.Iterators.Types.ULiftIterator.Monadic.modifyStep.match_1.eq_3 by_reflexivity exposing_proof
port_private_declaration Std.Iterators.Types.ULiftIterator.Monadic.modifyStep.match_1.splitter by_constructive_rules keeping_private_names exposing_definition
port_proof Std.IterM.uLift.eq_1 by_reflexivity
port_proof Std.Iterators.Types.ULiftIterator.Monadic.modifyStep.eq_1 by_reflexivity
port_proof Std.Iterators.Types.ULiftIterator.Monadic.modifyStep.eq_2 by_reflexivity
port_proof Std.Iterators.Types.ULiftIterator.Monadic.modifyStep.eq_3 by_reflexivity

/- Open at the pinned types. The following dependencies remain in the collection and loop proofs.
Std.IterM.length_uLift    Std.Iterators.instLawfulMonadULiftT
Std.IterM.count_uLift    Std.IterM.length_uLift
Std.IterM.step_uLift    bind_congr
Std.IterM.toArray_uLift    Std.Iterators.instLawfulMonadULiftT
Std.IterM.toListRev_uLift    Std.Iterators.instLawfulMonadULiftT
Std.IterM.toList_uLift    Std.IterM.toList_eq_match_step
-/


port_proof Std.IterM.step.eq_1 by_constructive_rules exposing_proof keeping_private_names with_pinned_visibility
port_proof Std.PlausibleIterStep.yield.congr_simp by_constructive_rules exposing_proof keeping_private_names with_pinned_visibility

port_defeq_tags
