/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module

prelude
import OmegaInit.Data.Iterators.Lemmas.Basic
public import OmegaInit.Data.Iterators.Combinators.Take
public import OmegaInit.Data.Iterators.Lemmas.Combinators.Monadic.Take
public import OmegaInit.Data.Iterators.Consumers.Access
public import OmegaInit.Data.Iterators.Consumers.Collect
import all OmegaInit.Data.Iterators.Combinators.Take
import all OmegaInit.Data.Iterators.Combinators.Monadic.Take
import all OmegaInit.Data.Iterators.Lemmas.Combinators.Monadic.Take
import all OmegaInit.Data.Iterators.Basic
import OmegaInit.Data.Iterators.Lemmas.Consumers.Access
import OmegaInit.Data.Iterators.Lemmas.Consumers.Collect
import OmegaInit.Data.List.Nat.TakeDrop
import OmegaInit.Data.Array.Lemmas
import OmegaInit.Data.Nat.Lemmas

port_proof Std.Iter.take_eq_toIter_take_toIterM by_reflexivity
port_proof Std.Iter.toTake_eq_toIter_toTake_toIterM by_reflexivity
port_proof Std.Iter.toTake.congr_simp by_constructive_rules
port_definition Std.Iter.step_take.match_1 with_native_code with_pinned_visibility
port_definition Std.Iter.step_take.match_3 with_native_code with_pinned_visibility
port_alternative_proof Std.Iter.step_take from OmegaChecks.InitPort.Alternatives.IteratorSlice
port_proof Std.Iter.step_toTake by_constructive_casts

port_private_declaration Std.IterM.step_take.match_1.eq_1 by_reflexivity exposing_proof
port_private_declaration Std.IterM.step_take.match_1.eq_2 by_reflexivity exposing_proof
port_private_declaration Std.IterM.step_take.match_1.eq_3 by_reflexivity exposing_proof
port_private_declaration Std.IterM.step_take.match_1.splitter by_constructive_rules keeping_private_names exposing_definition
port_private_declaration Std.IterM.step_take.match_3.eq_1 by_reflexivity exposing_proof
port_private_declaration Std.IterM.step_take.match_3.eq_2 by_reflexivity exposing_proof
port_private_declaration Std.IterM.step_take.match_3.splitter by_constructive_rules keeping_private_names exposing_definition
port_private_declaration Std.Iter.step_take.match_1.eq_1 by_reflexivity exposing_proof
port_private_declaration Std.Iter.step_take.match_1.eq_2 by_reflexivity exposing_proof
port_private_declaration Std.Iter.step_take.match_1.eq_3 by_reflexivity exposing_proof
port_private_declaration Std.Iter.step_take.match_1.splitter by_constructive_rules keeping_private_names exposing_definition
port_private_declaration Std.Iter.step_take.match_3.eq_1 by_reflexivity exposing_proof
port_private_declaration Std.Iter.step_take.match_3.eq_2 by_reflexivity exposing_proof
port_private_declaration Std.Iter.step_take.match_3.splitter by_constructive_rules keeping_private_names exposing_definition
port_private_declaration Std.Iter.atIdxSlow?_eq_match.match_1.eq_1 by_reflexivity exposing_proof
port_private_declaration Std.Iter.atIdxSlow?_eq_match.match_1.eq_2 by_reflexivity exposing_proof
port_private_declaration Std.Iter.atIdxSlow?_eq_match.match_1.splitter by_constructive_rules keeping_private_names exposing_definition
port_private_declaration Std.Iter.atIdxSlow?_eq_match.match_3.eq_1 by_reflexivity exposing_proof
port_private_declaration Std.Iter.atIdxSlow?_eq_match.match_3.eq_2 by_reflexivity exposing_proof
port_private_declaration Std.Iter.atIdxSlow?_eq_match.match_3.eq_3 by_reflexivity exposing_proof
port_private_declaration Std.Iter.atIdxSlow?_eq_match.match_3.splitter by_constructive_rules keeping_private_names exposing_definition

port_private_declaration Std.Iter.toArray_eq_match_step.match_1.eq_1 by_reflexivity exposing_proof
port_private_declaration Std.Iter.toArray_eq_match_step.match_1.eq_2 by_reflexivity exposing_proof
port_private_declaration Std.Iter.toArray_eq_match_step.match_1.eq_3 by_reflexivity exposing_proof
port_private_declaration Std.Iter.toArray_eq_match_step.match_1.splitter by_constructive_rules keeping_private_names exposing_definition

port_finite_proof Std.Iter.toList_take_of_finite
port_finite_proof Std.Iter.toList_toTake from OmegaChecks.InitPort.Alternatives.FiniteSlice

port_finite_proof Std.Iter.toList_take_zero
port_finite_proof Std.Iter.toListRev_take_of_finite
port_finite_proof Std.Iter.toArray_take_of_finite
port_finite_proof Std.Iter.atIdxSlow?_take from OmegaChecks.InitPort.Alternatives.Collect

attribute [cbv_eval] Omega.Std.Iter.toList_take_of_finite Omega.Std.Iter.toArray_take_of_finite
port_direct_simp_rules
port_defeq_tags
