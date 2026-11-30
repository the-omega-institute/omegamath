/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module

prelude
import all OmegaInit.Control.Id
import all OmegaInit.Data.Iterators.Consumers.Monadic.Collect
import all OmegaInit.Data.Iterators.Internal.LawfulMonadLiftFunction
import all OmegaInit.Data.Array.Basic
import all OmegaInit.Data.Array.Lemmas
import all OmegaInit.Data.List.Lemmas
import all OmegaInit.Data.Iterators.Lemmas.Basic
import all OmegaInit.Data.Iterators.Lemmas.Consumers.Access
public import OmegaInit.Data.Iterators.Consumers.Access
import all OmegaInit.Data.Iterators.Consumers.Access
import all OmegaInit.Data.Iterators.Consumers.Collect
import all OmegaInit.Data.Iterators.Consumers.Total
import all OmegaInit.Data.Iterators.Consumers.Monadic.Total
public import OmegaInit.Data.Iterators.Consumers.Collect
import all OmegaInit.Data.Iterators.Basic
import OmegaInit.Data.Array.Bootstrap
import all OmegaInit.Data.Iterators.Lemmas.Consumers.Monadic.Collect

port_definition Std.Iter.toArray_eq_match_step.match_1 with_native_code with_pinned_visibility
port_proof Std.Iter.Total.toArray.congr_simp by_constructive_rules
port_proof Std.Iter.Total.toListRev.congr_simp by_constructive_rules
port_proof Std.Iter.Total.toList.congr_simp by_constructive_rules

port_private_declaration Std.Iter.toArray_eq_match_step.match_1.eq_1 by_reflexivity exposing_proof
port_private_declaration Std.Iter.toArray_eq_match_step.match_1.eq_2 by_reflexivity exposing_proof
port_private_declaration Std.Iter.toArray_eq_match_step.match_1.eq_3 by_reflexivity exposing_proof
port_private_declaration Std.Iter.toArray_eq_match_step.match_1.splitter by_constructive_rules keeping_private_names exposing_definition
port_private_declaration Std.Iter.atIdxSlow?.match_1.eq_1 by_reflexivity exposing_proof
port_private_declaration Std.Iter.atIdxSlow?.match_1.eq_2 by_reflexivity exposing_proof
port_private_declaration Std.Iter.atIdxSlow?.match_1.splitter by_constructive_rules keeping_private_names exposing_definition
port_private_declaration Std.Iter.atIdxSlow?.match_3.eq_1 by_reflexivity exposing_proof
port_private_declaration Std.Iter.atIdxSlow?.match_3.eq_2 by_reflexivity exposing_proof
port_private_declaration Std.Iter.atIdxSlow?.match_3.eq_3 by_reflexivity exposing_proof
port_private_declaration Std.Iter.atIdxSlow?.match_3.splitter by_constructive_rules keeping_private_names exposing_definition

/- Std.IterM.run_toList_mk' collects an unrestricted iterator without a Finite
instance. The local simplification proofs have unresolved dependencies:
Std.Iter.reverse_toListRev._simp_1_1 uses the generic monadic reverse law,
Std.Iter.isPlausibleIndirectOutput_of_mem_toList._simp_1_1 uses propext, and
Std.Iter.toList_toArray._simp_1_1 uses the monadic list/array conversion law.
-/

port_finite_proof Std.Iter.toList_eq_match_step from OmegaChecks.InitPort.Alternatives.Collect

port_finite_proof Std.Iter.toArray_eq_toArray_toIterM
port_finite_proof Std.Iter.toList_eq_toList_toIterM from OmegaChecks.InitPort.Alternatives.Collect
port_finite_proof Std.Iter.toList_toArray from OmegaChecks.InitPort.Alternatives.FiniteSlice

port_finite_proof Std.Iter.toList_ensureTermination
port_finite_proof Std.Iter.toList_ensureTermination_eq_match_step


port_private_finite_proof Std.Iter.toArray_toList._simp_1_1
port_finite_proof Std.Iter.toArray_toList

port_finite_proof Std.Iter.toListRev_eq_toListRev_toIterM
port_finite_proof Std.Iter.toListRev_eq from OmegaChecks.InitPort.Alternatives.Collect
port_finite_proof Std.Iter.toListRev_ensureTermination_eq_toListRev
port_finite_proof Std.Iter.toListRev_ensureTermination
port_finite_proof Std.Iter.reverse_toListRev from OmegaChecks.InitPort.Alternatives.IteratorFilter
port_finite_proof Std.Iter.reverse_toListRev_ensureTermination
port_finite_proof Std.Iter.toListRev_eq_match_step from OmegaChecks.InitPort.Alternatives.IteratorFilter
port_finite_proof Std.Iter.toListRev_ensureTermination_eq_match_step
port_finite_proof Std.Iter.toArray_ensureTermination
port_finite_proof Std.Iter.toList_toArray_ensureTermination
port_finite_proof Std.Iter.toArray_toList_ensureTermination
port_finite_proof Std.Iter.toArray_eq_match_step from OmegaChecks.InitPort.Alternatives.IteratorFilter
port_finite_proof Std.Iter.toArray_ensureTermination_eq_match_step
port_finite_proof Std.Iter.isPlausibleIndirectOutput_of_mem_toList
port_finite_proof Std.Iter.isPlausibleIndirectOutput_of_mem_toArray
port_finite_proof Std.Iter.isPlausibleIndirectOutput_of_mem_toListRev
port_proof Std.Iter.step.eq_1 by_constructive_rules exposing_proof keeping_private_names with_pinned_visibility
port_finite_proof Std.IterM.toList_toIter
port_finite_proof Std.IterM.toListRev_toIter
port_finite_proof Std.IterM.toArray_toIter
port_finite_proof Std.Iter.getElem?_toList_eq_atIdxSlow? from OmegaChecks.InitPort.Alternatives.Collect
port_finite_proof Std.Iter.toList_eq_of_atIdxSlow?_eq from OmegaChecks.InitPort.Alternatives.Collect

port_cbv_eval_reverse Omega.Std.Iter.toArray_toList
attribute [cbv_eval] Omega.Std.Iter.toListRev_eq
port_direct_simp_rules
port_defeq_tags
