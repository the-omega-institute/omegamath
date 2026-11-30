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

port_private_declaration Std.Iter.toArray_eq_match_step.match_1.eq_1 by_reflexivity
port_private_declaration Std.Iter.toArray_eq_match_step.match_1.eq_2 by_reflexivity
port_private_declaration Std.Iter.toArray_eq_match_step.match_1.eq_3 by_reflexivity
port_private_declaration Std.Iter.toArray_eq_match_step.match_1.splitter keeping_private_names
port_private_declaration Std.Iter.atIdxSlow?.match_1.eq_1 by_reflexivity
port_private_declaration Std.Iter.atIdxSlow?.match_1.eq_2 by_reflexivity
port_private_declaration Std.Iter.atIdxSlow?.match_1.splitter keeping_private_names
port_private_declaration Std.Iter.atIdxSlow?.match_3.eq_1 by_reflexivity
port_private_declaration Std.Iter.atIdxSlow?.match_3.eq_2 by_reflexivity
port_private_declaration Std.Iter.atIdxSlow?.match_3.eq_3 by_reflexivity
port_private_declaration Std.Iter.atIdxSlow?.match_3.splitter keeping_private_names

/- The pinned statements below mention unrestricted access or collection. Their
finite-iterator reformulations are checked against the pinned operations.
Std.Iter.getElem?_toList_eq_atIdxSlow?
Std.Iter.isPlausibleIndirectOutput_of_mem_toArray
Std.Iter.isPlausibleIndirectOutput_of_mem_toList
Std.Iter.isPlausibleIndirectOutput_of_mem_toListRev
Std.Iter.reverse_toListRev
Std.Iter.reverse_toListRev_ensureTermination
Std.Iter.toArray_ensureTermination
Std.Iter.toArray_ensureTermination_eq_match_step
Std.Iter.toArray_eq_match_step
Std.Iter.toArray_eq_toArray_toIterM
Std.Iter.toArray_toList
Std.Iter.toArray_toList_ensureTermination
Std.Iter.toListRev_ensureTermination
Std.Iter.toListRev_ensureTermination_eq_match_step
Std.Iter.toListRev_ensureTermination_eq_toListRev
Std.Iter.toListRev_eq
Std.Iter.toListRev_eq_match_step
Std.Iter.toListRev_eq_toListRev_toIterM
Std.Iter.toList_ensureTermination
Std.Iter.toList_ensureTermination_eq_match_step
Std.Iter.toList_eq_match_step
Std.Iter.toList_eq_of_atIdxSlow?_eq
Std.Iter.toList_eq_toList_toIterM
Std.Iter.toList_toArray
Std.Iter.toList_toArray_ensureTermination
Std.IterM.toArray_toIter
Std.IterM.toListRev_toIter
Std.IterM.toList_toIter

Std.IterM.run_toList_mk' has no finiteness premise. Its two unrestricted list
collectors remain unavailable. The following generated simplification and cbv
declarations also depend on the access or collection interface.
Std.Iter.toList_toArray._simp_1_1
Std.Iter.toArray_toList._simp_1_1
Std.Iter.reverse_toListRev._simp_1_1
Std.Iter.isPlausibleIndirectOutput_of_mem_toList._simp_1_1
Std.Iter.toArray_toList._cbv_eval_1 -/

port_finite_proof Std.Iter.toList_eq_match_step from OmegaChecks.InitPort.Alternatives.Collect

port_finite_proof Std.Iter.toArray_eq_toArray_toIterM
port_finite_proof Std.Iter.toList_eq_toList_toIterM from OmegaChecks.InitPort.Alternatives.Collect
port_finite_proof Std.Iter.toList_toArray from OmegaChecks.InitPort.Alternatives.FiniteSlice

port_finite_proof Std.Iter.toList_ensureTermination
port_finite_proof Std.Iter.toList_ensureTermination_eq_match_step

port_defeq_tags

port_private_finite_proof Std.Iter.toArray_toList._simp_1_1
port_finite_proof Std.Iter.toArray_toList
