/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module

prelude
public import OmegaInit.Data.Iterators.Producers.Monadic.List
public import OmegaInit.Data.Iterators.Consumers.Monadic.Collect
import all OmegaInit.Data.Iterators.Consumers.Monadic.Collect
import all OmegaInit.Data.Iterators.Consumers.Monadic.Total
import OmegaInit.Data.Array.Bootstrap
import OmegaInit.Data.Iterators.Lemmas.Consumers.Monadic.Collect
import OmegaInit.Data.List.ToArray

port_proof List.iterM.eq_1 by_reflexivity with_pinned_visibility
port_proof Std.IterM.step.eq_1 by_reflexivity exposing_proof with_pinned_visibility
port_proof List.step_iterM_nil by_reflexivity with_pinned_visibility
port_proof List.step_iterM_cons by_reflexivity with_pinned_visibility
port_definition List.step_iterM.match_1 with_native_code with_pinned_visibility
port_proof List.step_iterM by_constructive_rules with_pinned_visibility

/- The list producer is finite for every input. Its Total collectors give
the pinned public equations on this producer. The upstream grind patterns
index the unrestricted collectors, which have no strict declaration. -/
port_alternative_proof List.toArray_iterM from OmegaChecks.InitPort.Alternatives.Collect with_equivalent_type unfolding Std.IterM.ensureTermination
port_alternative_proof List.toList_iterM from OmegaChecks.InitPort.Alternatives.Collect with_equivalent_type unfolding Std.IterM.ensureTermination
port_alternative_proof List.toListRev_iterM from OmegaChecks.InitPort.Alternatives.Collect with_equivalent_type unfolding Std.IterM.ensureTermination

attribute [simp] Omega.List.step_iterM_nil Omega.List.step_iterM_cons
attribute [simp] Omega.List.toArray_iterM Omega.List.toList_iterM Omega.List.toListRev_iterM

port_private_declaration Std.IterM.toArray_eq_match_step.match_1.splitter by_constructive_rules keeping_private_names exposing_definition
port_private_declaration Std.Iterators.Types.ListIterator.instIterator.match_3.splitter by_constructive_rules keeping_private_names exposing_definition
port_private_declaration Std.IterM.toArray_eq_match_step.match_1.eq_1 by_reflexivity exposing_proof
port_private_declaration Std.IterM.toArray_eq_match_step.match_1.eq_2 by_reflexivity exposing_proof
port_private_declaration Std.IterM.toArray_eq_match_step.match_1.eq_3 by_reflexivity exposing_proof
port_private_declaration Std.Iterators.Types.ListIterator.instIterator.match_3.eq_1 by_reflexivity exposing_proof
port_private_declaration Std.Iterators.Types.ListIterator.instIterator.match_3.eq_2 by_reflexivity exposing_proof
