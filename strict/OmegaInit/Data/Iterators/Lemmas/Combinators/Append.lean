/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Iterators.Combinators.Append
public import OmegaInit.Data.Iterators.Lemmas.Combinators.Monadic.Append
public import OmegaInit.Data.Iterators.Consumers.Collect
public import OmegaInit.Data.Iterators.Consumers.Access
import all OmegaInit.Data.Iterators.Consumers.Access
import OmegaInit.Data.Iterators.Lemmas.Consumers.Collect
import OmegaInit.Data.Iterators.Lemmas.Consumers.Access
import OmegaInit.Data.Iterators.Lemmas.Basic
import OmegaInit.Omega
import all OmegaInit.Data.Iterators.Consumers.Collect
import all OmegaInit.Data.Iterators.Consumers.Monadic.Collect
import OmegaInit.Data.Array.Bootstrap
import OmegaInit.Data.Array.Lemmas
import OmegaInit.Data.List.Lemmas

port_definition Std.Iter.step_append.match_1 with_native_code with_pinned_visibility
port_private_declaration Std.Iter.step_append.match_1.eq_1 by_reflexivity exposing_proof
port_private_declaration Std.Iter.step_append.match_1.eq_2 by_reflexivity exposing_proof
port_private_declaration Std.Iter.step_append.match_1.eq_3 by_reflexivity exposing_proof
port_private_declaration Std.Iter.step_append.match_1.splitter by_constructive_rules keeping_private_names exposing_definition
port_private_declaration Std.IterM.step_append.match_1.eq_1 by_reflexivity exposing_proof
port_private_declaration Std.IterM.step_append.match_1.eq_2 by_reflexivity exposing_proof
port_private_declaration Std.IterM.step_append.match_1.eq_3 by_reflexivity exposing_proof
port_private_declaration Std.IterM.step_append.match_1.splitter by_constructive_rules keeping_private_names exposing_definition
port_proof Std.Iter.Intermediate.appendSnd.eq_1 by_reflexivity
port_proof Std.Iter.Intermediate.appendSnd_eq_toIter_appendSnd_toIterM by_reflexivity
port_proof Std.Iter.append_eq_toIter_append_toIterM by_reflexivity
port_proof Std.Iter.Intermediate.step_appendSnd by_constructive_rules keeping_private_names
port_proof Std.Iter.step_append by_constructive_rules keeping_private_names

port_alternative_proof Std.Iter.atIdxSlow?_appendSnd from OmegaChecks.InitPort.Alternatives.Collect with_equivalent_type unfolding Std.Iter.ensureTermination
port_alternative_proof Std.Iter.atIdxSlow?_append_of_productive from OmegaChecks.InitPort.Alternatives.Collect with_equivalent_type unfolding Std.Iter.ensureTermination

port_alternative_proof Std.Iter.atIdxSlow?_append_of_eq_some from OmegaChecks.InitPort.Alternatives.Collect with_equivalent_type unfolding Std.Iter.ensureTermination
port_alternative_proof Std.Iter.atIdxSlow?_append from OmegaChecks.InitPort.Alternatives.Collect with_equivalent_type unfolding Std.Iter.ensureTermination
port_alternative_proof Std.Iter.toList_append from OmegaChecks.InitPort.Alternatives.Collect with_equivalent_type unfolding Std.Iter.ensureTermination
port_alternative_proof Std.Iter.toListRev_append from OmegaChecks.InitPort.Alternatives.Collect with_equivalent_type unfolding Std.IterM.ensureTermination
port_alternative_proof Std.Iter.toArray_append from OmegaChecks.InitPort.Alternatives.Collect with_equivalent_type unfolding Std.IterM.ensureTermination

port_private_finite_proof Std.Iter.atIdxSlow?_append_of_productive._proof_1_1
port_private_finite_proof Std.Iter.atIdxSlow?_append_of_productive._proof_1_4
port_private_finite_proof Std.Iter.atIdxSlow?_append_of_productive._proof_1_7
port_private_finite_proof Std.Iter.atIdxSlow?_append_of_productive._proof_1_6
port_private_finite_proof Std.Iter.atIdxSlow?_append_of_productive._proof_1_5

/- Std.Iter.atIdxSlow?_append_of_productive.match_1_2 mentions unrestricted atIdxSlow?
in its type. Std.Iter.atIdxSlow?_append._simp_1_1 uses propext. -/
