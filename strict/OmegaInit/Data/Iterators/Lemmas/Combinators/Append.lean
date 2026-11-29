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

port_definition Std.Iter.step_append.match_1 with_native_code with_pinned_visibility
port_private_declaration Std.Iter.step_append.match_1.eq_1 by_reflexivity
port_private_declaration Std.Iter.step_append.match_1.eq_2 by_reflexivity
port_private_declaration Std.Iter.step_append.match_1.eq_3 by_reflexivity
port_private_declaration Std.Iter.step_append.match_1.splitter keeping_private_names
port_private_declaration Std.IterM.step_append.match_1.eq_1 by_reflexivity
port_private_declaration Std.IterM.step_append.match_1.eq_2 by_reflexivity
port_private_declaration Std.IterM.step_append.match_1.eq_3 by_reflexivity
port_private_declaration Std.IterM.step_append.match_1.splitter keeping_private_names
port_proof Std.Iter.Intermediate.appendSnd.eq_1 by_reflexivity
port_proof Std.Iter.Intermediate.appendSnd_eq_toIter_appendSnd_toIterM by_reflexivity
port_proof Std.Iter.append_eq_toIter_append_toIterM by_reflexivity
port_proof Std.Iter.Intermediate.step_appendSnd by_constructive_rules keeping_private_names
port_proof Std.Iter.step_append by_constructive_rules keeping_private_names

port_alternative_proof Std.Iter.atIdxSlow?_appendSnd from OmegaChecks.InitPort.Alternatives.Collect with_equivalent_type unfolding Std.Iter.ensureTermination
port_alternative_proof Std.Iter.atIdxSlow?_append_of_productive from OmegaChecks.InitPort.Alternatives.Collect with_equivalent_type unfolding Std.Iter.ensureTermination

/- The pinned statements use an unrestricted collector, index lookup or loop instance.
The generated strict product checks the corresponding finite or productive specialization.
Std.Iter.atIdxSlow?_append
Std.Iter.atIdxSlow?_append_of_eq_some
Std.Iter.toArray_append
Std.Iter.toListRev_append
Std.Iter.toList_append
-/
