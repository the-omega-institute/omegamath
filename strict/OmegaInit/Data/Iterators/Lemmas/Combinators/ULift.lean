/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Iterators.Combinators.ULift
import all OmegaInit.Data.Iterators.Combinators.Monadic.ULift
public import OmegaInit.Data.Iterators.Consumers.Collect
public import OmegaInit.Data.Iterators.Consumers.Loop
import OmegaInit.Data.Array.Lemmas
import OmegaInit.Data.Iterators.Lemmas.Combinators.Monadic.ULift
import OmegaInit.Data.Iterators.Lemmas.Consumers.Collect
import OmegaInit.Data.Iterators.Lemmas.Consumers.Loop

port_definition Std.Iter.step_uLift.match_1 with_native_code with_pinned_visibility
port_private_declaration Std.Iter.step_uLift.match_1.eq_1 by_reflexivity
port_private_declaration Std.Iter.step_uLift.match_1.eq_2 by_reflexivity
port_private_declaration Std.Iter.step_uLift.match_1.eq_3 by_reflexivity
port_private_declaration Std.Iter.step_uLift.match_1.splitter keeping_private_names
port_private_declaration Std.IterM.step_uLift.match_1.eq_1 by_reflexivity
port_private_declaration Std.IterM.step_uLift.match_1.eq_2 by_reflexivity
port_private_declaration Std.IterM.step_uLift.match_1.eq_3 by_reflexivity
port_private_declaration Std.IterM.step_uLift.match_1.splitter keeping_private_names
port_proof Std.Iter.uLift_eq_toIter_uLift_toIterM by_reflexivity
port_alternative_proof Std.Iter.step_uLift from OmegaChecks.InitPort.Alternatives.IteratorSlice by_constructive_rules keeping_private_names

/- The pinned statements use an unrestricted collector, index lookup or loop instance.
The generated strict product checks the corresponding finite or productive specialization.
Std.Iter.count_uLift
Std.Iter.length_uLift
Std.Iter.toArray_uLift
Std.Iter.toListRev_uLift
Std.Iter.toList_uLift
-/
