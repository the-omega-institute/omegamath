/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Iterators.Combinators.Monadic.Attach
import all OmegaInit.Data.Iterators.Combinators.Monadic.Attach
public import OmegaInit.Data.Iterators.Consumers.Monadic.Collect
public import OmegaInit.Data.List.Attach
import OmegaInit.Data.Array.Lemmas
import OmegaInit.Data.Iterators.Lemmas.Consumers.Monadic.Collect
import OmegaInit.Data.Iterators.Lemmas.Consumers.Monadic.Loop
import OmegaInit.Data.Iterators.Lemmas.Monadic.Basic

port_private_declaration Std.IterM.toArray_eq_match_step.match_1.eq_1 by_reflexivity exposing_proof
port_private_declaration Std.IterM.toArray_eq_match_step.match_1.eq_2 by_reflexivity exposing_proof
port_private_declaration Std.IterM.toArray_eq_match_step.match_1.eq_3 by_reflexivity exposing_proof
port_private_declaration Std.IterM.toArray_eq_match_step.match_1.splitter by_constructive_rules keeping_private_names exposing_definition
port_private_declaration Std.Iterators.Types.Attach.Monadic.modifyStep.eq_1 by_reflexivity exposing_proof
port_private_declaration Std.Iterators.Types.Attach.Monadic.modifyStep.eq_2 by_reflexivity exposing_proof
port_private_declaration Std.Iterators.Types.Attach.Monadic.modifyStep.eq_3 by_reflexivity exposing_proof
port_private_declaration Std.Iterators.Types.Attach.Monadic.modifyStep.match_1.eq_1 by_reflexivity
port_private_declaration Std.Iterators.Types.Attach.Monadic.modifyStep.match_1.eq_2 by_reflexivity
port_private_declaration Std.Iterators.Types.Attach.Monadic.modifyStep.match_1.eq_3 by_reflexivity
port_private_declaration Std.Iterators.Types.Attach.Monadic.modifyStep.match_1.splitter keeping_private_names
port_proof Std.IterM.attachWith.congr_simp by_constructive_rules keeping_private_names
port_proof Std.IterM.attachWith.eq_1 by_reflexivity
port_proof Std.IterM.step_attachWith by_constructive_rules keeping_private_names

/- Open at the pinned types. The following dependencies remain in the collection and loop proofs.
Std.IterM.map_unattach_toList_attachWith    Std.IterM.toList_eq_match_step
Std.IterM.length_attachWith    Std.IterM.up_length_toList_eq_length
Std.IterM.count_attachWith    Std.IterM.length_attachWith
Std.IterM.map_unattach_toArray_attachWith    Std.IterM.map_unattach_toList_attachWith
Std.IterM.map_unattach_toListRev_attachWith    Std.IterM.toListRev_eq
-/
