/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Iterators.Combinators.Monadic.Append
public import OmegaInit.Data.Iterators.Consumers.Monadic.Collect
import OmegaInit.Data.Iterators.Lemmas.Consumers.Monadic.Collect
import OmegaInit.Data.Iterators.Lemmas.Monadic.Basic
import OmegaInit.Data.List.Lemmas
import OmegaInit.Data.List.ToArray

port_definition Std.IterM.step_append.match_1 with_native_code with_pinned_visibility
port_private_declaration Std.IterM.step_append.match_1.eq_1 by_reflexivity
port_private_declaration Std.IterM.step_append.match_1.eq_2 by_reflexivity
port_private_declaration Std.IterM.step_append.match_1.eq_3 by_reflexivity
port_private_declaration Std.IterM.step_append.match_1.splitter keeping_private_names
port_private_declaration Std.IterM.toArray_eq_match_step.match_1.eq_1 by_reflexivity
port_private_declaration Std.IterM.toArray_eq_match_step.match_1.eq_2 by_reflexivity
port_private_declaration Std.IterM.toArray_eq_match_step.match_1.eq_3 by_reflexivity
port_private_declaration Std.IterM.toArray_eq_match_step.match_1.splitter keeping_private_names
port_private_declaration Std.Iterators.Types.Append.instIterator.match_1.eq_1 by_reflexivity
port_private_declaration Std.Iterators.Types.Append.instIterator.match_1.eq_2 by_reflexivity
port_private_declaration Std.Iterators.Types.Append.instIterator.match_1.eq_3 by_reflexivity
port_private_declaration Std.Iterators.Types.Append.instIterator.match_1.splitter keeping_private_names
port_proof Std.IterM.Intermediate.appendSnd.eq_1 by_reflexivity
port_proof Std.IterM.append.eq_1 by_reflexivity
port_proof Std.IterM.Intermediate.step_appendSnd by_reflexivity
port_proof Std.IterM.step_append by_reflexivity

/- Open at the pinned types. The following dependencies remain in the collection and loop proofs.
Std.IterM.toList_appendSnd    Std.IterM.toList_eq_match_step
Std.IterM.toListRev_append    Std.IterM.toListRev_eq
Std.IterM.toList_append    Std.IterM.toList_eq_match_step
Std.IterM.toArray_append    Std.IterM.toList_append
-/

port_defeq_tags
