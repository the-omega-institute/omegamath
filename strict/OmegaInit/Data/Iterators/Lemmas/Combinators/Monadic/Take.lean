/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module

prelude
public import OmegaInit.Data.Iterators.Combinators.Monadic.Take
public import OmegaInit.Data.Iterators.Consumers.Monadic.Collect
import all OmegaInit.Data.Iterators.Combinators.Monadic.Take
import all OmegaInit.Data.Iterators.Basic
import OmegaInit.Data.Iterators.Lemmas.Consumers.Monadic.Collect
import OmegaInit.Data.Nat.Lemmas

port_proof Std.Iterators.Types.Take.isPlausibleStep_take_yield by_constructive_casts
port_proof Std.Iterators.Types.Take.isPlausibleStep_take_skip by_constructive_casts
port_definition Std.IterM.step_take.match_1 with_native_code with_pinned_visibility
port_definition Std.IterM.step_take.match_3 with_native_code with_pinned_visibility
port_proof Std.IterM.toTake.eq_1 by_reflexivity
port_proof Std.IterM.toTake.congr_simp by_constructive_rules
port_alternative_proof Std.IterM.step_take from OmegaChecks.InitPort.Alternatives.Collect.Steps
port_proof Std.IterM.step_toTake by_reflexivity

port_private_declaration Std.Iterators.Types.Take.instIterator.match_1.eq_1 by_reflexivity
port_private_declaration Std.Iterators.Types.Take.instIterator.match_1.eq_2 by_reflexivity
port_private_declaration Std.Iterators.Types.Take.instIterator.match_1.eq_3 by_reflexivity
port_private_declaration Std.Iterators.Types.Take.instIterator.match_1.splitter keeping_private_names
port_private_declaration Std.IterM.step_take.match_1.eq_1 by_reflexivity
port_private_declaration Std.IterM.step_take.match_1.eq_2 by_reflexivity
port_private_declaration Std.IterM.step_take.match_1.eq_3 by_reflexivity
port_private_declaration Std.IterM.step_take.match_1.splitter keeping_private_names
port_private_declaration Std.IterM.step_take.match_3.eq_1 by_reflexivity
port_private_declaration Std.IterM.step_take.match_3.eq_2 by_reflexivity
port_private_declaration Std.IterM.step_take.match_3.splitter keeping_private_names
port_private_declaration Std.IterM.toArray_eq_match_step.match_1.eq_1 by_reflexivity
port_private_declaration Std.IterM.toArray_eq_match_step.match_1.eq_2 by_reflexivity
port_private_declaration Std.IterM.toArray_eq_match_step.match_1.eq_3 by_reflexivity
port_private_declaration Std.IterM.toArray_eq_match_step.match_1.splitter keeping_private_names

/- The pinned Std.IterM.toList_take_zero and Std.IterM.toList_toTake use the
unrestricted Std.IterM.toList. Collection at zero has a finite-iterator proof
in OmegaChecks.InitPort.Alternatives.Collect. The second equality for an
arbitrary lawful monad remains open. -/

port_defeq_tags
