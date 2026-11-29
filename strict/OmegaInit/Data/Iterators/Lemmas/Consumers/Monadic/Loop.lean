/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Iterators.Consumers.Monadic.Loop
import all OmegaInit.Data.Iterators.Consumers.Monadic.Loop
public import OmegaInit.Data.Iterators.Consumers.Monadic.Collect
public import OmegaInit.Data.List.Control
import OmegaInit.Data.Array.Lemmas
import OmegaInit.Data.Bool
import OmegaInit.Data.Iterators.Lemmas.Consumers.Monadic.Collect
import OmegaInit.Data.Iterators.Lemmas.Monadic.Basic
import OmegaInit.Omega
import OmegaInit.Control.Lawful.Basic

port_definition Std.IterM.findSomeM?_eq_match_step.match_1 with_native_code with_pinned_visibility
port_definition Std.IterM.forIn'_eq_match_step.match_1 with_native_code with_pinned_visibility
port_definition Std.IterM.length_eq_match_step.match_1 with_native_code with_pinned_visibility
port_definition Std.IterM.DefaultConsumers.forIn'_eq_match_step.match_1 with_native_code with_pinned_visibility
port_definition Std.IterM.DefaultConsumers.forIn'_eq_match_step.match_3 with_native_code with_pinned_visibility
port_proof Std.IterM.DefaultConsumers.forIn'.wf.congr_simp by_constructive_rules
port_proof Std.IterM.DefaultConsumers.forIn'.wf._unary.induct_unfolding by_constructive_rules with_pinned_visibility
port_proof Std.IterM.DefaultConsumers.forIn'.wf.induct_unfolding by_constructive_rules with_pinned_visibility
port_proof Std.IterM.foldM_eq_forIn by_constructive_rules
port_proof Std.IterM.fold_eq_forIn by_constructive_rules
port_proof Std.IterM.drain_eq_fold by_constructive_rules
port_alternative_proof Std.IterM.drain_eq_foldM from OmegaChecks.InitPort.Alternatives.IteratorFilter by_constructive_rules
port_proof Std.IterM.drain_eq_forIn by_constructive_rules
port_proof Std.IterM.length_eq_fold by_constructive_rules
port_definition Std.IterM.count_eq_fold with_native_code with_pinned_visibility
port_proof Std.IterM.length_eq_forIn by_constructive_rules
port_definition Std.IterM.count_eq_forIn with_native_code with_pinned_visibility
port_proof Std.IterM.findSome?_eq_findSomeM? by_constructive_rules
port_proof Std.IterM.findM?_eq_findSomeM? by_constructive_rules
port_proof Std.IterM.find?_eq_findM? by_constructive_rules

/- WellFounded.extrinsicFix₃.congr_simp
The original endpoints use WellFounded.extrinsicFix₃. Its type yields Classical.choice by
choiceFromFix₃. -/

/- Std.IterM.DefaultConsumers.forIn'.eq_1
The equation contains the unrestricted WellFounded.extrinsicFix₃ before applying any termination
premise. The operator supplies Classical.choice. -/

/- The following generated-product statements await these dependencies in the strict source.
Omega.Std.LawfulIteratorLoop:
Std.IterM.forM_eq_forIn
Std.IterM.forIn_pure_yield_eq_fold
Std.IterM.anyM_eq_forIn
Std.IterM.any_eq_anyM
Std.IterM.anyM_pure
Std.IterM.allM_eq_forIn
Std.IterM.all_eq_allM
Std.IterM.allM_pure
Std.IterM.findSomeM?_pure
Std.IterM.findM?_pure
-/
