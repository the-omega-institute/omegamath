/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Iterators.Consumers.Monadic.Collect
import all OmegaInit.Data.Iterators.Consumers.Monadic.Collect
public import OmegaInit.Control.Lawful
import OmegaInit.Data.Array.Bootstrap
import OmegaInit.Data.Array.Lemmas
import OmegaInit.Data.Iterators.Lemmas.Monadic.Basic
import OmegaInit.WFExtrinsicFix
import OmegaInit.Control.Lawful.Basic

port_proof Std.IterM.finitelyManySteps.congr_simp by_constructive_rules
port_definition Std.IterM.toArray_eq_match_step.match_1 with_native_code with_pinned_visibility
port_proof Std.IterM.Total.toArray.congr_simp by_constructive_rules
port_proof Std.IterM.Total.toListRev.congr_simp by_constructive_rules

/- WellFounded.extrinsicFix₂.congr_simp
The original endpoints use WellFounded.extrinsicFix₂. Its type yields Classical.choice by
choiceFromFix₂. -/

/- Std.IterM.toArray.go.eq_1
Std.IterM.toListRev.go.eq_1
The equation contains the unrestricted WellFounded.extrinsicFix₂ before applying any termination
premise. The operator supplies Classical.choice. -/

port_finite_proof Std.IterM.toList_toArray from OmegaChecks.InitPort.Alternatives.FiniteSlice

port_finite_proof Std.IterM.toArray_toList

port_finite_proof Std.IterM.toArray_ensureTermination
port_finite_proof Std.IterM.toList_ensureTermination
port_finite_proof Std.IterM.toList_toArray_ensureTermination
port_finite_proof Std.IterM.toArray_toList_ensureTermination
port_finite_proof Std.IterM.toListRev_ensureTermination_eq_toListRev

port_private_finite_proof Std.IterM.toArray.go.match_1.eq_1
port_private_declaration Std.IterM.toListRev.match_1.splitter by_constructive_rules keeping_private_names exposing_definition
port_private_finite_proof Std.IterM.toArray.go.match_1.eq_2
port_private_declaration Std.IterM.toArray.go_eq.match_1.splitter by_constructive_rules keeping_private_names
port_private_finite_proof Std.IterM.toArray_eq_match_step.match_1.eq_2
port_private_declaration Std.IterM.toArray_eq_match_step.match_1.splitter by_constructive_rules keeping_private_names exposing_definition
port_private_finite_proof Std.IterM.toArray.go.match_1.eq_3
port_private_finite_proof Std.IterM.toList_eq_match_step._simp_1_1
port_private_finite_proof Std.IterM.toArray_eq_match_step.match_1.eq_3
port_private_finite_proof Std.IterM.toListRev.match_1.eq_3
port_private_finite_proof Std.IterM.toArray_eq_match_step.match_1.eq_1
port_private_finite_proof Std.IterM.toListRev.match_1.eq_2
port_private_finite_proof Std.IterM.toListRev.match_1.eq_1
port_private_declaration Std.IterM.toArray.go.match_1.splitter by_constructive_rules keeping_private_names exposing_definition

port_direct_simp_rules

/- Remaining declarations grouped by the first missing strict dependency.

Std.IterM.reverse_toListRev
  Std.IterM.reverse_toListRev_ensureTermination
  _private.Init.Data.Iterators.Lemmas.Consumers.Monadic.Collect.0.Std.IterM.toListRev_ensureTermination._simp_1_1
  _private.Init.Data.Iterators.Lemmas.Consumers.Monadic.Collect.0.Std.IterM.toListRev_eq._simp_1_1

Std.IterM.toArray
  Std.IterM.toArray.eq_1

Std.IterM.toArray.go
  Std.IterM.toArray.go.eq_1
  Std.IterM.toArray_eq_match_step
  _private.Init.Data.Iterators.Lemmas.Consumers.Monadic.Collect.0.Std.IterM.toArray.go.aux₁
  _private.Init.Data.Iterators.Lemmas.Consumers.Monadic.Collect.0.Std.IterM.toArray.go.aux₂
  _private.Init.Data.Iterators.Lemmas.Consumers.Monadic.Collect.0.Std.IterM.toArray.go_eq

Std.IterM.toArray_eq_match_step
  Std.IterM.toArray_ensureTermination_eq_match_step

Std.IterM.toList
  Std.IterM.toList.eq_1

Std.IterM.toListRev
  Std.IterM.toListRev.eq_1

Std.IterM.toListRev.go
  Std.IterM.toListRev.go.eq_1
  Std.IterM.toListRev_eq_match_step
  _private.Init.Data.Iterators.Lemmas.Consumers.Monadic.Collect.0.Std.IterM.toListRev.go.aux₁
  _private.Init.Data.Iterators.Lemmas.Consumers.Monadic.Collect.0.Std.IterM.toListRev.go.aux₂
  _private.Init.Data.Iterators.Lemmas.Consumers.Monadic.Collect.0.Std.IterM.toListRev.go_eq

Std.IterM.toListRev_eq_match_step
  Std.IterM.reverse_toListRev
  Std.IterM.toListRev_ensureTermination_eq_match_step

Std.IterM.toList_eq_match_step
  Std.IterM.toList_ensureTermination_eq_match_step

WellFounded.extrinsicFix₂
  WellFounded.extrinsicFix₂.congr_simp

_private.Init.Data.Iterators.Lemmas.Consumers.Monadic.Collect.0.Std.IterM.toArray.go_eq.match_1
  _private.Init.Data.Iterators.Lemmas.Consumers.Monadic.Collect.0.Std.IterM.toArray.go_eq.match_1.eq_1
  _private.Init.Data.Iterators.Lemmas.Consumers.Monadic.Collect.0.Std.IterM.toArray.go_eq.match_1.eq_2
  _private.Init.Data.Iterators.Lemmas.Consumers.Monadic.Collect.0.Std.IterM.toArray.go_eq.match_1.eq_3

_private.Init.Data.Iterators.Lemmas.Consumers.Monadic.Collect.0.Std.IterM.toListRev_ensureTermination._simp_1_1
  Std.IterM.toListRev_ensureTermination

_private.Init.Data.Iterators.Lemmas.Consumers.Monadic.Collect.0.Std.IterM.toListRev_eq._simp_1_1
  Std.IterM.toListRev_eq

funext
  Std.IterM.toList_eq_match_step

the unrestricted well-founded fixed point
  _private.Init.Data.Iterators.Lemmas.Consumers.Monadic.Collect.0.Std.IterM.toArray.go_eq.match_1
-/
