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
