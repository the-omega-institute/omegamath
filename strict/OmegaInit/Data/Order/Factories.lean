/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module

prelude
public import OmegaInit.Data.Order.Classes
public import OmegaInit.Tactics
import OmegaInit.PropLemmas

port_definition Min.leftLeaningOfLE with_native_code with_pinned_visibility
port_definition Max.leftLeaningOfLE with_native_code with_pinned_visibility
port_definition Std.IsPreorder.of_le._auto_1
port_definition Std.IsPreorder.of_le._auto_3
port_proof Std.IsPreorder.of_le by_constructive_casts
port_definition Std.IsLinearPreorder.of_le._auto_1
port_definition Std.IsLinearPreorder.of_le._auto_3
port_alternative_proof Std.IsLinearPreorder.of_le from OmegaChecks.InitPort.Alternatives.OrderPackages
port_definition Std.IsPartialOrder.of_le._auto_1
port_definition Std.IsPartialOrder.of_le._auto_3
port_definition Std.IsPartialOrder.of_le._auto_5
port_proof Std.IsPartialOrder.of_le by_constructive_casts
port_definition Std.IsLinearOrder.of_le._auto_1
port_definition Std.IsLinearOrder.of_le._auto_3
port_definition Std.IsLinearOrder.of_le._auto_5
port_proof Std.IsLinearOrder.of_le by_constructive_casts
port_proof Std.LawfulOrderLT.of_le by_constructive_casts
port_alternative_proof Std.LawfulOrderBEq.of_le from OmegaChecks.InitPort.Alternatives.OrderPackages
port_proof Std.LawfulOrderInf.of_le by_constructive_casts
port_definition Std.LawfulOrderMin.of_le_min_iff._auto_1
port_definition Std.LawfulOrderMin.of_le_min_iff._auto_3
port_proof Std.LawfulOrderMin.of_le_min_iff by_constructive_casts
port_definition Std.LawfulOrderMin.of_min_le._auto_1
port_proof Std.LawfulOrderMin.of_min_le by_constructive_casts
port_proof Std.LawfulOrderSup.of_le by_constructive_casts
port_definition Std.LawfulOrderMax.of_max_le_iff._auto_1
port_definition Std.LawfulOrderMax.of_max_le_iff._auto_3
port_proof Std.LawfulOrderMax.of_max_le_iff by_constructive_casts
port_definition Std.LawfulOrderMax.of_le_max._auto_1
port_proof Std.LawfulOrderMax.of_le_max by_constructive_casts
port_definition LE.ofLT with_native_code with_pinned_visibility
attribute [inline] Omega.Min.leftLeaningOfLE Omega.Max.leftLeaningOfLE Omega.LE.ofLT
port_proof LE.ofLT.eq_1 by_constructive_casts
port_alternative_proof Std.LawfulOrderInf.of_lt from OmegaChecks.InitPort.Alternatives.OrderPackages
port_proof Std.LawfulOrderMin.of_lt by_constructive_casts
port_alternative_proof Std.LawfulOrderSup.of_lt from OmegaChecks.InitPort.Alternatives.OrderPackages
port_proof Std.LawfulOrderMax.of_lt by_constructive_casts

/- Open original types. Std.IsLinearPreorder.of_lt and Std.IsLinearOrder.of_lt are
each equivalent to weak excluded middle. Std.LawfulOrderLT.of_lt is equivalent
to excluded middle. AbstractOrder.linearPreorderOfLTIff, linearOrderOfLTIff
and lawfulOrderLTOfLTIff verify both directions at every carrier universe.
The necessity proofs use strict comparisons on two lifted Boolean values. -/
