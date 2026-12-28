/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Iterators.Basic

port_inductive Std.IterM.IsPlausibleNthOutputStep
port_inductive Std.IterM.IsPlausibleNthOutputStep.below
port_proof Std.IterM.IsPlausibleNthOutputStep.brecOn
port_alternative_proof Std.IterM.not_isPlausibleNthOutputStep_yield from OmegaChecks.InitPort.Alternatives.IteratorSlice
port_native_records Std.IteratorAccess
port_definition Std.IteratorAccess.noConfusionType with_pinned_visibility
port_definition Std.IteratorAccess.noConfusion with_pinned_visibility
port_definition Std.IteratorAccess.mk.noConfusion with_pinned_visibility
port_definition Std.IterM.nextAtIdx? with_native_code with_pinned_visibility
port_definition Std.IterM.atIdx? with_native_code with_pinned_visibility
port_definition Std.IteratorAccess.ctorIdx with_native_code with_pinned_visibility

attribute [always_inline, inline] Omega.Std.IterM.nextAtIdx? Omega.Std.IterM.atIdx?

port_private_declaration Std.IterM.atIdx?.match_1 by_constructive_rules keeping_private_names with_native_code
