/-
Copyright (c) 2025 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import OmegaInit.Tactics

port_native_records Lean.Try.Config
port_definition Lean.Try.Config.ctorIdx
port_definition Lean.Try.Config.noConfusionType
port_definition Lean.Try.Config.noConfusion
port_definition Lean.Try.Config.mk.noConfusion
port_definition Lean.Try.instInhabitedConfig.default with_native_code
port_definition Lean.Try.instInhabitedConfig with_native_code
attribute [instance] Omega.Lean.Try.instInhabitedConfig

port_definition Lean.Try.Marker with_native_code
attribute [inline] Omega.Lean.Try.Marker

port_definition Lean.Parser.Tactic.tryTrace with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.Parser.Tactic.tryTraceWith with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.Parser.Tactic.attemptAll with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.Parser.Tactic.attemptAllPar with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.Parser.Tactic.firstPar with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.Parser.Tactic.tryResult with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.Parser.Command.registerTryTactic with_meta_code keeping_private_names with_pinned_visibility
port_definition «tactic∎» with_meta_code keeping_private_names with_pinned_visibility
port_definition «term∎» with_meta_code keeping_private_names with_pinned_visibility
port_definition «_aux_Init_Try___macroRules_tactic∎_1» with_meta_code keeping_private_names with_pinned_visibility
port_definition «_aux_Init_Try___macroRules_term∎_1» with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.Try.markerUnexpander with_meta_code keeping_private_names with_pinned_visibility

port_try_syntax
