/-
Copyright (c) 2025 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
public import OmegaInit.Tactics

port_definition Lean.Grind.grindLintSkip with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.Grind.grindLintMute with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.Grind.grindLintInspect with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.Grind.grindLintCheck with_meta_code keeping_private_names with_pinned_visibility

port_grind_grammar
