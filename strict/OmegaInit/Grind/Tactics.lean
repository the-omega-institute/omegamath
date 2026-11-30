/-
Copyright (c) 2024 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
public import OmegaInit.Core
public import OmegaInit.Grind.Interactive

port_definition Lean.Parser.Tactic.sym with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.Parser.Tactic.grind_order with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.Parser.Tactic.grindTrace with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.Parser.Tactic.cutsat with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.Parser.Tactic.grobner with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.Parser.Tactic.lia with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.Parser.Tactic.grind with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.Parser.Tactic.grind_linarith with_meta_code keeping_private_names with_pinned_visibility

port_grind_grammar

/- Bare standalone grind searches local hypotheses and the constructive rules
for equality. The pinned solver's normalization requires eq_false, whose
kernel proof uses propext. Its full E-matching search, arithmetic solvers and
interactive scripts remain open in the standalone environment. -/
