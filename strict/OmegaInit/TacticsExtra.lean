/-
Copyright (c) 2024 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Mario Carneiro
-/
module

prelude
public meta import OmegaInit.Notation
public meta import OmegaInit.Prelude
public meta import OmegaInit.Meta.Defs
public meta import OmegaInit.Tactics
import OmegaInit.Data.Array.Basic

port_definition Lean.Parser.Tactic.tacticApply_mod_cast_ with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.Parser.Tactic.tacticExact_mod_cast_ with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.Parser.Tactic.tacticIterate____ with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.Parser.Tactic.tacticRw_mod_cast___ with_meta_code keeping_private_names with_pinned_visibility

port_extra_tactic_syntax

/- Conditional tactics use the strict decision procedure for their condition.
The pinned Classical fallback for arbitrary propositions requires a classical decision.
An incomplete branch is rejected when the pinned editor expansion would synthesize a placeholder.
Lean.Parser.Tactic._aux_Init_TacticsExtra___macroRules_Lean_Parser_Tactic_tacDepIfThenElse_1
Lean.Parser.Tactic._aux_Init_TacticsExtra___macroRules_Lean_Parser_Tactic_tacIfThenElse_1 -/
