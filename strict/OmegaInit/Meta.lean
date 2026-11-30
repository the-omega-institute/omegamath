/-
Copyright (c) 2019 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura and Sebastian Ullrich

Additional goodies for writing macros
-/
module
prelude
public import OmegaInit.Meta.Defs
public meta import OmegaInit.Meta.Defs
public meta import OmegaInit.Syntax
public meta import OmegaInit.Tactics

port_definition Lean.termEval_prec_ with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.termEval_prio_ with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.Parser.Tactic.tacticErw___ with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.Parser.Tactic.simpAllKind with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.Parser.Tactic.dsimpKind with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.Parser.Tactic.declareSimpLikeTactic with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.Parser.Tactic.simpAutoUnfold with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.Parser.Tactic.simpArith with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.Parser.Tactic.simpArithBang with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.Parser.Tactic.simpAllAutoUnfold with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.Parser.Tactic.simpAllArith with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.Parser.Tactic.simpAllArithBang with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.Parser.Tactic.dsimpAutoUnfold with_meta_code keeping_private_names with_pinned_visibility

port_meta_syntax

/- Open strict declarations from Init.Meta. The precedence and priority evaluators and
their addition and subtraction macros require the translated syntax reader. The erw,
constructor!, and declare_simp_like_tactic expanders require translated configuration and
quotation helpers. The three hygienic expandSimp declarations are installed in the
physical macro table for simp!, simp_all!, and dsimp!; their Omega-typed declarations
require those same configuration helpers. -/
