/-
Copyright (c) 2024 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public meta import OmegaInit.Meta
public import OmegaInit.Tactics
import OmegaInit.Meta.Defs
import OmegaInit.Data.Nat.Bitwise.Lemmas

port_definition Lean.Parser.«command_Grind_propagator___(_):=_» with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.Parser.grindPropagatorBuiltinAttr with_meta_code keeping_private_names with_pinned_visibility
port_private_declaration Lean.Parser.«_aux_Init_Grind_Propagator___macroRules_Lean_Parser_command_Builtin_grind_propagator____:=__1»._sparseCasesOn_1 by_sparse_cases keeping_private_names
port_private_declaration Lean.Parser.«_aux_Init_Grind_Propagator___macroRules_Lean_Parser_command_Builtin_grind_propagator____:=__1».match_1 keeping_private_names
port_definition Lean.Parser.«_aux_Init_Grind_Propagator___macroRules_Lean_Parser_command_Builtin_grind_propagator____:=__1» with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.Parser.«command_Builtin_grind_propagator____:=_» with_meta_code keeping_private_names with_pinned_visibility

port_grind_grammar

/- The pinned Init declares the user-defined grind_propagator command syntax.
Its implementation is open in the upstream module. -/
