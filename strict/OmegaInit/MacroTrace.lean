/-
Copyright (c) 2020 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura

Extra notation that depends on Init/Meta
-/

module

prelude
public meta import OmegaInit.Meta
public import OmegaInit.Notation
import OmegaInit.Data.ToString.Macro

port_definition Lean.«termMacro.trace[_]_» with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.«_aux_Init_MacroTrace___macroRules_Lean_termMacro.trace[_]__1» with_meta_code keeping_private_names with_pinned_visibility

port_macro_trace_syntax
