/-
Copyright (c) 2020 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Leonardo de Moura
-/
module
prelude
public meta import OmegaInit.Meta
public import OmegaInit.Notation

port_definition Std.«termF!_» with_meta_code with_pinned_visibility
attribute [term_parser] _root_.Std.«termF!_»
attribute [macro Std.«termF!_»] OmegaChecks.InitCompiler.HostedInterpolation.expandFormat

/- The strict source uses the physical parser dispatcher for
Std._aux_Init_Data_Format_Macro___macroRules_Std_termF!__1. Its separate
Omega-typed macro constant requires the translated interpolated-string expander. -/
