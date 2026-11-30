/-
Copyright (c) 2020 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Leonardo de Moura
-/
module
prelude
public meta import OmegaInit.Tactics
public import OmegaInit.Data.ToString.Basic
public import OmegaInit.Data.String.Defs

port_definition «termS!_» with_meta_code with_pinned_visibility
attribute [term_parser] _root_.«termS!_»
attribute [macro «termS!_»] OmegaChecks.InitCompiler.HostedInterpolation.expand
