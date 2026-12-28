/-
Copyright (c) 2020 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Mario Carneiro
-/
module
prelude
public import OmegaInit.Prelude
import OmegaInit.Data.Array.Set

port_private_declaration Lean.Syntax.setArgs.match_1
port_definition Lean.Syntax.setArgs with_native_code with_pinned_visibility
port_definition Lean.Syntax.setArg with_native_code with_pinned_visibility
