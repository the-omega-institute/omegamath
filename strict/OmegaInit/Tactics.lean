/-
Copyright (c) 2022 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Mario Carneiro
-/
module
prelude
public import OmegaInit.Prelude

port_definition autoParam

/- Omega.autoParam accepts Omega.Lean.Syntax. Lean recognizes the root autoParam and
Lean.Syntax names when it runs an omitted binder's tactic. -/
port_frontend_syntax
