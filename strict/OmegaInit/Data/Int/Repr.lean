/-
Copyright (c) 2016 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Leonardo de Moura
-/
module
prelude
public import OmegaInit.Data.Repr
public import OmegaInit.Data.String.Defs

port_private_declaration Int.repr.match_1 keeping_private_names
port_definition Int.repr with_native_code keeping_private_names with_pinned_visibility
port_definition Int.instRepr with_native_code keeping_private_names with_pinned_visibility
attribute [instance] Omega.Int.instRepr
