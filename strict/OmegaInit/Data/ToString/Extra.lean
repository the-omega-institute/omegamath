/-
Copyright (c) 2020 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Leonardo de Moura
-/
module

prelude
public import OmegaInit.Data.String.Defs
public import OmegaInit.Data.Int.Repr
import OmegaInit.Data.ToString.Basic
import OmegaInit.Data.ByteArray.Basic
import all OmegaInit.Data.Nat.Bitwise.Lemmas
import all OmegaInit.Data.Nat.Bitwise.Basic

port_private_declaration List.toString._sparseCasesOn_1 by_sparse_cases
port_private_declaration List.toString.match_1 keeping_private_names
port_definition List.toString with_native_code keeping_private_names with_pinned_visibility
port_definition instToStringList with_native_code keeping_private_names with_pinned_visibility
port_definition instToStringInt with_native_code keeping_private_names with_pinned_visibility
port_definition instToStringArray with_native_code keeping_private_names with_pinned_visibility
port_definition instToStringByteArray with_native_code keeping_private_names with_pinned_visibility

attribute [instance] Omega.instToStringList
attribute [instance] Omega.instToStringArray
attribute [instance] Omega.instToStringByteArray
attribute [instance] Omega.instToStringInt
