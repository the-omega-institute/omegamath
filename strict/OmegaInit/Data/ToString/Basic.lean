/-
Copyright (c) 2020 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Leonardo de Moura
-/
module
prelude
public import OmegaInit.Prelude
public import OmegaInit.Data.Repr

port_native_records ToString
port_definition instToStringNat with_native_code

port_definition instToStringString with_native_code with_pinned_visibility

attribute [instance] Omega.instToStringString
attribute [instance] Omega.instToStringNat

port_definition instToStringFormat with_native_code with_pinned_visibility
attribute [instance] Omega.instToStringFormat
