/-
Copyright (c) 2019 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
public import OmegaInit.Prelude
public import OmegaInit.Data.ToString.Basic
import OmegaInit.Data.Repr
import OmegaInit.Data.String.Bootstrap

port_definition mkPanicMessageWithDecl with_native_code
port_definition panicWithPosWithDecl with_native_code
attribute [never_extract] Omega.panicWithPosWithDecl

port_sharing_operation ptrAddrUnsafe

port_definition dbgSleep with_native_code keeping_private_names with_pinned_visibility
