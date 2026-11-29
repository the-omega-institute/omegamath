/-
Copyright (c) 2016 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Leonardo de Moura
-/
module
prelude
public import OmegaInit.Prelude
public import OmegaInit.Data.Format.Basic
import OmegaInit.Data.Nat.Div.Basic

port_definition Nat.digitChar
port_private_declaration Nat.toDigitsCore.match_1
port_definition Nat.toDigitsCore._f
port_definition Nat.toDigitsCore
port_structural_code Nat.toDigitsCore on_arg 2
port_definition Nat.toDigits with_native_code
port_definition Nat.repr with_native_code

namespace Nat
export _root_.Omega.Nat (digitChar repr toDigits toDigitsCore)
end Nat

port_native_records Repr
namespace Omega
export Repr (reprPrec)
end Omega

port_definition Repr.addAppParen with_native_code
port_definition reprArg with_native_code

port_definition instReprNat with_native_code with_pinned_visibility
attribute [instance] Omega.instReprNat
