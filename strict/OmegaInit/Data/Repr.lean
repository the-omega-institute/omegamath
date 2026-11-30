/-
Copyright (c) 2016 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Leonardo de Moura
-/
module
prelude
public import OmegaInit.Prelude
public import OmegaInit.Data.Format.Basic
import all OmegaInit.Data.Nat.Bitwise.Basic
import all OmegaInit.Data.Nat.Div.Basic
import all OmegaInit.Prelude
import OmegaInit.Data.Char.Basic
import OmegaInit.Data.String.Bootstrap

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

port_definition repr with_native_code with_pinned_visibility
port_native_records ReprAtom
port_definition instReprAtomInt with_pinned_visibility
port_private_declaration List.repr._sparseCasesOn_1 keeping_private_names
port_private_declaration List.repr.match_1 keeping_private_names
port_definition List.repr with_native_code keeping_private_names with_pinned_visibility
port_definition instReprList with_native_code keeping_private_names with_pinned_visibility
port_definition List.repr' with_native_code keeping_private_names with_pinned_visibility
port_definition instReprListOfReprAtom with_native_code with_pinned_visibility

port_definition Option.repr with_native_code with_pinned_visibility
port_definition instReprOption with_native_code with_pinned_visibility

port_definition hexDigitRepr with_native_code keeping_private_names with_pinned_visibility
port_private_declaration Char.quoteCore.smallCharToHex by_constructive_rules keeping_private_names
port_definition Char.quoteCore with_native_code keeping_private_names with_pinned_visibility
port_definition String.quote with_native_code keeping_private_names with_pinned_visibility
port_definition instReprString with_native_code keeping_private_names with_pinned_visibility

port_definition instReprRaw with_native_code keeping_private_names with_pinned_visibility
attribute [instance] Omega.instReprRaw

attribute [instance] Omega.instReprOption
attribute [instance] Omega.instReprNat
attribute [instance] Omega.instReprString
attribute [instance] Omega.instReprList
attribute [instance] Omega.instReprListOfReprAtom
attribute [instance] Omega.instReprAtomInt
