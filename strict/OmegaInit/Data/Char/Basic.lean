/-
Copyright (c) 2016 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Leonardo de Moura
-/
module
prelude
public import OmegaInit.Data.UInt.BasicAux
import OmegaInit.Data.Nat.Div.Basic

port_definition isValidChar
port_definition Char.lt
port_definition Char.le
port_definition Char.instLT with_native_code
attribute [instance] Omega.Char.instLT
port_definition Char.instLE with_native_code
attribute [instance] Omega.Char.instLE
port_definition Char.instDecidableLt with_native_code
attribute [instance] Omega.Char.instDecidableLt
port_definition Char.instDecidableLe with_native_code
attribute [instance] Omega.Char.instDecidableLe
port_definition Char.isValidCharNat
port_private_declaration Char.isValidUInt32.match_1_1
port_proof Char.isValidUInt32 by_constructive_casts
port_private_declaration Char.isValidChar_of_isValidCharNat.match_1_1
port_proof Char.isValidChar_of_isValidCharNat by_constructive_casts
port_proof Char.isValidChar_zero by_constructive_casts
port_definition Char.toNat with_native_code
port_definition Char.toUInt8 with_native_code
port_proof Char.ofUInt8._proof_1 by_constructive_casts
port_proof Char.ofUInt8._proof_2 by_constructive_casts
port_definition Char.ofUInt8 with_native_code
port_definition Char.instInhabited with_native_code
attribute [instance] Omega.Char.instInhabited
port_definition Char.isWhitespace with_native_code
port_definition Char.isUpper with_native_code
port_definition Char.isLower with_native_code
port_definition Char.isAlpha with_native_code
port_definition Char.isDigit with_native_code
port_definition Char.isHexDigit with_native_code
port_definition Char.isAlphanum with_native_code
port_proof Char.toLower._proof_1 by_constructive_casts
port_definition Char.toLower with_native_code
port_proof Char.toUpper._proof_1 by_constructive_casts
port_definition Char.toUpper with_native_code
