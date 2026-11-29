/-
Copyright (c) 2016 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Leonardo de Moura, Mario Carneiro
-/
module
prelude
public import OmegaInit.Data.String.PosRaw
import OmegaInit.Data.ByteArray.Lemmas

port_proof List.utf8Encode_append by_constructive_casts
port_proof ByteArray.IsValidUTF8.append by_constructive_casts
port_definition String.fromUTF8 with_native_code with_pinned_visibility
port_definition String.toUTF8 with_native_code with_pinned_visibility
port_proof String.toUTF8_eq_toByteArray by_reflexivity
port_proof String.append._proof_1 by_constructive_casts
port_definition String.append with_native_code with_pinned_visibility
port_definition instAppendString with_native_code with_pinned_visibility
attribute [instance] Omega.instAppendString
port_proof String.toByteArray_append by_reflexivity
attribute [simp] Omega.List.utf8Encode_append Omega.String.toUTF8_eq_toByteArray Omega.String.toByteArray_append
