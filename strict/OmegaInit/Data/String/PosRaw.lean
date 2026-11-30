/-
Copyright (c) 2016 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Leonardo de Moura, Mario Carneiro
-/
module
prelude
public import OmegaInit.Data.String.Bootstrap
public import OmegaInit.Data.ByteArray.Basic
public import OmegaInit.Data.Nat.Basic
import OmegaInit.Data.Nat.Lemmas

port_definition String.instHSubRaw with_native_code
attribute [instance] Omega.String.instHSubRaw
port_definition String.instHSubRawChar with_native_code
attribute [instance] Omega.String.instHSubRawChar
port_definition String.Pos.Internal.subImpl with_native_code
port_definition String.instHAddRawChar with_native_code
attribute [instance] Omega.String.instHAddRawChar
port_definition String.instHAddCharRaw with_native_code
attribute [instance] Omega.String.instHAddCharRaw
port_definition String.instHAddRaw with_native_code
attribute [instance] Omega.String.instHAddRaw
port_definition String.instHAddRaw_1 with_native_code
attribute [instance] Omega.String.instHAddRaw_1
port_definition String.instLERaw with_native_code
attribute [instance] Omega.String.instLERaw
port_definition String.instLTRaw with_native_code
attribute [instance] Omega.String.instLTRaw
port_proof String.instDecidableLeRaw._proof_1
port_definition String.instDecidableLeRaw with_native_code
attribute [instance] Omega.String.instDecidableLeRaw
port_proof String.instDecidableLtRaw._proof_1
port_definition String.instDecidableLtRaw with_native_code
attribute [instance] Omega.String.instDecidableLtRaw
port_definition String.Pos.Raw.byteDistance with_native_code
port_definition String.Pos.Raw.offsetBy with_native_code
port_definition String.Pos.Raw.unoffsetBy with_native_code
port_definition String.Pos.Raw.increaseBy with_native_code
port_definition String.Pos.Raw.decreaseBy with_native_code
port_definition String.Pos.Raw.inc with_native_code
port_definition String.Pos.Raw.dec with_native_code
port_definition String.Pos.Raw.min with_native_code
port_definition String.Pos.Raw.Internal.minImpl with_native_code

port_proof String.Pos.Raw.byteIdx_sub_char by_reflexivity
port_proof String.Pos.Raw.byteIdx_sub_string by_reflexivity
port_proof String.Pos.Raw.byteIdx_add_string by_reflexivity
port_proof String.Pos.Raw.byteIdx_string_add by_reflexivity
port_proof String.Pos.Raw.byteIdx_add_char by_reflexivity
port_proof String.Pos.Raw.byteIdx_char_add by_reflexivity
port_proof String.Pos.Raw.byteDistance_eq by_reflexivity
port_proof String.Pos.Raw.byteIdx_offsetBy by_reflexivity
port_proof String.Pos.Raw.byteIdx_unoffsetBy by_reflexivity
port_proof String.Pos.Raw.byteIdx_increaseBy by_reflexivity
port_proof String.Pos.Raw.byteIdx_decreaseBy by_reflexivity
port_proof String.Pos.Raw.byteIdx_inc by_reflexivity
port_proof String.Pos.Raw.byteIdx_dec by_reflexivity
port_proof String.Pos.Raw.mk_byteIdx by_reflexivity
port_proof String.Pos.Raw.byteIdx_mk by_reflexivity
port_proof String.Pos.Raw.add_byteIdx by_reflexivity
port_proof String.Pos.Raw.add_eq by_reflexivity
port_proof String.Pos.Raw.sub_byteIdx by_reflexivity
port_proof String.Pos.Raw.addChar_byteIdx by_reflexivity
port_proof String.Pos.Raw.add_char_eq by_reflexivity
port_proof String.Pos.Raw.addChar_eq by_reflexivity
port_proof String.Pos.Raw.addString_eq by_reflexivity
port_proof String.Pos.Raw.byteIdx_addString by_reflexivity
port_proof String.Pos.Raw.increaseBy_charUtf8Size by_reflexivity
port_proof String.Pos.Raw.mk_le_mk by_reflexivity
port_proof String.Pos.Raw.mk_lt_mk by_reflexivity
port_proof String.Pos.Raw.le_iff by_reflexivity
port_proof String.Pos.Raw.lt_iff by_reflexivity
port_proof String.pos_add_char by_reflexivity
port_proof String.pos_lt_eq by_reflexivity

port_private_declaration String.Pos.Raw.ext.match_1
port_proof String.Pos.Raw.ext by_constructive_casts
port_proof String.Pos.Raw.ext_iff by_constructive_casts
public theorem Omega.String.Pos.Raw.le_refl {p : Omega.String.Pos.Raw} :
    Omega.Nat.le p.byteIdx p.byteIdx := Omega.Nat.le_refl _
port_proof String.Pos.Raw.offsetBy_zero by_constructive_casts
port_proof String.Pos.Raw.byteIdx_zero_add_char by_constructive_casts
port_proof String.Pos.Raw.zero_add_char_eq by_constructive_casts
port_proof String.Pos.Raw.zero_addChar_eq by_constructive_casts
port_proof String.Pos.Raw.unoffsetBy_le_self by_constructive_casts
port_proof String.Pos.Raw.lt_inc_iff by_constructive_casts
port_proof String.Pos.Raw.byteIdx_zero_add_string by_constructive_casts
port_proof String.Pos.Raw.byteIdx_zero_addString by_constructive_casts
port_proof String.Pos.Raw.lt_inc by_constructive_casts
port_proof String.Pos.Raw.inc_le by_constructive_casts
port_proof String.Pos.Raw.eq_zero_iff by_constructive_casts
port_proof String.Pos.Raw.ne_of_lt by_constructive_casts
port_proof String.Pos.Raw.ne_of_gt by_constructive_casts
port_proof String.Pos.Raw.le_trans by_constructive_casts
port_proof String.rawEndPos_empty by_constructive_casts
port_proof String.Pos.Raw.unoffsetBy_lt_unoffsetBy_of_le_of_lt by_constructive_casts
port_proof String.Pos.Raw.add_char_right_comm by_constructive_casts
port_proof String.Pos.Raw.addChar_right_comm by_constructive_casts
public theorem Omega.String.Pos.Raw.inc_unoffsetBy_inc {p q : Omega.String.Pos.Raw} :
    Omega.Eq (p.inc.unoffsetBy q.inc) (p.unoffsetBy q) :=
  Omega.String.Pos.Raw.ext (Omega.Nat.succ_sub_succ p.byteIdx q.byteIdx)
public theorem Omega.String.Pos.Raw.le_dec {p q : Omega.String.Pos.Raw}
    : Omega.Ne q (Omega.String.Pos.Raw.mk 0) →
    Omega.Iff (Omega.Nat.le p.byteIdx q.dec.byteIdx) (Omega.Nat.lt p.byteIdx q.byteIdx) :=
  fun h => (Omega.Nat.lt_iff_le_pred (Omega.Nat.pos_of_ne_zero (fun eq => h (Omega.String.Pos.Raw.ext eq)))).symm
port_proof String.Pos.Raw.dec_lt by_constructive_casts
public theorem Omega.String.Pos.Raw.dec_lt_iff {p q : Omega.String.Pos.Raw}
    : Omega.Ne p (Omega.String.Pos.Raw.mk 0) →
    Omega.Iff (Omega.Nat.lt p.dec.byteIdx q.byteIdx) (Omega.Nat.le p.byteIdx q.byteIdx) :=
  fun h => Omega.Iff.intro Omega.Nat.le_of_pred_lt
    (Omega.Nat.sub_one_lt_of_le (Omega.Nat.pos_of_ne_zero (fun eq => h (Omega.String.Pos.Raw.ext eq))))
port_proof String.Pos.Raw.offsetBy_zero_left by_constructive_casts
port_proof String.Pos.Raw.byteIdx_zero by_constructive_casts
port_proof String.Pos.Raw.pos_iff_ne_zero by_constructive_casts
port_proof String.Pos.Raw.offsetBy_unoffsetBy_of_le by_constructive_casts
port_proof String.Pos.Raw.lt_of_le_of_lt by_constructive_casts
port_proof String.Pos.Raw.zero_add_string_eq by_constructive_casts
port_proof String.Pos.Raw.increaseBy_zero by_constructive_casts
port_proof String.endPos_empty by_constructive_casts
port_proof String.Pos.Raw.offsetBy_assoc by_constructive_casts
port_proof String.Pos.Raw.zero_addChar_byteIdx by_constructive_casts
port_proof String.Pos.Raw.zero_addString_eq by_constructive_casts
port_proof String.Pos.Raw.lt_of_lt_of_le by_constructive_casts
port_proof String.Pos.Raw.unoffsetBy_zero by_constructive_casts
port_proof String.Pos.Raw.decreaseBy_zero by_constructive_casts
port_proof String.Pos.Raw.unoffsetBy_offsetBy by_constructive_casts
port_proof String.Pos.Raw.mk_zero by_constructive_casts
port_proof String.Pos.Raw.ne_zero_of_lt by_constructive_casts
port_proof String.Pos.Raw.le_of_lt by_constructive_casts

port_definition String.getUTF8Byte with_native_code
port_definition String.getUtf8Byte with_native_code
port_proof String.getUTF8Byte_eq_getElem by_reflexivity

namespace Omega.String
attribute [defeq] Pos.Raw.byteIdx_char_add rawEndPos_empty Pos.Raw.byteIdx_add_char
attribute [defeq] Pos.Raw.byteIdx_sub_char Pos.Raw.byteIdx_sub_string Pos.Raw.add_char_eq
attribute [defeq] Pos.Raw.byteIdx_zero Pos.Raw.byteIdx_string_add Pos.Raw.mk_zero Pos.Raw.sub_byteIdx
attribute [defeq] Pos.Raw.mk_byteIdx Pos.Raw.byteIdx_mk Pos.Raw.byteIdx_add_string
attribute [defeq] Pos.Raw.addString_eq Pos.Raw.add_eq endPos_empty

attribute [simp] Pos.Raw.byteIdx_sub_char Pos.Raw.byteIdx_sub_string Pos.Raw.byteIdx_add_string
attribute [simp] Pos.Raw.byteIdx_string_add Pos.Raw.byteIdx_add_char Pos.Raw.byteIdx_char_add
attribute [simp] Pos.Raw.byteIdx_zero rawEndPos_empty Pos.Raw.byteIdx_offsetBy
attribute [simp] Pos.Raw.offsetBy_zero_left Pos.Raw.offsetBy_zero Pos.Raw.byteIdx_unoffsetBy
attribute [simp] Pos.Raw.unoffsetBy_offsetBy Pos.Raw.unoffsetBy_zero Pos.Raw.byteIdx_increaseBy
attribute [simp] Pos.Raw.increaseBy_zero Pos.Raw.byteIdx_decreaseBy Pos.Raw.decreaseBy_zero
attribute [simp] Pos.Raw.byteIdx_inc Pos.Raw.inc_unoffsetBy_inc Pos.Raw.byteIdx_dec Pos.Raw.mk_zero
attribute [simp] Pos.Raw.mk_byteIdx
end Omega.String

port_proof String.Pos.Raw.inc_le._simp_1 by_reflexivity with_pinned_visibility
