/-
Copyright (c) 2016 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Leonardo de Moura, Mario Carneiro
-/
module
prelude
public import OmegaInit.Prelude
public import OmegaInit.Data.UInt.BasicAux
import OmegaInit.Data.ByteArray.Bootstrap
import OmegaInit.Data.Char.Basic

port_definition String.instOfNatRaw with_native_code
attribute [instance] Omega.String.instOfNatRaw
port_definition String.instInhabited
@[extern "omega_string_append"]
public opaque Omega.String.Internal.append : Omega.String → (@& Omega.String) → Omega.String :=
  fun _ _ => Omega.String.instInhabited.default

@[extern "omega_string_length"]
public opaque Omega.String.Internal.length : (@& Omega.String) → Nat := fun _ => Nat.zero

namespace Omega.String.Internal

set_option compiler.ignoreBorrowAnnotation true in
@[extern "omega_string_contains"] public opaque contains (s : String) (c : Char) : Bool := Bool.false

@[extern "omega_string_pushn"] public opaque pushn (s : String) (c : Char) (n : Nat) : String :=
  String.instInhabited.default
@[extern "omega_string_pos_of"] public opaque posOf (s : String) (c : Char) : String.Pos.Raw :=
  String.Pos.Raw.mk 0
@[extern "omega_string_offset_of_pos"] public opaque offsetOfPos (s : String) (pos : String.Pos.Raw) : Nat :=
  Nat.zero
@[extern "omega_string_at_end"] public opaque atEnd : (@& String) → (@& String.Pos.Raw) → Bool :=
  fun _ _ => Bool.false
@[extern "omega_string_internal_next"] public opaque next (s : @& String) (p : @& String.Pos.Raw) : String.Pos.Raw :=
  String.Pos.Raw.mk 0
@[extern "omega_string_extract"] public opaque extract : (@& String) → (@& String.Pos.Raw) → (@& String.Pos.Raw) → String :=
  fun _ _ _ => String.instInhabited.default

set_option compiler.ignoreBorrowAnnotation true in
@[extern "omega_string_is_empty"] public opaque isEmpty (s : String) : Bool := Bool.false

set_option compiler.ignoreBorrowAnnotation true in
@[extern "omega_string_foldl"] public opaque foldl (f : String → Char → String) (init s : String) : String :=
  String.instInhabited.default

end Omega.String.Internal

port_definition String.push.match_1 with_native_code keeping_private_names
port_private_declaration String.push.match_2 keeping_private_names
port_proof String.push._proof_5 by_constructive_casts
port_definition String.push with_native_code keeping_private_names with_pinned_visibility

port_definition String.singleton with_native_code with_pinned_visibility
port_definition Char.toString with_native_code with_pinned_visibility
attribute [inline] Omega.String.singleton Omega.Char.toString

port_proof List.utf8Encode.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility

namespace Omega

set_option compiler.ignoreBorrowAnnotation true in
@[extern "omega_word_String_Internal_any"]
public opaque String.Internal.any (s : String) (p : Char → Bool) : Bool := Bool.false

@[extern "omega_word_String_Internal_getUTF8Byte"]
public opaque String.Internal.getUTF8Byte (s : @& String) (n : Nat) (h : LT.lt n s.utf8ByteSize) : UInt8 :=
  instInhabitedUInt8.default

@[extern "omega_word_String_Internal_ugetUTF8Byte"]
public opaque String.Internal.ugetUTF8Byte (s : @& String) (n : USize)
    (h : LT.lt (USize.toNat n) s.utf8ByteSize) : UInt8 :=
  String.Internal.getUTF8Byte s (USize.toNat n) h

@[extern "omega_word_String_Internal_get"]
public opaque String.Internal.get (s : @& String) (p : @& String.Pos.Raw) : Char := Char.instInhabited.default

set_option compiler.ignoreBorrowAnnotation true in
@[extern "omega_word_String_Internal_isPrefixOf"]
public opaque String.Internal.isPrefixOf (p s : String) : Bool := Bool.false

set_option compiler.ignoreBorrowAnnotation true in
@[extern "omega_word_Substring_Raw_Internal_all"]
public opaque Substring.Raw.Internal.all (s : Substring.Raw) (p : Char → Bool) : Bool := Bool.false

set_option compiler.ignoreBorrowAnnotation true in
@[extern "omega_word_Substring_Raw_Internal_drop"]
public opaque Substring.Raw.Internal.drop : Substring.Raw → Nat → Substring.Raw := fun _ _ => instInhabitedRaw_1.default

end Omega

set_option compiler.ignoreBorrowAnnotation true in
@[extern "omega_word_String_Internal_intercalate"]
public opaque Omega.String.Internal.intercalate (s : Omega.String) : Omega.List Omega.String → Omega.String :=
  fun _ => Omega.String.instInhabited.default

namespace Omega

set_option compiler.ignoreBorrowAnnotation true in
@[extern "omega_word_String_Internal_capitalize"]
public opaque String.Internal.capitalize (s : String) : String := String.instInhabited.default

set_option compiler.ignoreBorrowAnnotation true in
@[extern "omega_word_String_Internal_drop"]
public opaque String.Internal.drop (s : String) (n : Nat) : String := String.instInhabited.default

set_option compiler.ignoreBorrowAnnotation true in
@[extern "omega_word_String_Internal_dropRight"]
public opaque String.Internal.dropRight (s : String) (n : Nat) : String := String.instInhabited.default

set_option compiler.ignoreBorrowAnnotation true in
@[extern "omega_word_String_Internal_front"]
public opaque String.Internal.front (s : String) : Char := Char.instInhabited.default

set_option compiler.ignoreBorrowAnnotation true in
@[extern "omega_word_String_Internal_nextWhile"]
public opaque String.Internal.nextWhile (s : String) (p : Char → Bool) (i : String.Pos.Raw) : String.Pos.Raw := String.Pos.Raw.mk 0

set_option compiler.ignoreBorrowAnnotation true in
@[extern "omega_word_String_Internal_trim"]
public opaque String.Internal.trim (s : String) : String := String.instInhabited.default

set_option compiler.ignoreBorrowAnnotation true in
@[extern "omega_word_String_Pos_Raw_Internal_min"]
public opaque String.Pos.Raw.Internal.min (p₁ p₂ : String.Pos.Raw) : String.Pos.Raw := String.Pos.Raw.mk 0

set_option compiler.ignoreBorrowAnnotation true in
@[extern "omega_word_String_Pos_Raw_Internal_sub"]
public opaque String.Pos.Raw.Internal.sub : String.Pos.Raw → String.Pos.Raw → String.Pos.Raw := fun _ _ => String.Pos.Raw.mk 0

set_option compiler.ignoreBorrowAnnotation true in
@[extern "omega_word_Substring_Raw_Internal_beq"]
public opaque Substring.Raw.Internal.beq (ss1 ss2 : Substring.Raw) : Bool := Bool.false

set_option compiler.ignoreBorrowAnnotation true in
@[extern "omega_word_Substring_Raw_Internal_extract"]
public opaque Substring.Raw.Internal.extract : Substring.Raw → String.Pos.Raw → String.Pos.Raw → Substring.Raw := fun _ _ _ => instInhabitedRaw_1.default

set_option compiler.ignoreBorrowAnnotation true in
@[extern "omega_word_Substring_Raw_Internal_front"]
public opaque Substring.Raw.Internal.front (s : Substring.Raw) : Char := Char.instInhabited.default

set_option compiler.ignoreBorrowAnnotation true in
@[extern "omega_word_Substring_Raw_Internal_get"]
public opaque Substring.Raw.Internal.get : Substring.Raw → String.Pos.Raw → Char := fun _ _ => Char.instInhabited.default

set_option compiler.ignoreBorrowAnnotation true in
@[extern "omega_word_Substring_Raw_Internal_isEmpty"]
public opaque Substring.Raw.Internal.isEmpty (ss : Substring.Raw) : Bool := Bool.false

set_option compiler.ignoreBorrowAnnotation true in
@[extern "omega_word_Substring_Raw_Internal_prev"]
public opaque Substring.Raw.Internal.prev : Substring.Raw → String.Pos.Raw → String.Pos.Raw := fun _ _ => String.Pos.Raw.mk 0

set_option compiler.ignoreBorrowAnnotation true in
@[extern "omega_word_Substring_Raw_Internal_takeWhile"]
public opaque Substring.Raw.Internal.takeWhile : Substring.Raw → (Char → Bool) → Substring.Raw := fun _ _ => instInhabitedRaw_1.default

set_option compiler.ignoreBorrowAnnotation true in
@[extern "omega_word_Substring_Raw_Internal_toString"]
public opaque Substring.Raw.Internal.toString : Substring.Raw → String := fun _ => String.instInhabited.default

end Omega
