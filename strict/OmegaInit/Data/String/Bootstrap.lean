/-
Copyright (c) 2016 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Leonardo de Moura, Mario Carneiro
-/
module
prelude
public import OmegaInit.Prelude
import OmegaInit.Data.ByteArray.Bootstrap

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
