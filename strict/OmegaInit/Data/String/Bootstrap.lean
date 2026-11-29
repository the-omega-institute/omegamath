/-
Copyright (c) 2016 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Leonardo de Moura, Mario Carneiro
-/
module
prelude
public import OmegaInit.Prelude

port_definition String.instOfNatRaw with_native_code
attribute [instance] Omega.String.instOfNatRaw
port_definition String.instInhabited
@[extern "omega_string_append"]
public opaque Omega.String.Internal.append : Omega.String → (@& Omega.String) → Omega.String :=
  fun _ _ => Omega.String.instInhabited.default

@[extern "omega_string_length"]
public opaque Omega.String.Internal.length : (@& Omega.String) → Nat := fun _ => Nat.zero

namespace Omega.String.Internal

@[extern "omega_word_String_Internal_pushn"] public opaque pushn (s : String) (c : Char) (n : Nat) : String :=
  String.instInhabited.default
@[extern "omega_word_String_Internal_posOf"] public opaque posOf (s : String) (c : Char) : String.Pos.Raw :=
  String.Pos.Raw.mk 0
@[extern "omega_word_String_Internal_offsetOfPos"] public opaque offsetOfPos (s : String) (pos : String.Pos.Raw) : Nat :=
  Nat.zero
@[extern "omega_word_String_Internal_next"] public opaque next (s : @& String) (p : @& String.Pos.Raw) : String.Pos.Raw :=
  String.Pos.Raw.mk 0
@[extern "omega_string_extract"] public opaque extract : (@& String) → (@& String.Pos.Raw) → (@& String.Pos.Raw) → String :=
  fun _ _ _ => String.instInhabited.default

end Omega.String.Internal
