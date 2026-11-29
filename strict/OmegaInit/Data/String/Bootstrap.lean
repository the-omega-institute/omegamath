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
