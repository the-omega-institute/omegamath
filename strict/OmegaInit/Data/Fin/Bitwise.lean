/-
Copyright (c) 2024 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus Himmel
-/
module
prelude
public import OmegaInit.Data.Fin.Basic
import OmegaInit.Data.Nat.Bitwise.Lemmas
import OmegaInit.Data.Nat.Div.Basic

port_proof Fin.and_val
port_proof Fin.or_val_of_two_pow
port_proof Fin.or_val_of_uInt8Size
port_proof Fin.or_val_of_uInt16Size
port_proof Fin.or_val_of_uInt32Size
port_proof Fin.or_val_of_uInt64Size
port_proof Fin.or_val_of_uSizeSize
port_proof Fin.or_val
port_proof Fin.xor_val_of_two_pow
port_proof Fin.xor_val_of_uInt8Size
port_proof Fin.xor_val_of_uInt16Size
port_proof Fin.xor_val_of_uInt32Size
port_proof Fin.xor_val_of_uInt64Size
port_proof Fin.xor_val_of_uSizeSize
port_proof Fin.xor_val
port_proof Fin.shiftLeft_val
port_proof Fin.shiftRight_val
