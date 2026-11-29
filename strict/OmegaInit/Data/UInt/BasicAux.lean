/-
Copyright (c) 2018 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
public import OmegaInit.Data.BitVec.BasicAux
public import OmegaInit.Data.Fin.Basic
import OmegaInit.Data.Nat.Div.Basic
import OmegaInit.SizeOf

port_definition UInt8.toFin with_native_code
port_definition UInt8.ofNatClamp with_native_code
port_definition UInt8.ofNatTruncate with_native_code
port_definition Nat.toUInt8 with_native_code
port_definition UInt8.toNat with_native_code
port_definition UInt8.instOfNat with_native_code
attribute [instance] Omega.UInt8.instOfNat
port_definition UInt16.toFin with_native_code
port_definition UInt16.ofNat with_native_code
port_definition UInt16.ofNatClamp with_native_code
port_definition UInt16.ofNatTruncate with_native_code
port_definition Nat.toUInt16 with_native_code
port_definition UInt16.toNat with_native_code
port_definition UInt16.toUInt8 with_native_code
port_proof UInt8.toUInt16._proof_1
port_proof UInt8.toUInt16._proof_2
port_definition UInt8.toUInt16 with_native_code
port_definition UInt16.instOfNat with_native_code
attribute [instance] Omega.UInt16.instOfNat
port_definition UInt32.toFin with_native_code
port_definition UInt32.ofNat with_native_code
port_definition UInt32.ofNatClamp with_native_code
port_definition UInt32.ofNatTruncate with_native_code
port_definition Nat.toUInt32 with_native_code
port_definition UInt32.toUInt8 with_native_code
port_definition UInt32.toUInt16 with_native_code
port_proof UInt8.toUInt32._proof_1
port_proof UInt8.toUInt32._proof_2
port_definition UInt8.toUInt32 with_native_code
port_proof UInt16.toUInt32._proof_1
port_proof UInt16.toUInt32._proof_2
port_definition UInt16.toUInt32 with_native_code
port_definition UInt32.instOfNat with_native_code
attribute [instance] Omega.UInt32.instOfNat
port_proof UInt32.ofNatLT_lt_of_lt by_constructive_casts
port_proof UInt32.lt_ofNatLT_of_lt by_constructive_casts
port_definition UInt32.add with_native_code
port_definition UInt32.sub with_native_code
port_definition instAddUInt32 with_native_code
attribute [instance] Omega.instAddUInt32
port_definition instSubUInt32 with_native_code
attribute [instance] Omega.instSubUInt32
port_definition UInt64.toFin with_native_code
port_definition UInt64.ofNat with_native_code
port_definition UInt64.ofNatClamp with_native_code
port_definition UInt64.ofNatTruncate with_native_code
port_definition Nat.toUInt64 with_native_code
port_definition UInt64.toNat with_native_code
port_definition UInt64.toUInt8 with_native_code
port_definition UInt64.toUInt16 with_native_code
port_definition UInt64.toUInt32 with_native_code
port_proof UInt8.toUInt64._proof_1
port_proof UInt8.toUInt64._proof_2
port_definition UInt8.toUInt64 with_native_code
port_proof UInt16.toUInt64._proof_1
port_proof UInt16.toUInt64._proof_2
port_definition UInt16.toUInt64 with_native_code
port_proof UInt32.toUInt64._proof_1
port_proof UInt32.toUInt64._proof_2
port_definition UInt32.toUInt64 with_native_code
port_definition UInt64.instOfNat with_native_code
attribute [instance] Omega.UInt64.instOfNat
port_definition USize.toFin with_native_code
port_definition USize.ofNat with_native_code
port_definition USize.ofNatClamp with_native_code
port_definition USize.ofNatTruncate with_native_code
port_definition USize.toNat with_native_code
port_definition USize.add with_native_code
port_definition USize.sub with_native_code
port_definition USize.lt
port_definition USize.le
port_definition USize.instOfNat with_native_code
attribute [instance] Omega.USize.instOfNat
port_definition instAddUSize with_native_code
attribute [instance] Omega.instAddUSize
port_definition instSubUSize with_native_code
attribute [instance] Omega.instSubUSize
port_definition instLTUSize with_native_code
attribute [instance] Omega.instLTUSize
port_definition instLEUSize with_native_code
attribute [instance] Omega.instLEUSize
port_proof USize.decLt._proof_1
port_definition USize.decLt with_native_code
port_proof USize.decLe._proof_1
port_definition USize.decLe with_native_code
port_definition Nat.toUSize with_native_code
port_proof BitVec.ofNat.eq_1
port_proof BitVec.ofNatLT.eq_1
port_proof BitVec.toNat.eq_1
port_proof Fin.ofNat.eq_1
port_proof UInt32.ofNat.eq_1
port_proof UInt32.ofNatLT.eq_1
port_proof Fin.Internal.ofNat.congr_simp

public section
namespace Nat
export _root_.Omega.Nat (toUInt8 toUInt16 toUInt32 toUInt64 toUSize)
end Nat
