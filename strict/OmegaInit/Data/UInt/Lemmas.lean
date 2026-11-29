/-
Copyright (c) 2024 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, François G. Dorais, Mario Carneiro, Mac Malone, Markus Himmel
-/
module
prelude
public import OmegaInit.Data.UInt.BasicAux
public import OmegaInit.Data.Nat.Div.Lemmas
import OmegaInit.Data.Fin.Lemmas
import OmegaInit.Data.BitVec.Basic

port_proof UInt32.toNat_ofNatLT by_reflexivity
port_proof UInt32.toNat_ofNat' by_reflexivity
port_proof UInt32.toNat_ofNat by_constructive_casts
private theorem uintLiteralBelow {n : Nat} (h : Nat.lt n Omega.UInt32.size) :
    Omega.Eq (Omega.UInt32.toNat (Omega.UInt32.ofNat n)) n := Omega.Nat.mod_eq_of_lt h

port_proof UInt32.toNat_ofNat_of_lt' using uintLiteralBelow
port_proof UInt32.toNat_ofNat_of_lt by_constructive_casts
port_proof UInt32.lt_iff_toNat_lt by_reflexivity
port_proof UInt32.le_iff_toNat_le by_reflexivity
port_proof UInt32.toNat_add by_reflexivity
port_proof UInt32.toNat.inj by_constructive_rules

private theorem transLT {a b c : Omega.UInt32}
    (ab : Nat.lt a.toNat b.toNat) (bc : Nat.lt b.toNat c.toNat) : Nat.lt a.toNat c.toNat :=
  Omega.Nat.lt_trans ab bc

port_proof UInt32.lt_trans using transLT

private theorem natBound (x : Omega.UInt32) : Nat.lt x.toNat Omega.UInt32.size := x.toBitVec.toFin.isLt
port_proof UInt32.toNat_lt using natBound
