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

namespace Omega.UInt32

public protected theorem not_le {a b : UInt32} : Iff (Not (Nat.le a.toNat b.toNat)) (Nat.lt b.toNat a.toNat) :=
  Nat.not_le

public protected theorem not_lt {a b : UInt32} : Iff (Not (Nat.lt a.toNat b.toNat)) (Nat.le b.toNat a.toNat) :=
  Iff.intro Nat.le_of_not_gt Nat.not_lt_of_ge

public protected theorem le_refl (a : UInt32) : Nat.le a.toNat a.toNat := Nat.le_refl _
public protected theorem lt_irrefl (a : UInt32) : Not (Nat.lt a.toNat a.toNat) := Nat.lt_irrefl _
public protected theorem le_trans {a b c : UInt32} :
    Nat.le a.toNat b.toNat → Nat.le b.toNat c.toNat → Nat.le a.toNat c.toNat := Nat.le_trans
public protected theorem le_total (a b : UInt32) : Or (Nat.le a.toNat b.toNat) (Nat.le b.toNat a.toNat) :=
  Nat.le_total _ _
public protected theorem lt_asymm {a b : UInt32} : Nat.lt a.toNat b.toNat → Not (Nat.lt b.toNat a.toNat) :=
  fun h => Nat.not_lt_of_ge (Nat.le_of_lt h)
public protected theorem ne_of_lt {a b : UInt32} (h : Nat.lt a.toNat b.toNat) : Ne a b :=
  fun e => Nat.ne_of_lt h (congrArg UInt32.toNat e)

end Omega.UInt32

port_proof UInt32.toNat_inj by_constructive_rules
port_proof UInt32.le_antisymm_iff by_constructive_rules
port_proof UInt32.le_antisymm by_constructive_rules
