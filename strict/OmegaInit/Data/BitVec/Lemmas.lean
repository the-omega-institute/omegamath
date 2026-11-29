/-
Copyright (c) 2023 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Hendrix, Harun Khan, Alex Keizer, Abdalrhman M Mohamed, Siddharth Bhat, Luisa Cicolini
-/
module
prelude
public import OmegaInit.Data.BitVec.Basic
public import OmegaInit.Data.Order.Classes
import OmegaInit.Data.Order.Factories
import OmegaInit.Data.BitVec.Bootstrap
import OmegaInit.Data.Nat.Order
import OmegaInit.Data.Order.Lemmas
import OmegaInit.Omega
import OmegaInit.Data.Int.Pow
import OmegaInit.Data.Option.Basic
import OmegaInit.Data.Fin.Lemmas
import OmegaInit.Data.Nat.Bitwise.Lemmas
import OmegaInit.Data.Nat.Div.Basic
import all OmegaInit.Data.BitVec.Basic

port_proof BitVec.lt_def by_constructive_casts
port_proof BitVec.toNat_zero by_reflexivity
port_proof BitVec.toNat_pos by_constructive_casts
private theorem Omega.BitVec.positiveIffNonzero {n : Nat} (x : Omega.BitVec n) :
    Omega.Iff (Nat.lt 0 x.toNat) (Omega.Ne x (Omega.BitVec.ofNat n 0)) :=
  Omega.Iff.intro
    (fun hp hz => Nat.ne_of_gt hp (congrArg Omega.BitVec.toNat hz))
    (fun nz => Omega.Nat.pos_of_ne_zero (fun h => nz (Omega.BitVec.eq_of_toNat_eq h)))

port_proof BitVec.pos_iff_ne_zero using Omega.BitVec.positiveIffNonzero

port_alternative_proof BitVec.extractLsb'_append_eq_right from OmegaChecks.InitPort.Alternatives.FloatPacking

public theorem Omega.BitVec.setWidth_eq {n : Nat} (x : Omega.BitVec n) :
    Omega.Eq (Omega.BitVec.setWidth n x) x :=
  Omega.dite_eq_left (h := Nat.decLe n n) (Nat.le_refl n)

port_proof BitVec.setWidth_succ by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration BitVec.getLsbD_cons._proof_1_3 by_constructive_rules
port_private_declaration BitVec.getLsbD_cons._proof_1_2 by_constructive_rules
port_private_declaration BitVec.getLsbD_cons._proof_1_6 by_constructive_rules
port_private_declaration BitVec.getLsbD_cons._proof_1_5 by_constructive_rules
port_proof BitVec.getLsbD_cons by_constructive_rules keeping_private_names with_pinned_visibility

port_alternative_proof BitVec.two_mul_toInt_lt from OmegaChecks.InitPort.Alternatives.Word.BitVec by_constructive_rules
port_alternative_proof BitVec.le_two_mul_toInt from OmegaChecks.InitPort.Alternatives.Word.BitVec by_constructive_rules

port_proof BitVec.toNat_add by_constructive_rules keeping_private_names with_pinned_visibility
port_proof BitVec.toNat_sub by_constructive_rules keeping_private_names with_pinned_visibility
port_proof BitVec.toNat_mul by_constructive_rules keeping_private_names with_pinned_visibility
port_proof BitVec.toNat_udiv by_constructive_rules keeping_private_names with_pinned_visibility
port_proof BitVec.toNat_umod by_constructive_rules keeping_private_names with_pinned_visibility
port_proof BitVec.toNat_and by_constructive_rules keeping_private_names with_pinned_visibility
port_proof BitVec.toNat_or by_constructive_rules keeping_private_names with_pinned_visibility
port_proof BitVec.toNat_xor by_constructive_rules keeping_private_names with_pinned_visibility
port_proof BitVec.toNat_shiftLeft by_constructive_rules keeping_private_names with_pinned_visibility
port_proof BitVec.toNat_ushiftRight by_constructive_rules keeping_private_names with_pinned_visibility

attribute [defeq] Omega.BitVec.toNat_mul
attribute [defeq] Omega.BitVec.toNat_umod
attribute [defeq] Omega.BitVec.toNat_add
attribute [defeq] Omega.BitVec.toNat_sub
attribute [defeq] Omega.BitVec.toNat_and
attribute [defeq] Omega.BitVec.toNat_xor
attribute [defeq] Omega.BitVec.toNat_zero
attribute [defeq] Omega.BitVec.toNat_or

attribute [simp] Omega.BitVec.setWidth_eq
attribute [simp] Omega.BitVec.toNat_or
attribute [simp] Omega.BitVec.toNat_and
attribute [simp] Omega.BitVec.toNat_xor
attribute [simp] Omega.BitVec.toNat_shiftLeft
attribute [simp] Omega.BitVec.toNat_ushiftRight
attribute [simp] Omega.BitVec.toNat_add
attribute [simp] Omega.BitVec.toNat_sub
attribute [simp] Omega.BitVec.toNat_mul
attribute [simp] Omega.BitVec.toNat_udiv
attribute [simp] Omega.BitVec.toNat_umod

port_proof BitVec.le_def by_constructive_casts
port_proof BitVec.toNat_eq by_constructive_casts
port_proof BitVec.le_antisymm by_constructive_casts
port_proof BitVec.le_def._simp_1 by_reflexivity with_pinned_visibility
port_proof BitVec.le_trans by_constructive_casts
port_proof BitVec.le_total by_constructive_casts
port_proof BitVec.not_le by_constructive_casts
port_proof BitVec.le_refl by_constructive_casts
/- BitVec.not_le._simp_1 rewrites a negated comparison as a proposition equality.
BitVec.le_refl._simp_1 equates a reflexive comparison with True. The public
comparison theorems above give the equivalence and the reflexivity proof. -/

port_proof BitVec.instIsLinearOrder by_constructive_rules with_pinned_visibility
attribute [instance] Omega.BitVec.instIsLinearOrder

port_proof BitVec.slt_iff_toInt_lt by_constructive_rules with_pinned_visibility
port_proof BitVec.sle_iff_toInt_le by_constructive_rules with_pinned_visibility
port_private_declaration BitVec.eq_of_toInt_eq._proof_1_1 by_constructive_rules
port_private_declaration BitVec.eq_of_toInt_eq._proof_1_4 by_constructive_rules
port_private_declaration BitVec.eq_of_toInt_eq._proof_1_2 by_constructive_rules
port_private_declaration BitVec.eq_of_toInt_eq._proof_1_3 by_constructive_rules
port_proof BitVec.eq_of_toInt_eq by_constructive_rules with_pinned_visibility
