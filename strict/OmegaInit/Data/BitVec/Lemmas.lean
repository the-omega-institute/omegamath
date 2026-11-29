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
attribute [simp] Omega.BitVec.setWidth_eq

port_proof BitVec.setWidth_succ by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration BitVec.getLsbD_cons._proof_1_3 by_constructive_rules
port_private_declaration BitVec.getLsbD_cons._proof_1_2 by_constructive_rules
port_private_declaration BitVec.getLsbD_cons._proof_1_6 by_constructive_rules
port_private_declaration BitVec.getLsbD_cons._proof_1_5 by_constructive_rules
port_proof BitVec.getLsbD_cons by_constructive_rules keeping_private_names with_pinned_visibility

attribute [defeq] Omega.BitVec.toNat_zero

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

/- BitVec.flattenListFast retains its pinned divide-and-conquer body and its
reflexive equation. The public equality of the two complete functions,
BitVec.flattenList_eq_flattenListFast, remains open without function
extensionality. BitVec.flattenList.toNatAux_eq gives the pointwise result
after converting the accumulated bits back to BitVec. -/
