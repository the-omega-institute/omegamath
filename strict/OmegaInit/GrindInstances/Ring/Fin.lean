/-
Copyright (c) 2025 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all OmegaInit.Data.Zero
public import OmegaInit.Data.Fin.Lemmas
public import OmegaInit.Grind.Ring.Basic
import all OmegaInit.Data.List.Basic
import all OmegaInit.Data.Option.Basic
import OmegaInit.Omega
import OmegaInit.Data.Nat.Div.Lemmas
import OmegaInit.Data.Int.Order
import OmegaInit.Data.Nat.Lemmas
import OmegaInit.Data.Nat.MinMax

port_private_declaration Lean.Grind.Fin.neg_neg._proof_1_1 keeping_private_names
port_proof Lean.Grind.Fin.instCommRingFinOfNeZeroNat._proof_4 by_constructive_rules
port_proof Lean.Grind.Fin.mul_assoc by_constructive_rules
port_proof Lean.Grind.Fin.mul_comm by_constructive_rules
port_proof Lean.Grind.Fin.instCommRingFinOfNeZeroNat._proof_7 by_constructive_rules
port_proof Lean.Grind.Fin.add_zero by_constructive_rules
port_proof Lean.Grind.Fin.add_assoc by_constructive_rules
port_proof Lean.Grind.Fin.instCommRingFinOfNeZeroNat._proof_8 by_constructive_rules
port_proof Lean.Grind.Fin.ofNat_succ by_constructive_rules
port_proof Lean.Grind.Fin.zero_mul by_constructive_rules
port_proof Lean.Grind.Fin.add_comm by_constructive_rules
port_proof Lean.Grind.Fin.sub_eq_add_neg by_constructive_rules
port_proof Lean.Grind.Fin.mul_one by_constructive_rules
port_proof Lean.Grind.Fin.left_distrib by_constructive_rules
port_proof Lean.Grind.Fin.neg_add_cancel by_constructive_rules
port_proof Lean.Grind.Fin.instCommRingFinOfNeZeroNat._proof_5 by_constructive_rules
port_private_declaration Lean.Grind.Fin.neg_mul._proof_1_4 keeping_private_names
port_private_declaration Lean.Grind.Fin.intCast_neg._proof_1_2 keeping_private_names
port_private_declaration Lean.Grind.Fin.intCast_neg._proof_1_3 keeping_private_names
port_private_declaration Nat.sub_sub_right._proof_1_1 keeping_private_names
port_proof Fin.intCast.eq_1 by_constructive_rules
port_private_declaration Lean.Grind.Fin.neg_mul.match_1_1 keeping_private_names
port_private_declaration Lean.Grind.Fin.neg_mul._proof_1_3 keeping_private_names
port_private_declaration Lean.Grind.Fin.neg_mul._proof_1_5 keeping_private_names
port_private_declaration Lean.Grind.Fin.instPowIdentityFinOfNatNat.match_1 keeping_private_names
port_private_declaration Lean.Grind.Fin.neg_neg by_constructive_rules
port_proof Lean.Grind.Fin.instCommRingFinOfNeZeroNat._proof_3 by_constructive_rules
port_proof Lean.Grind.Fin.instCommRingFinOfNeZeroNat._proof_1 by_constructive_rules
port_proof Lean.Grind.Fin.instCommRingFinOfNeZeroNat._proof_2 by_constructive_rules
port_proof Nat.sub_sub_right by_constructive_rules
port_proof Lean.Grind.Fin.neg_mul by_constructive_rules
port_alternative_proof Lean.Grind.Fin.intCast_neg from OmegaChecks.InitPort.Alternatives.GrindRing
  with_private_proofs Lean.Grind.Fin.neg_neg
port_proof Lean.Grind.Fin.instCommRingFinOfNeZeroNat._proof_6 by_constructive_rules
port_definition Lean.Grind.Fin.instCommRingFinOfNeZeroNat with_native_code by_constructive_casts with_pinned_visibility
port_proof Lean.Grind.Fin.instIsCharPFin by_constructive_rules
port_proof Lean.Grind.Fin.instPowIdentityFinOfNatNat by_constructive_rules

namespace Nat
export _root_.Omega.Nat (sub_sub_right)
end Nat

attribute [instance] Omega.Lean.Grind.Fin.instCommRingFinOfNeZeroNat
attribute [instance] Omega.Lean.Grind.Fin.instIsCharPFin
attribute [instance] Omega.Lean.Grind.Fin.instPowIdentityFinOfNatNat
