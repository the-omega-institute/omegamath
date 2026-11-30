/-
Copyright (c) 2016 Jeremy Avigad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Avigad, Deniz Aydin, Floris van Doorn, Mario Carneiro
-/
module
prelude
public import OmegaInit.Data.Int.Basic
import OmegaInit.Data.Int.Order
import OmegaInit.Data.Int.Lemmas
import OmegaInit.Data.Nat.Lemmas

port_proof Int.natCast_pow by_reflexivity
port_proof Int.negSucc_pow by_reflexivity
port_alternative_proof Int.pow_zero from OmegaChecks.InitPort.Alternatives.Integer
port_alternative_proof Int.pow_succ from OmegaChecks.InitPort.Alternatives.Integer

port_proof Int.pow_nonneg by_constructive_casts

port_proof Int.toNat_pow_of_nonneg by_constructive_rules

port_private_declaration Int.natAbs_pow.match_1_1 keeping_private_names
port_definition Int.natAbs_pow._f by_constructive_casts with_pinned_visibility
port_proof Int.natAbs_pow by_constructive_casts

port_proof Int.pow_pos by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Int.two_pow_pred_sub_two_pow from OmegaChecks.InitPort.Alternatives.Word.BitVec by_constructive_rules

port_private_declaration Int.pow_lt_pow_of_lt._proof_1_1 keeping_private_names from OmegaChecks.InitPort.Alternatives.Integer
port_private_declaration Int.pow_lt_pow_of_lt._proof_1_3 keeping_private_names from OmegaChecks.InitPort.Alternatives.Integer
port_proof Int.pow_lt_pow_of_lt by_constructive_rules keeping_private_names with_pinned_visibility

port_direct_simp_rules

port_proof Int.pow_ne_zero by_constructive_rules keeping_private_names with_pinned_visibility

port_proof Int.mul_pow by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Int.zero_pow.match_1_1 by_constructive_rules keeping_private_names
port_proof Int.zero_pow by_constructive_rules keeping_private_names with_pinned_visibility
