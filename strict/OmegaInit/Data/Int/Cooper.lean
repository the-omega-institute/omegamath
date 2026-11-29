/-
Copyright (c) 2023 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

prelude
public import OmegaInit.Data.Int.Gcd
import OmegaInit.Data.Int.DivMod.Lemmas
import OmegaInit.Data.Int.Order
import OmegaInit.Data.Int.Lemmas
import OmegaInit.Data.Int.DivMod.Bootstrap

port_definition Int.Cooper.resolve_left with_native_code by_constructive_casts with_pinned_visibility
port_definition Int.Cooper.resolve_left_inv with_native_code by_constructive_casts with_pinned_visibility
port_private_declaration Int.add_of_le._proof_1 keeping_private_names
port_proof Int.dvd_mul_emod_add_of_dvd_mul_add by_constructive_casts
port_proof Int.dvd_of_mul_dvd by_constructive_casts
port_proof Int.Cooper.le_mul_resolve_left_inv by_constructive_casts
port_proof Int.Cooper.mul_resolve_left_inv_le by_constructive_casts
port_proof Int.Cooper.resolve_left_inv_dvd by_constructive_casts
port_definition Int.add_of_le with_native_code by_constructive_casts with_pinned_visibility
port_proof Int.dvd_emod_add_of_dvd_add by_constructive_casts
port_definition Int.Cooper.resolve_left' with_native_code by_constructive_casts with_pinned_visibility
port_proof Int.add_of_le.congr_simp by_constructive_casts
port_proof Int.Cooper.resolve_left'.congr_simp by_constructive_casts
port_alternative_proof Int.Cooper.resolve_left_eq from OmegaChecks.InitPort.Alternatives.Integer
port_proof Int.Cooper.le_zero_resolve_left by_constructive_casts
port_proof Int.Cooper.resolve_left_dvd₁ by_constructive_casts
port_proof Int.Cooper.resolve_left_dvd₂ by_constructive_casts
port_proof Int.Cooper.resolve_left_ineq by_constructive_casts
port_proof Int.Cooper.resolve_left_lt_lcm by_constructive_casts
port_alternative_proof Int.cooper_resolution_dvd_left from OmegaChecks.InitPort.Alternatives.Integer
port_alternative_proof Int.cooper_resolution_dvd_right from OmegaChecks.InitPort.Alternatives.Integer

port_private_declaration Int.add_of_le.eq_1 by_reflexivity
port_private_declaration Int.Cooper.resolve_left.eq_1 by_reflexivity
port_private_declaration Int.Cooper.resolve_left'.eq_1 by_reflexivity
port_private_declaration Int.Cooper.resolve_left_inv.eq_1 by_reflexivity
port_private_declaration Int.Cooper.resolve_left_eq._proof_1_4 using
  fun _ _ _ lower denied => denied (Omega.Int.sub_nonneg_of_le lower)
port_private_declaration Int.cooper_resolution_dvd_right._proof_1_1 using
  fun {_ _ _} _ _ _ denied => denied
    (Omega.Iff.intro (fun h => Omega.Int.add_le_of_le_sub_right (Omega.Int.le_add_of_sub_left_le h))
      (fun h => Omega.Int.sub_left_le_of_le_add (Omega.Int.le_sub_right_of_add_le h)))
/- Int.Cooper.resolve_left_lt_lcm._simp_1_3 equates the propositions
   (Int.ofNat n < Int.ofNat m) and (n < m). The pinned private rewrite
   applies propext to Int.ofNat_lt. A zero-axiom proof of the equality is open. -/

attribute [simp] Omega.Int.Cooper.resolve_left_eq
