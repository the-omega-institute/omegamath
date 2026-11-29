/-
Copyright (c) 2023 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

prelude
public import OmegaInit.Omega.IntList
import all OmegaInit.Data.List.Basic

port_definition Lean.Omega.Coeffs with_pinned_visibility
port_definition Lean.Omega.Coeffs.toList with_native_code with_pinned_visibility
port_definition Lean.Omega.Coeffs.ofList with_native_code with_pinned_visibility
port_definition Lean.Omega.Coeffs.isZero with_pinned_visibility
port_definition Lean.Omega.Coeffs.set with_native_code with_pinned_visibility
port_definition Lean.Omega.Coeffs.get with_native_code with_pinned_visibility
port_definition Lean.Omega.Coeffs.gcd with_native_code with_pinned_visibility
port_definition Lean.Omega.Coeffs.smul with_native_code with_pinned_visibility
port_definition Lean.Omega.Coeffs.sdiv with_native_code with_pinned_visibility
port_definition Lean.Omega.Coeffs.dot with_native_code with_pinned_visibility
port_definition Lean.Omega.Coeffs.add with_native_code with_pinned_visibility
port_definition Lean.Omega.Coeffs.sub with_native_code with_pinned_visibility
port_definition Lean.Omega.Coeffs.neg with_native_code with_pinned_visibility
port_definition Lean.Omega.Coeffs.combo with_native_code with_pinned_visibility
port_definition Lean.Omega.Coeffs.length with_native_code with_pinned_visibility
port_definition Lean.Omega.Coeffs.leading with_native_code with_pinned_visibility
port_definition Lean.Omega.Coeffs.map with_native_code with_pinned_visibility
port_definition Lean.Omega.Coeffs.findIdx? with_native_code with_pinned_visibility
port_definition Lean.Omega.Coeffs.bmod with_native_code with_pinned_visibility
port_definition Lean.Omega.Coeffs.bmod_dot_sub_dot_bmod with_native_code with_pinned_visibility
port_proof Lean.Omega.Coeffs.bmod_length by_constructive_casts
port_proof Lean.Omega.Coeffs.dvd_bmod_dot_sub_dot_bmod by_constructive_casts
port_proof Lean.Omega.Coeffs.get_of_length_le by_constructive_casts
port_proof Lean.Omega.Coeffs.dot_set_left by_constructive_casts
port_proof Lean.Omega.Coeffs.dot_sdiv_left by_constructive_casts
port_proof Lean.Omega.Coeffs.dot_smul_left by_constructive_casts
port_proof Lean.Omega.Coeffs.dot_distrib_left by_constructive_casts
port_proof Lean.Omega.Coeffs.sub_eq_add_neg by_constructive_casts
port_proof Lean.Omega.Coeffs.combo_eq_smul_add_smul by_constructive_casts
port_proof Lean.Omega.Coeffs.gcd_dvd_dot_left by_constructive_casts
private theorem coeffMapLength {f : Omega.Int → Omega.Int} {xs : Omega.Lean.Omega.Coeffs} :
    Nat.le (Omega.List.length (Omega.List.map f xs)) (Omega.List.length xs) :=
  Omega.List.rec (motive := fun ys => Nat.le (Omega.List.length (Omega.List.map f ys)) (Omega.List.length ys))
    (Omega.Nat.le_refl 0) (fun _ _ ih => Omega.Nat.succ_le_succ ih) xs

port_proof Lean.Omega.Coeffs.map_length using coeffMapLength
port_proof Lean.Omega.Coeffs.dot_nil_right by_constructive_casts
port_proof Lean.Omega.Coeffs.get_nil by_constructive_casts
port_proof Lean.Omega.Coeffs.dot_neg_left by_constructive_casts
