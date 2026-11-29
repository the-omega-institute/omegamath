/-
Copyright (c) 2024 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Mario Carneiro
-/
module
prelude
public import OmegaInit.SimpLemmas

port_proof if_true
port_proof if_false
port_proof ite_id by_finite_cases
port_proof apply_dite by_finite_cases
port_proof apply_ite by_finite_cases
port_proof dite_eq_ite by_reflexivity
port_proof dif_eq_if by_reflexivity
port_proof ite.congr_simp by_constructive_casts
port_congr_kinds ite.congr_simp
port_definition «tacticBy_cases_:_» with_native_code
