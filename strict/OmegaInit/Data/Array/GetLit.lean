/-
Copyright (c) 2018 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/

module
prelude
public import OmegaInit.GetElem
import OmegaInit.Data.Array.Basic

port_proof Array.getLit._proof_1 by_constructive_casts
port_definition Array.getLit with_native_code
port_proof Array.extLit by_constructive_casts
port_definition Array.toListLitAux.match_1 with_native_code
port_proof Array.toListLitAux._proof_1 by_constructive_casts
port_proof Array.toListLitAux._proof_2 by_constructive_casts
port_definition Array.toListLitAux._f
port_definition Array.toListLitAux
port_structural_code Array.toListLitAux on_arg 5
port_proof Array.toArrayLit._proof_1 by_constructive_casts
port_definition Array.toArrayLit with_native_code
port_proof List.drop.eq_1 by_reflexivity exposing_proof
port_proof List.drop.eq_2 by_reflexivity exposing_proof
port_proof List.drop.eq_3 by_reflexivity exposing_proof
port_proof List.drop.eq_def by_constructive_casts exposing_proof
port_proof Array.toListLitAux.eq_1 by_reflexivity exposing_proof
port_proof Array.toListLitAux.eq_2 by_reflexivity exposing_proof
port_proof Array.toListLitAux.eq_def by_constructive_casts exposing_proof
port_proof Array.toArrayLit.eq_1 by_reflexivity exposing_proof
port_alternative_proof Array.toArrayLit_eq from OmegaChecks.InitPort.Alternatives.ArrayLiterals
port_proof Array.getLit.congr_simp by_constructive_casts exposing_proof
port_proof Array.toListLitAux.congr_simp by_constructive_casts exposing_proof
port_congr_kinds Array.getLit.congr_simp
port_congr_kinds Array.toListLitAux.congr_simp

port_equation_metadata Array.getLit
port_equation_metadata Array.toListLitAux.match_1
port_equation_metadata Array.toListLitAux

attribute [backward_defeq] Omega.Array.toListLitAux.eq_1 Omega.Array.toListLitAux.eq_2
  Omega.Array.toArrayLit.eq_1 Omega.List.drop.eq_1 Omega.List.drop.eq_2 Omega.List.drop.eq_3
