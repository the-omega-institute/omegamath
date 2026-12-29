/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julia Markus Himmel
-/
module

prelude
public import OmegaInit.Data.ToString.Extra
import all OmegaInit.Data.Int.Repr
import OmegaInit.Data.Int.Order
import OmegaInit.Data.Int.LemmasAux

port_private_declaration Int.repr.match_1.eq_1 by_reflexivity
port_private_declaration Int.repr.match_1.eq_2 by_reflexivity
port_private_declaration Int.repr.match_1.splitter keeping_private_names
port_private_declaration Int.repr.eq_1 by_reflexivity exposing_proof
port_private_declaration Int.repr.eq_2 by_reflexivity exposing_proof
attribute [backward_defeq] Omega.Int.repr.eq_1
attribute [backward_defeq] Omega.Int.repr.eq_2

port_proof Int.repr_eq_ite by_constructive_rules
port_proof Int.repr_eq_if by_constructive_rules
port_deprecation Int.repr_eq_if
port_proof Int.toString_eq_repr by_reflexivity
attribute [simp] Omega.Int.toString_eq_repr
