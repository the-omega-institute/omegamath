/-
Copyright (c) 2026 Andres Erbsen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andres Erbsen, Leonardo de Moura
-/
module
prelude
public import OmegaInit.Data.Nat.Lemmas
public import OmegaInit.Data.Nat.Bitwise.Lemmas
public import OmegaInit.Data.Int.Lemmas
public import OmegaInit.Data.Int.Order
public import OmegaInit.Data.Int.LemmasAux
public import OmegaInit.Data.Int.Pow
public import OmegaInit.Data.Int.Bitwise.Lemmas
public import OmegaInit.Data.Int.DivMod.Bootstrap
public import OmegaInit.Data.Int.DivMod.Lemmas

port_proof Lean.Grind.Int.emod_mul_emod by_constructive_rules
port_proof Lean.Grind.Int.mul_emod_emod by_constructive_rules

port_grind_hom_rules

/- The pinned homomorphism engine applies propext to the following equivalences
when registering equalities of propositions. These rewrite proofs require that axiom.
  Nat.testBit_one_eq_true_iff_self_eq_zero -/
