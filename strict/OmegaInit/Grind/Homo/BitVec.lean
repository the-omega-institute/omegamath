/-
Copyright (c) 2026 Andres Erbsen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andres Erbsen, Leonardo de Moura
-/
module
prelude
public import OmegaInit.Data.BitVec.Bootstrap
public import OmegaInit.Data.BitVec.Lemmas
public import OmegaInit.Data.BitVec.Bitblast

port_proof Lean.Grind.BitVec.toNat_OfNat_ofNat by_reflexivity
port_proof Lean.Grind.BitVec.neg_two_pow_le_two_mul_toInt by_constructive_rules
port_proof Lean.Grind.BitVec.two_mul_toInt_lt_two_pow by_constructive_rules

port_grind_hom_rules

/- The pinned homomorphism engine applies propext to the following equivalences
when registering equalities of propositions. These rewrite proofs require that axiom.
  BitVec.toNat_eq
  BitVec.le_def
  BitVec.lt_def
  BitVec.sle_iff_toInt_le
  BitVec.slt_iff_toInt_lt -/
