/-
Copyright (c) 2026 Andres Erbsen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andres Erbsen, Leonardo de Moura
-/
module
prelude
public import OmegaInit.Data.UInt.Lemmas
public import OmegaInit.Data.UInt.Bitwise
public import OmegaInit.Data.SInt.Lemmas
public import OmegaInit.Data.SInt.Bitwise

port_proof Lean.Grind.Int16.toInt_eq_toBitVec_toInt by_constructive_rules

port_grind_hom_rules

/- The pinned homomorphism engine applies propext to the following equivalences
when registering equalities of propositions. These rewrite proofs require that axiom.
  Int16.eq_iff_toBitVec_eq
  Int16.le_iff_toInt_le
  Int16.lt_iff_toInt_lt -/
