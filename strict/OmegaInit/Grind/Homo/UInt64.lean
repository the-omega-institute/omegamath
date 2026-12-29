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

port_proof Lean.Grind.UInt64.toBitVec_OfNat_ofNat by_reflexivity
port_proof Lean.Grind.UInt64.toBitVec_ofNat by_reflexivity
port_proof Lean.Grind.UInt64.toNat_eq_toBitVec_toNat by_reflexivity

port_grind_hom_rules

/- The pinned homomorphism engine applies propext to the following equivalences
when registering equalities of propositions. These rewrite proofs require that axiom.
  UInt64.eq_iff_toBitVec_eq
  UInt64.le_iff_toBitVec_le
  UInt64.lt_iff_toBitVec_lt -/
