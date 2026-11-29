/-
Copyright (c) 2026 Andres Erbsen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andres Erbsen, Leonardo de Moura
-/
module
prelude
public import OmegaInit.Data.UInt.Lemmas

port_proof Lean.Grind.UInt32.toBitVec_OfNat_ofNat by_reflexivity
port_proof Lean.Grind.UInt32.toBitVec_ofNat by_reflexivity
port_proof Lean.Grind.UInt32.toNat_eq_toBitVec_toNat by_reflexivity

port_grind_hom_rules
