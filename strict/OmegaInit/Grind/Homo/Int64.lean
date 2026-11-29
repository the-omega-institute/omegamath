/-
Copyright (c) 2026 Andres Erbsen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andres Erbsen, Leonardo de Moura
-/
module
prelude
public import OmegaInit.Data.UInt.Lemmas
public import OmegaInit.Data.SInt.Basic

port_proof Lean.Grind.Int64.toInt_eq_toBitVec_toInt by_constructive_rules

port_grind_hom_rules
