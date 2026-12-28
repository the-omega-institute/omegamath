/-
Copyright (c) 2026 Andres Erbsen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andres Erbsen, Leonardo de Moura
-/
module
prelude
public import OmegaInit.Data.Fin.Lemmas
public import OmegaInit.Data.Fin.Bitwise

port_proof Lean.Grind.Fin.eq_iff_val_eq by_constructive_rules
port_proof Lean.Grind.Fin.val_ite by_constructive_rules
port_proof Lean.Grind.Fin.val_OfNat_ofNat by_reflexivity

port_grind_hom_rules

/- The pinned homomorphism engine applies propext to the following equivalences
when registering equalities of propositions. These rewrite proofs require that axiom.
  Fin.le_def
  Fin.lt_def
  Lean.Grind.Fin.eq_iff_val_eq -/
