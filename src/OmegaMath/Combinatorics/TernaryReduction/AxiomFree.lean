/-
Copyright (c) 2027 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Combinatorics.TernaryReduction
public import OmegaInit.Data.Fin.Lemmas

/-!
The permanent and determinant coefficients on the existing three-site tensors
agree modulo two. This finite certificate uses their canonical definitions
directly, independently of the axiom dependencies of the general reduction proof.
-/

noncomputable section
@[expose] public section

set_option genInjectivity false
set_option warningAsError true

namespace Omega.TernaryReduction.AxiomFree

local instance : DecidableEq F2 := F2.decEq

/-- All 27 canonical permanent/determinant coefficient pairs agree in the binary field. -/
theorem permDet (i j k : Fin 3) :
    Eq (reduce (Perm3 i j k)) (reduce (Det3 i j k)) := by
  have certificate : ∀ a b c : Fin 3,
      Eq (reduce (Perm3 a b c)) (reduce (Det3 a b c)) :=
    Omega.of_decide_eq_true rfl
  exact certificate i j k

end Omega.TernaryReduction.AxiomFree
