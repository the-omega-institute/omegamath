/-
Copyright (c) 2024 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Hendrix
-/
module
prelude
public import OmegaInit.Data.Fin.Basic
import OmegaInit.PropLemmas
import OmegaInit.Data.Nat.Lemmas
import OmegaInit.WF

port_private_declaration Fin.hIterateFrom._unary._proof_1
port_private_declaration Fin.hIterateFrom._unary._proof_2
port_private_declaration Fin.hIterateFrom._unary._proof_3
port_definition Fin.hIterateFrom._unary with_native_code
port_definition Fin.hIterateFrom with_native_code
port_definition Fin.hIterate with_native_code
port_proof cast.congr_simp by_constructive_casts
port_proof Fin.hIterateFrom.congr_simp by_constructive_casts
port_private_declaration Fin.hIterateFrom._unary.eq_def by_pointwise_recursion
port_private_declaration Fin.hIterateFrom._proof_1
port_private_declaration Fin.hIterateFrom.eq_def with_private_proofs Fin.hIterateFrom._unary.eq_def
port_alternative_proof Fin.hIterate_elim from OmegaChecks.InitPort.Alternatives.Fin with_private_proofs Fin.hIterateFrom.eq_def
port_proof Fin.hIterate_eq by_constructive_casts

namespace Omega.cast
export _root_.cast (congr_simp)
end Omega.cast
