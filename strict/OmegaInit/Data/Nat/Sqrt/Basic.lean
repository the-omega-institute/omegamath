/-
Copyright (c) 2016 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Jeremy Avigad, Mario Carneiro
-/
module
prelude
public import OmegaInit.Data.Nat.Log2
public import OmegaInit.Data.Nat.Bitwise.Basic
import OmegaInit.Data.Nat.Lemmas
import OmegaInit.WF

port_proof Nat.sqrt.iter._proof_1
port_definition Nat.sqrt.iter with_native_code
port_proof Nat.sqrt.iter.eq_def by_pointwise_recursion
port_definition Nat.sqrt with_native_code
port_proof dite.congr_simp

public section
namespace Nat
export _root_.Omega.Nat (sqrt)
end Nat
namespace Omega.dite
export _root_.dite (congr_simp)
end Omega.dite
