/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module
prelude
public import OmegaInit.Data.Nat.Lemmas
import OmegaInit.Data.Nat.Mod
import OmegaInit.Data.Nat.Div.Lemmas
import OmegaInit.WF

namespace Omega.Nat
private theorem powModHalves (_m _b e : Nat) (h : Not (Eq e 0)) :
    Nat.lt (Nat.div e 2) e := Nat.div_lt_self (Nat.pos_of_ne_zero h) Nat.one_lt_two
end Omega.Nat

port_proof Nat.powMod._unary._proof_1 using Omega.Nat.powModHalves
port_definition Nat.powMod._unary with_native_code

namespace Omega.Nat
@[expose, extern "omega_word_Nat_powMod"]
public def powMod (b e m : @& Nat) : Nat := powMod._unary m (PSigma.mk b e)
end Omega.Nat

port_proof Nat.powMod._unary.eq_def by_pointwise_recursion
port_proof Nat.powMod._unary.induct_unfolding by_constructive_casts
port_proof Nat.powMod.induct_unfolding by_constructive_casts exposing_proof
port_proof Nat.powMod.eq_def by_constructive_casts
port_alternative_proof Nat.powMod_def from OmegaChecks.InitPort.Alternatives.NatPowMod
port_proof Nat.powMod_zero by_constructive_casts
port_proof Nat.powMod_succ by_constructive_casts

public section
namespace Nat
export _root_.Omega.Nat (powMod powMod_def powMod_zero powMod_succ)
end Nat
