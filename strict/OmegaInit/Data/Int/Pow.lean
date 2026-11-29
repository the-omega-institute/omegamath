/-
Copyright (c) 2016 Jeremy Avigad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Avigad, Deniz Aydin, Floris van Doorn, Mario Carneiro
-/
module
prelude
public import OmegaInit.Data.Int.Basic
import OmegaInit.Data.Int.Order
import OmegaInit.Data.Int.Lemmas
import OmegaInit.Data.Nat.Lemmas

port_proof Int.natCast_pow by_reflexivity
port_proof Int.negSucc_pow by_reflexivity
port_alternative_proof Int.pow_zero from OmegaChecks.InitPort.Alternatives.Integer
port_alternative_proof Int.pow_succ from OmegaChecks.InitPort.Alternatives.Integer

port_proof Int.pow_nonneg by_constructive_casts

port_proof Int.toNat_pow_of_nonneg by_constructive_rules
