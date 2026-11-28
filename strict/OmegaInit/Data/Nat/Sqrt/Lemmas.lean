/-
Copyright (c) 2016 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Jeremy Avigad, Mario Carneiro
-/
module
prelude
public import OmegaInit.Data.Nat.Sqrt.Basic
import OmegaInit.Data.Nat.Bitwise.Lemmas
import OmegaInit.Data.Nat.Div.Lemmas
import OmegaInit.Data.Nat.Lemmas
import OmegaInit.Data.Nat.Mod

port_alternative_proof Nat.sqrt_le from OmegaChecks.InitPort.Alternatives.NatSqrt
port_alternative_proof Nat.lt_succ_sqrt from OmegaChecks.InitPort.Alternatives.NatSqrt
/- The strict module exports the pinned equation body. Registration of its upstream
`backward_defeq` tag is open in the strict module-surface checker. -/
port_proof Nat.sqrt.eq_1 by_reflexivity exposing_proof

public section
namespace Nat
export _root_.Omega.Nat (lt_succ_sqrt sqrt_le)
end Nat
