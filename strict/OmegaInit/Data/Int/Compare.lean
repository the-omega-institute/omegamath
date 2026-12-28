/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Jeremy Avigad, Mario Carneiro, Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Ord.Basic
public import OmegaInit.Data.Order.ClassesExtra
import all OmegaInit.Data.Ord.Basic
import OmegaInit.Data.Int.Order

namespace Omega.Int
public protected theorem lt_or_eq_of_le {n m : Int} (h : Int.le n m) : Or (Int.lt n m) (Eq n m) :=
  (Int.lt_trichotomy n m).elim Or.inl fun choice =>
    choice.elim Or.inr fun gt => False.elim (Int.not_lt.mpr h gt)
end Omega.Int

port_proof Int.compare_eq_ite_lt by_constructive_casts
port_proof Int.compare_eq_ite_le by_constructive_casts
port_proof Int.compare_swap by_constructive_casts
port_proof Int.compare_eq_eq by_constructive_casts
port_proof Int.compare_eq_lt by_constructive_casts
port_proof Int.compare_eq_gt by_constructive_casts
port_alternative_proof Int.compare_ne_gt from OmegaChecks.InitPort.Alternatives.Compare
port_alternative_proof Int.compare_ne_lt from OmegaChecks.InitPort.Alternatives.Compare
port_proof Int.isLE_compare by_constructive_casts
port_proof Int.isGE_compare by_constructive_casts
port_proof Int.instLawfulOrderOrd by_constructive_casts

attribute [instance] Omega.Int.instLawfulOrderOrd
