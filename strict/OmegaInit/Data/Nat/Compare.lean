/-
Copyright (c) 2016 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Jeremy Avigad, Mario Carneiro
-/
module
prelude
public import OmegaInit.Data.Order.ClassesExtra
import all OmegaInit.Data.Ord.Basic
import OmegaInit.Data.Nat.Lemmas

port_proof Nat.compare_eq_ite_lt by_constructive_casts
port_proof Nat.compare_eq_ite_le by_constructive_casts
port_proof Nat.compare_swap by_constructive_casts
port_proof Nat.compare_eq_eq by_constructive_casts
port_proof Nat.compare_eq_lt by_constructive_casts
port_proof Nat.compare_eq_gt by_constructive_casts
port_alternative_proof Nat.compare_ne_gt from OmegaChecks.InitPort.Alternatives.Compare
port_alternative_proof Nat.compare_ne_lt from OmegaChecks.InitPort.Alternatives.Compare
port_proof Nat.isLE_compare by_constructive_casts
port_proof Nat.isGE_compare by_constructive_casts
port_proof Nat.instLawfulOrderOrd by_constructive_casts

attribute [instance] Omega.Nat.instLawfulOrderOrd

public section
namespace Nat
export _root_.Omega.Nat (compare_eq_ite_lt compare_eq_ite_le compare_swap compare_eq_eq compare_eq_lt compare_eq_gt
  compare_ne_gt compare_ne_lt isLE_compare isGE_compare instLawfulOrderOrd)
end Nat
