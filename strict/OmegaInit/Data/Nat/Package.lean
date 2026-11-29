/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julia M. Himmel
-/
module

prelude
public import OmegaInit.Data.Order.PackageFactories
import OmegaInit.Data.Nat.Order
import OmegaInit.Data.Nat.Compare

port_proof Nat.instLawfulOrderBEq by_constructive_rules keeping_private_names with_pinned_visibility
attribute [instance] Omega.Nat.instLawfulOrderBEq

namespace Nat
export _root_.Omega.Nat (instLawfulOrderBEq)
end Nat
