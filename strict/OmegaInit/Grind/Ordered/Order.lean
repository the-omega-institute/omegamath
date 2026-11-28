/-
Copyright (c) 2025 Lean FRO, LLC. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module
prelude
public import OmegaInit.Data.Order.Classes
import OmegaInit.Data.Order.Lemmas

port_proof Lean.Grind.Preorder.le_of_lt
namespace Omega.Lean.Grind.Preorder

public theorem lt_irrefl {α : Type u} [LE α] [LT α] [Std.LawfulOrderLT α] (a : α) :
    Not (LT.lt a a) :=
  fun h => let pair := (Std.LawfulOrderLT.lt_iff a a).mp h; pair.2 pair.1

end Omega.Lean.Grind.Preorder
port_proof Lean.Grind.Preorder.ne_of_lt
port_proof Lean.Grind.Preorder.ne_of_gt
port_proof Lean.Grind.Preorder.lt_of_lt_of_le by_constructive_casts
port_proof Lean.Grind.Preorder.lt_of_le_of_lt by_constructive_casts
port_proof Lean.Grind.Preorder.lt_trans
port_proof Lean.Grind.Preorder.not_ge_of_lt
port_proof Lean.Grind.Preorder.not_gt_of_lt
port_alternative_proof Lean.Grind.LinearOrder.lt_of_not_le from OmegaChecks.InitPort.Alternatives.GrindRing

/- Open at the original types. PartialOrder.le_iff_lt_or_eq and LinearOrder.trichotomy
decide whether arbitrary endpoints are equal. LinearOrder.le_of_not_lt eliminates
double negation for equality of arbitrary endpoints. The reductions use the induced
linear order on a two-endpoint subtype in InitInventory.AbstractOrder. -/
