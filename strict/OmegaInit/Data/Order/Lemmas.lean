/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Order.Classes

port_proof Std.instIrreflOfAsymm
port_proof Std.lt_iff_le_and_not_ge
port_alternative_proof Std.lt_of_le_of_ne from OmegaChecks.InitPort.Alternatives.Order
port_proof Std.instReflLeOfIsPreorder
port_proof Std.instTotalLeOfIsLinearPreorder

namespace Omega.Std

/- The strict kernel can use this reflexivity proof directly.
The upstream propositional simp registration generates an equality with True. -/
public theorem le_refl {α : Type u} [LE α] [Refl (LE.le : α → α → Prop)] (a : α) :
    LE.le a a := Refl.refl a

end Omega.Std

port_proof Std.le_antisymm
port_proof Std.le_total
port_definition Std.instTransLeOfIsPreorder
port_proof Std.le_trans
port_proof Std.instTransLtOfLeOfLawfulOrderLT._proof_1 by_constructive_casts
port_definition Std.instTransLtOfLeOfLawfulOrderLT
port_proof Std.instAntisymmLeOfIsPartialOrder

attribute [instance] Omega.Std.instIrreflOfAsymm Omega.Std.instAntisymmLeOfIsPartialOrder
  Omega.Std.instTransLeOfIsPreorder Omega.Std.instReflLeOfIsPreorder
  Omega.Std.instTotalLeOfIsLinearPreorder Omega.Std.instTransLtOfLeOfLawfulOrderLT

port_proof Std.min_eq_or
port_proof Std.max_eq_or
port_proof Std.le_min_iff
port_proof Std.max_le_iff

port_proof Std.Total.rel_of_not_rel_swap
port_proof Std.le_of_not_ge
port_proof Std.not_le_of_gt
port_proof Std.min_eq_ite by_constructive_casts
port_proof Std.max_eq_ite by_constructive_casts

/- Open: Classical.Order.instMin, instMax and instBEq compute different Bool results
on true and false for the two constant relations True and False. Lean erases the relation
in each of those three clients. Classical.Order.instLawfulOrderBEq requires the same
two different results of any proposed BEq constructor. In Init.Data.Order.LemmasExtra,
Classical.Order.instOrd also distinguishes the two constant relations, while
Classical.Order.instLawfulOrderOrd distinguishes two total test relations via isLE_compare.
See ClassicalOrderDecisions in OmegaChecks.InitInventory.Order for the pinned observations and compiled clients. -/

port_proof Std.le_of_lt
port_proof Std.lt_of_le_of_lt by_constructive_casts
port_proof Std.lt_of_lt_of_le by_constructive_casts
