/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
import OmegaInit.PropLemmas
public import OmegaInit.Data.Order.Factories
import all OmegaInit.Data.Order.Factories
public import OmegaInit.Data.Order.Classes
import OmegaInit.SimpLemmas

port_proof Std.instIrreflOfAsymm
port_alternative_proof Std.instReflOfTotal from OmegaChecks.InitPort.Alternatives.Order
port_proof Std.lt_iff_le_and_not_ge
port_alternative_proof Std.lt_of_le_of_ne from OmegaChecks.InitPort.Alternatives.Order
port_proof Std.instReflLeOfIsPreorder
port_proof Std.instTotalLeOfIsLinearPreorder

namespace Omega.Std

/- The strict kernel can use this reflexivity proof directly.
The upstream propositional simp registration generates an equality with True. -/
public theorem le_refl {α : Type u} [LE α] [Refl (LE.le : α → α → Prop)] (a : α) :
    LE.le a a := Refl.refl a

public theorem beq_iff_le_and_ge {α : Type u} [BEq α] [LE α] [LawfulOrderBEq α]
    {a b : α} : Iff (Eq (BEq.beq a b) Bool.true) (And (LE.le a b) (LE.le b a)) :=
  LawfulOrderBEq.beq_iff_le_and_ge a b

end Omega.Std

port_proof Std.le_antisymm
port_proof Std.le_total
port_definition Std.instTransLeOfIsPreorder
port_proof Std.le_trans
port_proof Std.instTransLtOfLeOfLawfulOrderLT._proof_1 by_constructive_casts
port_definition Std.instTransLtOfLeOfLawfulOrderLT
port_proof Std.instAntisymmLeOfIsPartialOrder

attribute [instance] Omega.Std.instIrreflOfAsymm Omega.Std.instReflOfTotal Omega.Std.instAntisymmLeOfIsPartialOrder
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

/- Open: Classical.Order.instMin, instMax and instBEq require distinct Boolean results
on the arguments true and false for the two constant relations True and False.
Classical.Order.instLawfulOrderBEq forces these distinct results of any proposed BEq
operation. The compiled clients erase the relation. These official declarations have
no native implementations. See OmegaChecks.InitBoundaries.ClassicalOrderDecisions. -/

port_proof Std.le_of_lt
port_proof Std.lt_of_le_of_lt by_constructive_casts
port_proof Std.lt_of_lt_of_le by_constructive_casts

/- The original Std.lt_max_iff and Std.min_lt_iff are each equivalent at every universe
to weak excluded middle, ∀ p : Prop, ¬p ∨ ¬¬p. A total comparison identifies strict order
with failure of the reverse comparison. The bound law turns the latter into failure of
a conjunction. The reverse reductions use a total comparison on lifted predicates.
See AbstractOrder.PredicateBounds.ltMaxIffWeakMiddle and minLTIffWeakMiddle. -/
port_proof Std.not_le by_constructive_rules with_pinned_visibility

port_proof Std.instAsymmLtOfLawfulOrderLT by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.lt_irrefl by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.ne_of_lt by_constructive_rules keeping_private_names with_pinned_visibility

port_proof Std.left_le_max by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.right_le_max by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.max_eq_of_maxOfLe by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.lawfulOrderSup_maxOfLe by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.lawfulOrderLeftLeaningMin_minOfLe by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.instLawfulOrderLeftLeaningMaxOfIsLinearOrderOfLawfulOrderSup by_constructive_rules keeping_private_names with_pinned_visibility
attribute [instance] Omega.Std.instLawfulOrderLeftLeaningMaxOfIsLinearOrderOfLawfulOrderSup

port_proof Std.instIdempotentOpMaxOfMaxEqOr by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.instIdempotentOpMinOfMinEqOr by_constructive_rules keeping_private_names with_pinned_visibility

port_definition Classical.Order.instLT with_native_code keeping_private_names with_pinned_visibility
port_proof Classical.Order.instLawfulOrderLT by_constructive_rules keeping_private_names with_pinned_visibility

port_proof Std.LawfulOrderLeftLeaningMin.of_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.instLawfulOrderLeftLeaningMin by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.LawfulOrderLeftLeaningMax.of_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.instLawfulOrderLeftLeaningMax by_constructive_rules keeping_private_names with_pinned_visibility

port_proof Std.not_lt_of_ge by_constructive_rules keeping_private_names with_pinned_visibility
