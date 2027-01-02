/-
Copyright (c) 2025 Lean FRO, LLC. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module
prelude
public import OmegaInit.Grind.Module.Basic
public import OmegaInit.Data.Order.Classes
import OmegaInit.Data.Order.Lemmas
import OmegaInit.Grind.Ordered.Order
import OmegaInit.Data.Int.Order
import OmegaInit.Data.Nat.Order
import OmegaInit.Data.Nat.Lemmas

port_prop_record Lean.Grind.OrderedAdd
port_prop_record Lean.Grind.ExistsAddOfLT

namespace Omega.Lean.Grind.OrderedAdd
open _root_.Omega.Std AddCommMonoid
variable {M : Type u} [LE M] [IsPreorder M] [AddCommMonoid M] [OrderedAdd M]

public theorem add_le_right_iff {a b : M} (c : M) :
    Iff (LE.le a b) (LE.le (Add.add c a) (Add.add c b)) :=
  (add_le_left_iff c).trans (Iff.of_eq (congr (congrArg LE.le (add_comm a c)) (add_comm b c)))

end Omega.Lean.Grind.OrderedAdd

port_proof Lean.Grind.OrderedAdd.add_le_left
port_proof Lean.Grind.OrderedAdd.add_le_right
namespace Omega.Lean.Grind.OrderedAdd
open _root_.Omega.Std
variable {M : Type u} [LE M] [IsPreorder M] [AddCommMonoid M] [OrderedAdd M]

public theorem add_le_add {a b c d : M} (hab : LE.le a b) (hcd : LE.le c d) :
    LE.le (Add.add a c) (Add.add b d) :=
  IsPreorder.le_trans _ _ _ (add_le_right a hcd) (add_le_left hab d)

end Omega.Lean.Grind.OrderedAdd

port_proof Lean.Grind.OrderedAdd.add_lt_left by_constructive_casts
port_proof Lean.Grind.OrderedAdd.add_lt_right by_constructive_casts
port_proof Lean.Grind.OrderedAdd.add_lt_left_iff by_constructive_casts
port_proof Lean.Grind.OrderedAdd.add_lt_add by_constructive_casts
port_alternative_proof Lean.Grind.OrderedAdd.neg_le_iff from OmegaChecks.InitPort.Alternatives.GrindRing
port_proof Lean.Grind.OrderedAdd.le_neg_iff by_constructive_casts
port_proof Lean.Grind.OrderedAdd.sub_nonneg_iff by_constructive_casts
port_alternative_proof Lean.Grind.OrderedAdd.neg_lt_iff from OmegaChecks.InitPort.Alternatives.GrindRing
port_proof Lean.Grind.OrderedAdd.lt_neg_iff by_constructive_casts
port_proof Lean.Grind.OrderedAdd.neg_pos_iff by_constructive_casts
port_proof Lean.Grind.OrderedAdd.sub_pos_iff by_constructive_casts
port_proof Lean.Grind.OrderedAdd.neg_nonneg_iff by_constructive_casts

port_proof Lean.Grind.OrderedAdd.nsmul_le_nsmul by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Lean.Grind.OrderedAdd.zsmul_nonpos from OmegaChecks.InitPort.Alternatives.GrindRing by_constructive_rules keeping_private_names
port_proof Lean.Grind.OrderedAdd.add_lt_right_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.OrderedAdd.nsmul_lt_nsmul_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.OrderedAdd.nsmul_nonneg by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Lean.Grind.OrderedAdd.zsmul_nonneg.match_1_1 keeping_private_names
port_proof Lean.Grind.OrderedAdd.zsmul_nonneg by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Lean.Grind.OrderedAdd.zsmul_pos_iff from OmegaChecks.InitPort.Alternatives.GrindRing by_constructive_rules keeping_private_names
port_alternative_proof Lean.Grind.OrderedAdd.zsmul_neg_iff from OmegaChecks.InitPort.Alternatives.GrindRing by_constructive_rules keeping_private_names
port_proof Lean.Grind.OrderedAdd.nsmul_le_nsmul_of_le_of_le_of_nonneg by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.OrderedAdd.nsmul_pos_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.OrderedAdd.zsmul_le_zsmul by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.OrderedAdd.zsmul_le_zsmul_of_le_of_le_of_nonneg_of_nonneg by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.OrderedAdd.zsmul_lt_zsmul_iff by_constructive_rules keeping_private_names with_pinned_visibility
