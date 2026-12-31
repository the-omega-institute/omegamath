/-
Copyright (c) 2025 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
public import OmegaInit.Grind.Ordered.Ring
public import OmegaInit.Prelude
public import OmegaInit.Data.Order.Classes
public import OmegaInit.Data.Cast
import OmegaInit.Data.Int.LemmasAux
import OmegaInit.Data.Int.Order
import OmegaInit.Data.Int.Lemmas
import OmegaInit.Grind.Ordered.Order

port_proof Lean.Grind.Order.eq_mp
port_proof Lean.Grind.Order.eq_mp_not by_constructive_casts
port_proof Lean.Grind.Order.eq_trans_true by_constructive_casts
port_proof Lean.Grind.Order.eq_trans_false by_constructive_casts
port_proof Lean.Grind.Order.eq_trans_true' by_constructive_casts
port_proof Lean.Grind.Order.eq_trans_false' by_constructive_casts
port_proof Lean.Grind.Order.le_of_eq_1 by_constructive_casts
port_proof Lean.Grind.Order.le_of_eq_2 by_constructive_casts
port_proof Lean.Grind.Order.le_of_not_le by_constructive_casts

namespace Omega.Lean.Grind.Order

public theorem lt_of_not_le {α : Type u} [LE α] [LT α] [Std.LawfulOrderLT α]
    [Std.IsLinearPreorder α] {a b : α} : Not (LE.le a b) → LT.lt b a :=
  fun h => (Std.LawfulOrderLT.lt_iff b a).mpr (And.intro (le_of_not_le h) h)

end Omega.Lean.Grind.Order

port_proof Lean.Grind.Order.eq_of_le_of_le by_constructive_casts
port_proof Lean.Grind.Order.le_trans by_constructive_casts
port_proof Lean.Grind.Order.lt_trans by_constructive_casts
port_proof Lean.Grind.Order.le_lt_trans by_constructive_casts
port_proof Lean.Grind.Order.lt_le_trans by_constructive_casts
port_proof Lean.Grind.Order.lt_unsat by_constructive_casts
port_proof Lean.Grind.Order.of_natCast_eq by_constructive_casts
port_proof Lean.Grind.Order.nat_eq by_constructive_casts
port_proof Lean.Grind.Order.of_nat_eq by_constructive_casts

/- Open original comparisons in Lean.Grind.Order. At universe zero, le_of_not_lt
implies excluded middle (GrindOrder.excludedMiddleFromComparison), and le_of_not_lt_k
is equivalent to it (WeakRingComparison.offsetExcludedMiddle). Specializing the
offset to zero recovers double-negation stability of comparisons in every linearly
preordered ring.

OrderTags.weakRefl and weakOfStrict show that le_eq_true and le_eq_true_of_lt
are each equivalent at universe zero to identifying every inhabited proposition
with True. The four rules lt_eq_false, le_eq_false_of_lt, lt_eq_false_of_lt and
lt_eq_false_of_le are each equivalent to identifying every refuted proposition
with False, as shown by OrderTags.strictRefl, weakOfReverseStrict,
strictOfReverseStrict and strictOfReverseWeak.

The integer-offset rules le_eq_true_k, lt_eq_true_k, le_eq_true_of_le_k,
le_eq_true_of_lt_k, lt_eq_true_of_lt_k and lt_eq_true_of_le_k identify an order
proposition with True. The rules le_eq_false_k, lt_eq_false_k, le_eq_false_of_le_k,
lt_eq_false_of_le_k, lt_eq_false_of_lt_k and le_eq_false_of_lt_k identify one
with False. Their original proposition equalities remain open. -/

port_alternative_proof Lean.Grind.Order.int_lt from OmegaChecks.InitPort.Alternatives.GrindOrder by_constructive_rules keeping_private_names

port_proof Lean.Grind.Order.eq_of_le_of_le_0 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.Order.le_of_eq_1_k by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.Order.le_of_eq_2_k by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.Order.le_of_offset_eq_1_k by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.Order.le_of_offset_eq_2_k by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.Order.lt_of_not_le_k by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Lean.Grind.Order.le_lt_trans_k._simp_1_1 by_constructive_rules keeping_private_names
port_proof Lean.Grind.Order.le_lt_trans_k by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Lean.Grind.Order.le_trans_k._simp_1_1 by_constructive_rules keeping_private_names
port_proof Lean.Grind.Order.le_trans_k by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Lean.Grind.Order.lt_le_trans_k._simp_1_1 by_constructive_rules keeping_private_names
port_proof Lean.Grind.Order.lt_le_trans_k by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Lean.Grind.Order.lt_trans_k._simp_1_1 by_constructive_rules keeping_private_names
port_proof Lean.Grind.Order.lt_trans_k by_constructive_rules keeping_private_names with_pinned_visibility
