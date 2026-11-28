/-
Copyright (c) 2025 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
public import OmegaInit.Prelude
public import OmegaInit.Data.Order.Classes
public import OmegaInit.Data.Cast
import OmegaInit.Data.Int.LemmasAux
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

/- The original le_of_not_lt_k specializes at universe zero to excluded middle, as
shown by WeakRingComparison.offsetExcludedMiddle. The zero offset recovers double-negation
stability of comparisons in any linearly preordered ring. -/
