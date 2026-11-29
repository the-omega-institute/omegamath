/-
Copyright (c) 2025 Lean FRO, LLC. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

prelude
public import OmegaInit.Grind.Ordered.Ring
public import OmegaInit.GrindInstances.Ring.Int
import OmegaInit.Data.Int.Order

port_proof Lean.Grind.instIsLinearOrderInt by_constructive_casts
attribute [instance] Omega.Lean.Grind.instIsLinearOrderInt
namespace Omega.Lean.Grind

private theorem integerLT : Std.LawfulOrderLT Int :=
  { lt_iff := fun _ _ => Int.lt_iff_le_and_not_ge }

end Omega.Lean.Grind

port_proof Lean.Grind.instLawfulOrderLTInt using Omega.Lean.Grind.integerLT
attribute [instance] Omega.Lean.Grind.instLawfulOrderLTInt

namespace Omega.Lean.Grind

public instance instOrderedAddInt : OrderedAdd Int :=
  OrderedAdd.mk (fun {_ _} c => Iff.intro (fun h => Int.add_le_add_right h c) Int.le_of_add_le_add_right)

public instance instOrderedRingInt : OrderedRing Int where
  zero_lt_one := Int.zero_lt_one
  mul_lt_mul_of_pos_left := Int.mul_lt_mul_of_pos_left
  mul_lt_mul_of_pos_right := Int.mul_lt_mul_of_pos_right

end Omega.Lean.Grind
