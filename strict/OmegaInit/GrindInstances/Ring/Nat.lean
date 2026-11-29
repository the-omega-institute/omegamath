/-
Copyright (c) 2025 Lean FRO, LLC. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

prelude
public import OmegaInit.Grind.Ordered.Ring
import OmegaInit.Data.Nat.Lemmas

port_proof Lean.Grind.instCommSemiringNat._proof_1 by_reflexivity
port_proof Lean.Grind.instCommSemiringNat._proof_2 by_reflexivity
port_proof Lean.Grind.instCommSemiringNat._proof_3 by_reflexivity
port_proof Lean.Grind.instCommSemiringNat._proof_4 by_reflexivity
port_proof Lean.Grind.instCommSemiringNat._proof_5 by_reflexivity
port_definition Lean.Grind.instCommSemiringNat with_native_code by_constructive_casts with_pinned_visibility
attribute [instance] Omega.Lean.Grind.instCommSemiringNat

namespace Omega.Lean.Grind

private theorem grindNatPreorder : Std.IsPreorder Nat :=
  { le_refl := Nat.le_refl, le_trans := fun _ _ _ => Nat.le_trans }

private theorem grindNatComparison : Std.LawfulOrderLT Nat :=
  { lt_iff := fun _ _ => Iff.intro (fun h => ⟨Nat.le_of_lt h, Nat.not_le_of_lt h⟩)
      (fun p => Nat.lt_of_not_ge p.2) }

end Omega.Lean.Grind

port_proof Lean.Grind.instIsPreorderNat using Omega.Lean.Grind.grindNatPreorder
port_proof Lean.Grind.instLawfulOrderLTNat using Omega.Lean.Grind.grindNatComparison
attribute [instance] Omega.Lean.Grind.instIsPreorderNat Omega.Lean.Grind.instLawfulOrderLTNat

namespace Omega.Lean.Grind

public instance instOrderedRingNat : OrderedRing Nat where
  add_le_left_iff _ := Nat.add_le_add_iff_right.symm
  zero_lt_one := Nat.zero_lt_one
  mul_lt_mul_of_pos_left := Nat.mul_lt_mul_of_pos_left
  mul_lt_mul_of_pos_right := Nat.mul_lt_mul_of_pos_right

end Omega.Lean.Grind
port_proof Lean.Grind.instIsCharPNatOfNat by_constructive_casts
port_proof Lean.Grind.instNoNatZeroDivisorsNat by_constructive_casts

attribute [instance] Omega.Lean.Grind.instIsCharPNatOfNat Omega.Lean.Grind.instNoNatZeroDivisorsNat
