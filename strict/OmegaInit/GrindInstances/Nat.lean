/-
Copyright (c) 2025 Lean FRO, LLC. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module
prelude
public import OmegaInit.Grind.Ordered.Module
import OmegaInit.Data.Nat.Basic

port_proof Lean.Grind.instAddRightCancelNat
attribute [instance] Omega.Lean.Grind.instAddRightCancelNat
namespace Omega.Lean.Grind

public instance instExistsAddOfLTNat : ExistsAddOfLT Nat :=
  ExistsAddOfLT.mk (fun {a b} h => Exists.intro (Nat.sub b a)
    (And.intro (Nat.zero_lt_sub_of_lt h) (Nat.add_sub_of_le (Nat.le_of_lt h)).symm))

end Omega.Lean.Grind
