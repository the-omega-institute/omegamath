/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Markus Himmel
-/
module

prelude
public import OmegaInit.Data.String.Defs
public import OmegaInit.Data.Order.Classes
import OmegaInit.Omega

namespace Omega.String.Slice.Pos

public instance instTransLe {s : Omega.String.Slice} :
    Omega.Trans (α := Omega.String.Slice.Pos s) Omega.LE.le Omega.LE.le Omega.LE.le :=
  ⟨fun h₁ h₂ => Omega.Nat.le_trans h₁ h₂⟩

public instance instLawfulOrderLT {s : Omega.String.Slice} :
    Omega.Std.LawfulOrderLT (Omega.String.Slice.Pos s) :=
  ⟨fun _ _ => ⟨fun h => ⟨Omega.Nat.le_of_lt h, Omega.Nat.not_le_of_lt h⟩,
    fun h => Omega.Nat.lt_of_not_le h.right⟩⟩

end Omega.String.Slice.Pos
