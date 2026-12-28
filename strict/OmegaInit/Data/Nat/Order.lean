/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Nat.Basic
public import OmegaInit.Data.Order.Classes
import OmegaInit.Data.Nat.MinMax

namespace Omega.Nat

public instance instIsLinearOrder : Std.IsLinearOrder Nat where
  le_refl := Nat.le_refl
  le_trans := fun _ _ _ => Nat.le_trans
  le_antisymm := fun _ _ => Nat.le_antisymm
  le_total := Nat.le_total

public instance instLawfulOrderLT : Std.LawfulOrderLT Nat where
  lt_iff _ _ := Iff.intro
    (fun lt => And.intro (Nat.le_of_lt lt) (Nat.not_le_of_lt lt))
    (fun h => Nat.lt_of_not_ge h.right)

public instance instLawfulOrderMin : Std.LawfulOrderMin Nat where
  min_eq_or a b := (Nat.le_total a b).elim
    (fun h => Or.inl (Nat.min_eq_left h)) (fun h => Or.inr (Nat.min_eq_right h))
  le_min_iff _ _ _ := Nat.le_min

public instance instLawfulOrderMax : Std.LawfulOrderMax Nat where
  max_eq_or a b := (Nat.le_total a b).elim
    (fun h => Or.inr (Nat.max_eq_right h)) (fun h => Or.inl (Nat.max_eq_left h))
  max_le_iff _ _ _ := Nat.max_le

end Omega.Nat

public section
namespace Nat
export _root_.Omega.Nat (instIsLinearOrder instLawfulOrderLT instLawfulOrderMax instLawfulOrderMin)
end Nat
