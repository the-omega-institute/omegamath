/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Ord.Basic
import OmegaInit.Data.Bool

port_native_records Std.LawfulOrderOrd
namespace Omega.Std.LawfulOrderOrd

public theorem isLE_compare_eq_false {α : Type u} [Ord α] [LE α] [LawfulOrderOrd α] {a b : α} :
    Iff (Eq (Ordering.isLE (Ord.compare a b)) Bool.false) (Not (LE.le a b)) :=
  Iff.intro
    (fun h le => Bool.eq_false_iff.mp h ((isLE_compare a b).mpr le))
    (fun h => Bool.eq_false_iff.mpr fun le => h ((isLE_compare a b).mp le))

public theorem isGE_compare_eq_false {α : Type u} [Ord α] [LE α] [LawfulOrderOrd α] {a b : α} :
    Iff (Eq (Ordering.isGE (Ord.compare a b)) Bool.false) (Not (LE.le b a)) :=
  Iff.intro
    (fun h le => Bool.eq_false_iff.mp h ((isGE_compare a b).mpr le))
    (fun h => Bool.eq_false_iff.mpr fun le => h ((isGE_compare a b).mp le))

end Omega.Std.LawfulOrderOrd

port_definition Std.LawfulOrderCmp
