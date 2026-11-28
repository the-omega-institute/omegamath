/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Order.ClassesExtra
public import OmegaInit.Data.Order.Classes

port_definition LE.ofOrd with_native_code
port_definition LT.ofOrd with_native_code

namespace Omega.Std

public theorem isLE_compare {α : Type u} [Ord α] [LE α] [LawfulOrderOrd α] {a b : α} :
    Iff (Eq (Ordering.isLE (Ord.compare a b)) Bool.true) (LE.le a b) := LawfulOrderOrd.isLE_compare a b

public theorem isGE_compare {α : Type u} [Ord α] [LE α] [LawfulOrderOrd α] {a b : α} :
    Iff (Eq (Ordering.isGE (Ord.compare a b)) Bool.true) (LE.le b a) := LawfulOrderOrd.isGE_compare a b

end Omega.Std
