/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus Himmel
-/
module

prelude
public import OmegaInit.Data.Iterators.Combinators.FilterMap
public import OmegaInit.Data.Iterators.Consumers.Collect

namespace Omega.Std.Iter

/-- Collect the rendered elements in order using the iterator's finiteness proof. -/
@[inline] public def _finiteToStringList {α β : Type} [Iterator α Id β] [ToString β]
    (it : Iter (α := α) β) [Iterators.Finite α Id] : List String :=
  List.map ToString.toString (Iter.Total.toList ⟨it⟩)

/-- Collect the rendered elements into an array using the iterator's finiteness proof. -/
@[inline] public def _finiteToStringArray {α β : Type} [Iterator α Id β] [ToString β]
    (it : Iter (α := α) β) [Iterators.Finite α Id] : Array String :=
  Array.map ToString.toString (Iter.Total.toArray ⟨it⟩)

end Omega.Std.Iter

/- Open: Std.Iter.toStringList and Std.Iter.toStringArray accept arbitrary iterators.
On finite inputs each emitted item contributes one string. On a bounded simulation of
a program, a total output length agreeing at every finite iterator would bound its halting
time whenever it halts. The pinned-Mathlib theorems not_computable_string_list_length and
not_computable_string_array_size in OmegaChecks.InitInventory.CollectorHalting establish
this obstruction for total computable observations of the original two interfaces.
The logical question for implementations without a computability hypothesis remains open. -/
