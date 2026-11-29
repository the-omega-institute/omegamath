/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus Himmel
-/
module

prelude
public import OmegaInit.Data.Iterators.Combinators.FilterMap
public import OmegaInit.Data.Iterators.Consumers.Collect

/- Open: Std.Iter.toStringList and Std.Iter.toStringArray accept arbitrary iterators.
On finite inputs each emitted item contributes one string. On a bounded simulation of
a program, a total output length agreeing at every finite iterator would bound its halting
time whenever it halts. The pinned-Mathlib theorems not_computable_string_list_length and
not_computable_string_array_size in OmegaChecks.InitInventory.CollectorHalting establish
this obstruction for total computable observations of the original two interfaces.
The logical question for implementations without a computability hypothesis remains open. -/
