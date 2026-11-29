/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julia Markus Himmel
-/
module

prelude
public import OmegaInit.Data.Iterators.Combinators.Monadic.FilterMap
public import OmegaInit.Data.String.Basic
import OmegaInit.Data.String.Slice

/- Open at the original unrestricted iterator types.
For Std.Iter.joinString, render each emitted element as one character. On every
finite iterator, the length of the joined string then equals its output count.
For Std.Iter.intercalateString the same equation holds with the empty separator.
On the iterators for bounded evaluations of a partial recursive program, computing
these lengths would decide halting at each fixed input. The pinned-Mathlib proofs
not_computable_join_string_length and not_computable_intercalate_string_length in
OmegaChecks.InitInventory.CollectorHalting apply to total computable observations.
Existence of a closed kernel implementation without that hypothesis remains open. -/
