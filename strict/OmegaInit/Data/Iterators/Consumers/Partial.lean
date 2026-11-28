/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Iterators.Basic

port_native_records Std.Iter.Partial
port_definition Std.Iter.Partial.ctorIdx with_native_code
port_definition Std.Iter.Partial.noConfusionType
port_definition Std.Iter.Partial.noConfusion
port_definition Std.Iter.Partial.mk.noConfusion
port_proof Std.Iter.Partial.mk.inj
port_definition Std.Iter.Partial._sizeOf_1
port_structural_code Std.Iter.Partial._sizeOf_1 on_arg 4 using
  fun {_ _} [_] [_] x => Omega.Nat.add (Omega.Nat.succ Omega.Nat.zero) (Omega.Std.Iter._sizeOf_1 x.it)
port_definition Std.Iter.Partial._sizeOf_inst with_native_code
port_proof Std.Iter.Partial.mk.sizeOf_spec
port_definition Std.Iter.allowNontermination with_native_code

/- Std.Iter.Partial.mk.injEq equates the proposition that two wrapped iterators are equal
with equality of their fields. The .mk.inj rule above proves the forward implication.
Congruence of .mk proves the converse. An equality of the propositions remains open. -/
