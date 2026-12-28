/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Iterators.Basic

port_native_records Std.IterM.Partial
port_definition Std.IterM.Partial.ctorIdx with_native_code
port_definition Std.IterM.Partial.noConfusionType
port_definition Std.IterM.Partial.noConfusion
port_definition Std.IterM.Partial.mk.noConfusion
port_proof Std.IterM.Partial.mk.inj
port_definition Std.IterM.Partial._sizeOf_1
port_structural_code Std.IterM.Partial._sizeOf_1 on_arg 6 using
  fun {_ _ _} [_] [_] [_] x => Omega.Nat.add (Omega.Nat.succ Omega.Nat.zero) (Omega.Std.IterM._sizeOf_1 x.it)
port_definition Std.IterM.Partial._sizeOf_inst with_native_code
port_proof Std.IterM.Partial.mk.sizeOf_spec
port_definition Std.IterM.allowNontermination with_native_code
port_deprecation Std.IterM.allowNontermination

/- Std.IterM.Partial.mk.injEq equates the proposition that two wrapped iterators are equal
with equality of their fields. The .mk.inj rule above proves the forward implication.
Congruence of .mk proves the converse. An equality of the propositions remains open. -/
