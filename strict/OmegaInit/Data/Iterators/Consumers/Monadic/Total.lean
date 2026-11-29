/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Iterators.Basic

port_native_records Std.IterM.Total
port_definition Std.IterM.Total.ctorIdx with_native_code
port_definition Std.IterM.Total.noConfusionType
port_definition Std.IterM.Total.noConfusion
port_definition Std.IterM.Total.mk.noConfusion
port_proof Std.IterM.Total.mk.inj
port_definition Std.IterM.Total._sizeOf_1
port_structural_code Std.IterM.Total._sizeOf_1 on_arg 6 using
  fun {_ _ _} [_] [_] [_] x => Omega.Nat.add (Omega.Nat.succ Omega.Nat.zero) (Omega.Std.IterM._sizeOf_1 x.it)
port_definition Std.IterM.Total._sizeOf_inst with_native_code
port_proof Std.IterM.Total.mk.sizeOf_spec
port_definition Std.IterM.ensureTermination with_native_code

/- Std.IterM.Total.mk.injEq equates the proposition that two wrapped iterators are equal
with equality of their fields. The .mk.inj rule above proves the forward implication.
Congruence of .mk proves the converse. An equality of the propositions remains open. -/
