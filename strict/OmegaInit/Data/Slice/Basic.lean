/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Core
public import OmegaInit.SizeOf

port_native_records Std.Slice
port_definition Std.Slice.noConfusionType
port_definition Std.Slice.noConfusion
port_definition Std.Slice.mk.noConfusion
port_proof Std.Slice.mk.inj
port_definition Std.Slice.ctorIdx with_native_code
port_definition Std.Slice._sizeOf_1 with_pinned_visibility
port_definition Std.Slice._sizeOf_inst with_pinned_visibility
attribute [instance] Omega.Std.Slice._sizeOf_inst
port_proof Std.Slice.mk.sizeOf_spec by_reflexivity

port_definition Std.Slice.Self.eq._autoParam with_pinned_visibility
port_native_records Std.Slice.Self

/- Open constructor proposition equalities at their pinned types.
Std.Slice.mk.injEq.
The strict .inj declarations have the pinned types. Both implications of each listed equality are
checked by hasStrictConstructorIff. -/
