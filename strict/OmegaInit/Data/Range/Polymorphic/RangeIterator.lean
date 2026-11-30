/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Range.Polymorphic.PRange
public import OmegaInit.Data.Iterators.Consumers.Monadic.Access
public import OmegaInit.Data.Iterators.Consumers.Monadic.Loop

port_native_records Std.Rxc.Iterator
port_native_records Std.Rxo.Iterator
port_native_records Std.Rxi.Iterator

attribute [unbox] Omega.Std.Rxc.Iterator Omega.Std.Rxo.Iterator Omega.Std.Rxi.Iterator

/- Std.Rxc.Iterator.instIteratorLoop.loop.eq_1
Std.Rxi.Iterator.instIteratorLoop.loop.eq_1
Std.Rxo.Iterator.instIteratorLoop.loop.eq_1
The equation contains the unrestricted WellFounded.extrinsicFix₃ before applying any termination
premise. The operator supplies Classical.choice. Specializing the Rxc loop to its terminating
implementation gives propositional agreement, but its equation does not reduce by reflexivity. -/

/- Open constructor proposition equalities at their pinned types.
Std.Rxc.Iterator.mk.injEq, Std.Rxi.Iterator.mk.injEq, Std.Rxo.Iterator.mk.injEq.
The strict .inj declarations have the pinned types. Both implications of each listed equality are
checked by hasStrictConstructorIff. -/
