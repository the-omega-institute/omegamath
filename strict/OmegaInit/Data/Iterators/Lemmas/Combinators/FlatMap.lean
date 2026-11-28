/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Iterators.Basic

port_definition Std.Iter.step_flatMapAfterM.match_1 with_native_code
port_definition Std.Iter.step_flatMapAfterM.match_3 with_native_code
port_definition Std.Iter.step_flatMapAfterM.match_5 with_native_code
port_definition Std.Iter.step_flatMapAfter.match_1 with_native_code
port_definition Std.Iter.toList_flatMapAfterM.match_1 with_native_code

/- The following step equations specialize the source iterator to Id but allow an
arbitrary lawful target monad. The filled inner iterator case reduces by
reflexivity. The zero-axiom proof of the initial case remains open.
Std.Iter.step_flatMapAfterM
Std.Iter.step_flatMapM
-/

/- The four pure collection statements contain the unrestricted collectors in
their types. The finite reformulations are checked by the Init port.
Std.Iter.toList_flatMap
Std.Iter.toList_flatMapAfter
Std.Iter.toArray_flatMap
Std.Iter.toArray_flatMapAfter
-/

/- These effectful collection statements also refer to unrestricted collectors.
A proof of the corresponding interaction on finite input remains open.
Std.Iter.toArray_flatMapAfterM
Std.Iter.toArray_flatMapM
Std.Iter.toList_flatMapAfterM
Std.Iter.toList_flatMapM
-/

/- The original defining equations unfold the unrestricted collecting loop.
Std.Iter.toArray.eq_1
Std.Iter.toList.eq_1
-/
