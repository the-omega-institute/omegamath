/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Iterators.Combinators.Attach
import all OmegaInit.Data.Iterators.Combinators.Attach
import all OmegaInit.Data.Iterators.Combinators.Monadic.Attach
public import OmegaInit.Data.Iterators.Lemmas.Consumers.Collect
public import OmegaInit.Data.Array.Attach
public import OmegaInit.Data.Iterators.Consumers.Loop
import OmegaInit.Data.Iterators.Lemmas.Combinators.Monadic.Attach
import OmegaInit.Data.Iterators.Lemmas.Consumers.Loop

port_proof Std.Iter.attachWith.congr_simp by_constructive_rules keeping_private_names
port_proof Std.Iter.unattach_eq_toIter_unattach_toIterM by_reflexivity

/- The pinned statements use an unrestricted collector, index lookup or loop instance.
The generated strict product checks the corresponding finite or productive specialization.
Std.Iter.count_attachWith
Std.Iter.length_attachWith
Std.Iter.toArray_attachWith
Std.Iter.toListRev_attachWith
Std.Iter.toList_attachWith
Std.Iter.unattach_toArray_attachWith
Std.Iter.unattach_toListRev_attachWith
Std.Iter.unattach_toList_attachWith
-/
