/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
import all OmegaInit.Data.Array.Lemmas
import all OmegaInit.Data.List.Lemmas
import all OmegaInit.Data.Iterators.Lemmas.Consumers.Collect
import all OmegaInit.Data.Iterators.Lemmas.Consumers.Loop
import all OmegaInit.Data.Iterators.Lemmas.Basic
import all OmegaInit.Data.Iterators.Lemmas.Combinators.Monadic.Attach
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

port_finite_proof Std.Iter.unattach_toList_attachWith from OmegaChecks.InitPort.Alternatives.Collect
port_finite_proof Std.Iter.toList_attachWith
port_finite_proof Std.Iter.toArray_attachWith
port_finite_proof Std.Iter.toListRev_attachWith
port_finite_proof Std.Iter.length_attachWith
port_finite_proof Std.Iter.unattach_toListRev_attachWith
port_finite_proof Std.Iter.unattach_toArray_attachWith
port_finite_definition Std.Iter.count_attachWith

/- Std.Iter.toArray_attachWith._simp_1_1 equates propositions using propext. -/

attribute [cbv_eval] Omega.Std.Iter.toList_attachWith Omega.Std.Iter.toArray_attachWith
port_direct_simp_rules
port_deprecation Std.Iter.count_attachWith
