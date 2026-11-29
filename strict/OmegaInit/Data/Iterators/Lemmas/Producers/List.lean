/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module

prelude
public import OmegaInit.Data.Iterators.Producers.List
public import OmegaInit.Data.Iterators.Consumers.Collect
import all OmegaInit.Data.Iterators.Consumers.Collect
import all OmegaInit.Data.Iterators.Consumers.Monadic.Total
import all OmegaInit.Data.Iterators.Producers.List
import all OmegaInit.Data.Iterators.Basic
import all OmegaInit.Control.Id
import OmegaInit.Control.Lawful.Basic
import OmegaInit.Data.Iterators.Lemmas.Consumers.Collect
import OmegaInit.Data.Iterators.Lemmas.Producers.Monadic.List

port_proof List.iter.eq_1 by_reflexivity with_pinned_visibility
port_proof Std.IterM.toIter.eq_1 by_reflexivity exposing_proof with_pinned_visibility
port_proof List.step_iter_nil by_constructive_rules with_pinned_visibility
port_proof List.step_iter_cons by_constructive_rules with_pinned_visibility

attribute [simp] Omega.List.step_iter_nil Omega.List.step_iter_cons

@[expose] public section

namespace Omega

attribute [local semireducible] Std.Iter.Total.toArray Std.Iter.Total.toList Std.Iter.Total.toListRev

/- The list producer is finite for every input. Its Total collectors give
the pinned public equations on this producer. The upstream grind patterns
index the unrestricted collectors, which have no strict declaration. -/
theorem List.toArray_iter {β : Type w} {l : List β} :
    Eq (Std.Iter.Total.toArray (Std.Iter.Total.mk (List.iter l))) (List.toArray l) :=
  @List.toArray_iterM Id _ _ β l

theorem List.toList_iter {β : Type w} {l : List β} :
    Eq (Std.Iter.Total.toList (Std.Iter.Total.mk (List.iter l))) l :=
  @List.toList_iterM Id _ β _ l

theorem List.toListRev_iter {β : Type w} {l : List β} :
    Eq (Std.Iter.Total.toListRev (Std.Iter.Total.mk (List.iter l))) (List.reverse l) :=
  @List.toListRev_iterM Id _ β _ l

end Omega

attribute [simp] Omega.List.toArray_iter Omega.List.toList_iter Omega.List.toListRev_iter
attribute [cbv_eval] Omega.List.toArray_iter Omega.List.toList_iter
