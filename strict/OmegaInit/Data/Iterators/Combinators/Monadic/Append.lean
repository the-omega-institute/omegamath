/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Iterators.Consumers.Monadic.Loop
import OmegaInit.SimpLemmas
import OmegaInit.Data.Option.Lemmas

port_private_declaration Std.Iterators.Types.Append.instFinitenessRelation.match_1
port_inductive Std.Iterators.Types.Append
port_definition Std.Iterators.Types.Append.instIterator.match_1 with_native_code with_pinned_visibility
port_definition Std.IterM.Intermediate.appendSnd with_native_code with_pinned_visibility
port_definition Std.Iterators.Types.Append.ctorElimType with_pinned_visibility
port_definition Std.IterM.append with_native_code with_pinned_visibility
port_inductive Std.Iterators.Types.Append.PlausibleStep
port_definition Std.Iterators.Types.Append._sizeOf_1 with_pinned_visibility
port_structural_code Std.Iterators.Types.Append._sizeOf_1 on_arg 9 using
  fun {_ _ _ _} [_] [_] [_] [_] s =>
    Omega.Std.Iterators.Types.Append.casesOn (motive := fun _ => Omega.Nat) s
      (fun a b => Omega.Nat.add (Omega.Nat.add (Omega.Nat.succ Omega.Nat.zero) (Omega.Std.IterM._sizeOf_1 a))
        (Omega.Std.IterM._sizeOf_1 b))
      (fun b => Omega.Nat.add (Omega.Nat.succ Omega.Nat.zero) (Omega.Std.IterM._sizeOf_1 b))
port_definition Std.Iterators.Types.Append.noConfusionType with_pinned_visibility
port_private_declaration Std.Iterators.Types.Append.Rel.match_1
port_definition Std.Iterators.Types.Append.instIterator.match_3 with_native_code with_pinned_visibility
port_definition Std.Iterators.Types.Append.ctorIdx with_native_code with_pinned_visibility
port_definition Std.Iterators.Types.Append._sizeOf_inst with_native_code with_pinned_visibility
port_definition Std.Iterators.Types.Append.noConfusion with_pinned_visibility
port_private_declaration Std.Iterators.Types.Append.instProductivenessRelation._proof_1
port_definition Std.Iterators.Types.Append.Rel with_pinned_visibility
port_definition Std.Iterators.Types.Append.ProductiveRel with_pinned_visibility
port_private_declaration Std.Iterators.Types.Append.instFinitenessRelation._proof_1
port_definition Std.Iterators.Types.Append.instIterator with_native_code with_pinned_visibility
port_definition Std.Iterators.Types.Append.ctorElim with_native_code with_pinned_visibility
port_proof Std.Iterators.Types.Append.snd.sizeOf_spec
port_proof Std.Iterators.Types.Append.fst.sizeOf_spec
port_definition Std.Iterators.Types.Append.fst.noConfusion with_pinned_visibility
port_definition Std.Iterators.Types.Append.snd.noConfusion with_pinned_visibility
port_proof Std.Iterators.Types.Append.rel_of_fst
port_proof Std.Iterators.Types.Append.rel_of_snd
port_proof Std.Iterators.Types.Append.rel_fstDone
port_proof Std.Iterators.Types.Append.productiveRel_of_fst
port_proof Std.Iterators.Types.Append.productiveRel_fstDone
port_proof Std.Iterators.Types.Append.productiveRel_of_snd
port_definition Std.Iterators.Types.Append.fst.elim with_native_code with_pinned_visibility
port_definition Std.Iterators.Types.Append.snd.elim with_native_code with_pinned_visibility
port_proof Std.Iterators.Types.Append.fst.inj
port_proof Std.Iterators.Types.Append.snd.inj
port_private_declaration Std.Iterators.Types.Append.instFinitenessRelation._proof_2
port_private_declaration Std.Iterators.Types.Append.instProductivenessRelation._proof_2
port_definition Std.Iterators.Types.Append.instFinitenessRelation with_native_code with_pinned_visibility
port_private_declaration Std.Iterators.Types.Append.instProductivenessRelation
port_proof Std.Iterators.Types.Append.instFinite
port_proof Std.Iterators.Types.Append.instProductive

attribute [instance] Omega.Std.Iterators.Types.Append.instIterator Omega.Std.Iterators.Types.Append.instFinite Omega.Std.Iterators.Types.Append.instProductive
attribute [inline] Omega.Std.IterM.append Omega.Std.IterM.Intermediate.appendSnd
attribute [inline] Omega.Std.Iterators.Types.Append.instIterator
attribute [simp] Omega.Std.Iterators.Types.Append.fst.sizeOf_spec Omega.Std.Iterators.Types.Append.snd.sizeOf_spec

/- Append.fst.injEq and Append.snd.injEq identify propositions. Their .inj rules give
the constructor implications. A total Append.instIteratorLoop agreeing on finite identity-monad
inputs implies LPO by OmegaChecks.InitBoundaries.Collector.limitedOmniscienceFromAppendLoop. -/

/- Open constructor proposition equalities at their pinned types.
Std.Iterators.Types.Append.fst.injEq, Std.Iterators.Types.Append.snd.injEq.
The strict .inj declarations have the pinned types. Both implications of each listed equality are
checked by hasStrictConstructorIff. -/
