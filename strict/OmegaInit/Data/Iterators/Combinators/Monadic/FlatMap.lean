/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Iterators.Combinators.Monadic.FilterMap
import OmegaInit.Data.Option.Lemmas

port_native_records Std.Iterators.Types.Flatten
port_private_declaration Std.IterM.flattenAfter
port_private_declaration Std.Iterators.Types.Flatten.instFinitenessRelation.match_1
port_private_declaration Std.Iterators.Types.Flatten.ProductiveRel
port_private_declaration Std.Iterators.Types.Flatten.productiveRel_of_right₂
port_definition Std.Iterators.Types.Flatten.noConfusionType with_pinned_visibility
port_definition Std.Iterators.Types.Flatten.noConfusion with_pinned_visibility
port_definition Std.Iterators.Types.Flatten.mk.noConfusion with_pinned_visibility
port_private_declaration Std.Iterators.Types.Flatten.Rel
port_private_declaration Std.Iterators.Types.Flatten.rel_of_right₂
port_inductive Std.Iterators.Types.Flatten.IsPlausibleStep
port_definition Std.Iterators.Types.Flatten.instIterator.match_3 with_native_code with_pinned_visibility
port_definition Std.Iterators.Types.Flatten.instIterator.match_1 with_native_code with_pinned_visibility
port_definition Std.Iterators.Types.Flatten.instIterator.match_5 with_native_code with_pinned_visibility
port_definition Std.Iterators.Types.Flatten.instIterator with_native_code with_pinned_visibility
port_private_declaration Std.Iterators.Types.Flatten.instFinitenessRelation._proof_1
port_private_declaration Std.Iterators.Types.Flatten.rel_of_left
port_private_declaration Std.Iterators.Types.Flatten.rel_of_right₁
port_private_declaration Std.Iterators.Types.Flatten.instFinitenessRelation._proof_2
port_private_declaration Std.Iterators.Types.Flatten.instFinitenessRelation
port_proof Std.Iterators.Types.Flatten.instFinite
port_private_declaration Std.Iterators.Types.Flatten.instProductivenessRelation._proof_1
port_private_declaration Std.Iterators.Types.Flatten.productiveRel_of_right₁
port_private_declaration Std.Iterators.Types.Flatten.productiveRel_of_left
port_private_declaration Std.Iterators.Types.Flatten.instProductivenessRelation._proof_2
port_private_declaration Std.Iterators.Types.Flatten.instProductivenessRelation
port_proof Std.Iterators.Types.Flatten.instProductive
port_definition Std.IterM.flatMapAfterM with_native_code with_pinned_visibility
port_definition Std.IterM.flatMapM with_native_code with_pinned_visibility
port_private_declaration Std.Iterators.Types.Flatten.ext.match_1
port_proof Std.Iterators.Types.Flatten.ext
port_proof Std.Iterators.Types.Flatten.ext_iff
port_definition Std.Iterators.Types.Flatten.ctorIdx with_native_code with_pinned_visibility
port_definition Std.Iterators.Types.Flatten._sizeOf_1 with_pinned_visibility
port_structural_code Std.Iterators.Types.Flatten._sizeOf_1 on_arg 9 using
  @fun α α₂ β m sα sα₂ sβ sm x =>
    let inner := @Omega.Std.IterM._sizeOf_inst α₂ m β sα₂ sm sβ
    Omega.Nat.add (Omega.Nat.add (Omega.Nat.succ Omega.Nat.zero)
      (@Omega.Std.IterM._sizeOf_1 α m _ sα sm inner x.it₁))
      (Omega.Option.casesOn (motive := fun _ => Omega.Nat) x.it₂ (Omega.Nat.succ Omega.Nat.zero)
        (fun it => Omega.Nat.add (Omega.Nat.succ Omega.Nat.zero) (@Omega.Std.IterM._sizeOf_1 α₂ m β sα₂ sm sβ it)))
port_definition Std.Iterators.Types.Flatten._sizeOf_inst with_native_code with_pinned_visibility
port_definition Std.IterM.flatMapAfter with_native_code with_pinned_visibility
port_definition Std.IterM.flatMap with_native_code with_pinned_visibility
port_proof Std.Iterators.Types.Flatten.mk.inj
port_proof Std.Iterators.Types.Flatten.mk.sizeOf_spec

attribute [instance] Omega.Std.Iterators.Types.Flatten.instIterator Omega.Std.Iterators.Types.Flatten.instFinite
attribute [inline] Omega.Std.IterM.flatMap Omega.Std.IterM.flatMapAfter Omega.Std.IterM.flatMapM Omega.Std.IterM.flatMapAfterM

/- Std.Iterators.Types.Flatten.mk.injEq equates propositions. The constructive
constructor rule is Std.Iterators.Types.Flatten.mk.inj.
Std.Iterators.Types.Flatten.instIteratorLoop uses the unrestricted default
loop. Agreement with its behavior on finite input gives limited omniscience
by OmegaChecks.InitBoundaries.Collector.limitedOmniscienceFromFlattenLoop. -/
