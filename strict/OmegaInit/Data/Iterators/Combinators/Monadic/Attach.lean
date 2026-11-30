/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Iterators.Consumers.Monadic.Loop

port_native_records Std.Iterators.Types.Attach
attribute [unbox] Omega.Std.Iterators.Types.Attach

port_proof InvImage.eq_1
port_proof Std.IterM.finitelyManySkips.congr_simp
port_proof Std.IterM.finitelyManySteps.congr_simp
port_proof Nat.lt_wfRel.eq_1
port_proof Std.Iterators.Types.Attach.mk.congr_simp
port_definition Std.IterM.attachWith with_native_code with_pinned_visibility
port_definition Std.Iterators.Types.Attach.ctorIdx with_native_code with_pinned_visibility
port_private_declaration Std.Iterators.Types.Attach.instFinitenessRelation._proof_1
port_private_declaration Std.Iterators.Types.Attach.instProductivenessRelation._proof_1
port_private_declaration Std.Iterators.Types.Attach.Monadic.modifyStep.match_1
port_definition Std.Iterators.Types.Attach._sizeOf_1 with_pinned_visibility
port_structural_code Std.Iterators.Types.Attach._sizeOf_1 on_arg 10 using
  fun {_ _ _ _ _} [_] [_] [_] [_] x => Omega.Nat.add (Omega.Nat.succ Omega.Nat.zero) (Omega.Std.IterM._sizeOf_1 x.inner)
port_private_declaration Std.Iterators.Types.Attach.Monadic.modifyStep._proof_1
port_private_declaration Std.Iterators.Types.Attach.Monadic.modifyStep._proof_3
port_private_declaration Std.Iterators.Types.Attach.Monadic.modifyStep._proof_2
port_definition Std.Iterators.Types.Attach.noConfusionType with_pinned_visibility
port_definition Std.Iterators.Types.Attach._sizeOf_inst with_native_code with_pinned_visibility
port_definition Std.Iterators.Types.Attach.Monadic.modifyStep with_native_code with_pinned_visibility
port_definition Std.Iterators.Types.Attach.noConfusion with_pinned_visibility
port_proof Std.Iterators.Types.Attach.mk.sizeOf_spec
port_proof Std.Iterators.Types.Attach.instIterator._proof_1
port_private_declaration Std.Iterators.Types.Attach.Monadic.modifyStep.eq_3
port_private_declaration Std.Iterators.Types.Attach.Monadic.modifyStep.eq_1
port_private_declaration Std.Iterators.Types.Attach.Monadic.modifyStep.eq_2
port_definition Std.Iterators.Types.Attach.mk.noConfusion with_pinned_visibility
port_definition Std.Iterators.Types.Attach.instIterator with_native_code with_pinned_visibility
port_proof Std.Iterators.Types.Attach.mk.inj
port_alternative_definition Std.Iterators.Types.Attach.instProductivenessRelation from OmegaChecks.InitPort.Alternatives.IteratorAttach
port_alternative_definition Std.Iterators.Types.Attach.instFinitenessRelation from OmegaChecks.InitPort.Alternatives.IteratorAttach
port_proof Std.Iterators.Types.Attach.instProductive
port_proof Std.Iterators.Types.Attach.instFinite

attribute [instance] Omega.Std.Iterators.Types.Attach.instIterator Omega.Std.Iterators.Types.Attach.instFinite Omega.Std.Iterators.Types.Attach.instProductive
attribute [always_inline, inline] Omega.Std.Iterators.Types.Attach.Monadic.modifyStep Omega.Std.IterM.attachWith
attribute [simp] Omega.Std.Iterators.Types.Attach.mk.sizeOf_spec

/- Attach.mk.injEq identifies propositions. Attach.mk.inj supplies the forward implication.
Attach.instIteratorLoop selects the default consumer even when the inner iterator can run forever.
A total replacement agreeing on finite identity-monad inputs with the true predicate implies LPO
by OmegaChecks.InitBoundaries.Collector.limitedOmniscienceFromAttachLoop. -/

namespace Omega.Std.Iterators.Types
/-- Traverse a finite Attach iterator with its termination witness. -/
public instance (priority := 100) Attach._finiteIteratorLoop.{w,w',x,x'}
    {α β : Type w} {m : Type w → Type w'} [Monad m] {n : Type x → Type x'} [Monad n]
    {P : β → Prop} [Iterator α m β] [Finite (Attach α m P) m] :
    IteratorLoop (Attach α m P) m n :=
  let loop {σ δ : Type _} {m : Type _ → Type _} {n : Type _ → Type _}
      [Iterator σ m δ] [Finite σ m] [Monad n] : IteratorLoop σ m n := {
    forIn := fun liftStep acc p it init =>
      IterM.DefaultConsumers.forIn'.wf liftStep acc p IteratorLoop.wellFounded_of_finite
        it init _ (fun _ h => h) }
  loop
end Omega.Std.Iterators.Types

/- Open constructor proposition equalities at their pinned types.
Std.Iterators.Types.Attach.mk.injEq.
The strict .inj declarations have the pinned types. Both implications of each listed equality are
checked by hasStrictConstructorIff. -/
