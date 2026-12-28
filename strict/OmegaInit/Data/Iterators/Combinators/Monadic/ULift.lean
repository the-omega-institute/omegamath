/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Iterators.Consumers.Monadic.Loop

port_definition Std.Iterators.ULiftT with_pinned_visibility
port_definition Std.Iterators.ULiftT.run with_native_code with_pinned_visibility
port_definition Std.Iterators.instMonadULiftT with_native_code with_pinned_visibility
port_proof Std.Iterators.ULiftT.run_pure
port_proof Std.Iterators.ULiftT.run_bind
port_proof Std.Iterators.ULiftT.run_map

port_native_records Std.Iterators.Types.ULiftIterator
port_definition Std.Iterators.Types.ULiftIterator.ctorIdx with_native_code with_pinned_visibility
port_definition Std.Iterators.Types.ULiftIterator.noConfusionType with_pinned_visibility
port_definition Std.Iterators.Types.ULiftIterator.noConfusion with_pinned_visibility
port_definition Std.Iterators.Types.ULiftIterator.mk.noConfusion with_pinned_visibility
port_proof Std.Iterators.Types.ULiftIterator.mk.inj
port_definition Std.Iterators.Types.ULiftIterator._sizeOf_1
port_structural_code Std.Iterators.Types.ULiftIterator._sizeOf_1 on_arg 9 using
  fun {_ _ _ _ _} [_] [_] [_] [_] x =>
    Omega.Nat.add (Omega.Nat.succ Omega.Nat.zero) (Omega.Std.IterM._sizeOf_1 x.inner)
port_definition Std.Iterators.Types.ULiftIterator._sizeOf_inst with_native_code
port_proof Std.Iterators.Types.ULiftIterator.mk.sizeOf_spec

port_definition Std.Iterators.Types.ULiftIterator.Monadic.modifyStep.match_1 with_native_code with_pinned_visibility
port_definition Std.Iterators.Types.ULiftIterator.Monadic.modifyStep with_native_code with_pinned_visibility
port_proof Std.Iterators.Types.ULiftIterator.instIterator._proof_1
port_definition Std.Iterators.Types.ULiftIterator.instIterator with_native_code with_pinned_visibility
port_private_declaration Std.Iterators.Types.ULiftIterator.instFinitenessRelation._proof_1
port_private_declaration Std.Iterators.Types.ULiftIterator.instFinitenessRelation._proof_2
port_private_declaration Std.Iterators.Types.ULiftIterator.instFinitenessRelation
port_proof Std.Iterators.Types.ULiftIterator.instFinite
port_private_declaration Std.Iterators.Types.ULiftIterator.instProductivenessRelation._proof_1
port_private_declaration Std.Iterators.Types.ULiftIterator.instProductivenessRelation._proof_2
port_private_declaration Std.Iterators.Types.ULiftIterator.instProductivenessRelation
port_proof Std.Iterators.Types.ULiftIterator.instProductive
port_definition Std.IterM.uLift with_native_code with_pinned_visibility

attribute [instance] Omega.Std.Iterators.instMonadULiftT
attribute [instance] Omega.Std.Iterators.Types.ULiftIterator.instIterator
attribute [instance] Omega.Std.Iterators.Types.ULiftIterator.instFinite
attribute [instance] Omega.Std.Iterators.Types.ULiftIterator.instProductive
attribute [simp] Omega.Std.Iterators.ULiftT.run_pure Omega.Std.Iterators.ULiftT.run_bind Omega.Std.Iterators.ULiftT.run_map
attribute [simp] Omega.Std.Iterators.Types.ULiftIterator.mk.sizeOf_spec
attribute [always_inline, inline] Omega.Std.Iterators.ULiftT.run Omega.Std.Iterators.Types.ULiftIterator.Monadic.modifyStep Omega.Std.IterM.uLift

/- Std.Iterators.instLawfulMonadULiftT remains open. Its original type is
equivalent to the three sequencing laws seqLeft_eq, seq_pure and seq_assoc for the
lifted operations. ULiftMonad.instanceIff constructs the other ten laws from the
base monad laws. ULiftMonad.lawfulOfBindCongr constructs the complete instance
when base bind respects pointwise equality of continuations. ULiftMonad.optionLawful
and ULiftMonad.exceptLawful supply that instance for Option and Except.

Std.Iterators.Types.ULiftIterator.instIteratorLoop uses the default loop on an iterator
without a finiteness assumption. Its original implementation remains open.

Std.Iterators.Types.ULiftIterator.mk.injEq requires equality of the two propositions.
The constructor's injection and congruence give the forward and reverse implications. -/

namespace Omega.Std.Iterators.Types
/-- Traverse a finite ULiftIterator iterator with its termination witness. -/
public instance (priority := 100) ULiftIterator._finiteIteratorLoop.{v,u,v',u',x,x'}
    {α : Type u} {m : Type u → Type u'} {n : Type (max u v) → Type v'} {β : Type u}
    {lift : ⦃γ : Type u⦄ → m γ → ULiftT.{v,u,v'} n γ} {o : Type x → Type x'}
    [Monad n] [Monad o] [Iterator α m β] [Finite (ULiftIterator α m n β lift) n] :
    IteratorLoop (ULiftIterator α m n β lift) n o :=
  let loop {σ δ : Type _} {m : Type _ → Type _} {n : Type _ → Type _}
      [Iterator σ m δ] [Finite σ m] [Monad n] : IteratorLoop σ m n := {
    forIn := fun liftStep acc p it init =>
      IterM.DefaultConsumers.forIn'.wf liftStep acc p IteratorLoop.wellFounded_of_finite
        it init _ (fun _ h => h) }
  loop
end Omega.Std.Iterators.Types
