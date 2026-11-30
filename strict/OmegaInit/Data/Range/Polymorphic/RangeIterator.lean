/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
import OmegaInit.PropLemmas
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
premise. The operator supplies Classical.choice. The finite Rxc implementation exports its unfolding equation
using the bounded fix. The pinned equation still requires the unrestricted fix. -/

/- Open constructor proposition equalities at their pinned types.
Std.Rxc.Iterator.mk.injEq, Std.Rxi.Iterator.mk.injEq, Std.Rxo.Iterator.mk.injEq.
The strict .inj declarations have the pinned types. Both implications of each listed equality are
checked by hasStrictConstructorIff. -/

port_proof Std.Iter.toIterM.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.IterM.DefaultConsumers.forIn'.wf.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.IterM.IsPlausibleSkipSuccessorOf.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.IterM.Step.toPure.eq_1 by_constructive_rules exposing_proof keeping_private_names with_pinned_visibility
port_proof Std.IteratorLoop.rel.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Std.Rxc.Iterator.Monadic.step.match_1 by_constructive_rules keeping_private_names
port_definition Std.Rxc.Iterator.Monadic.step with_native_code keeping_private_names with_pinned_visibility
port_proof Std.Rxc.instIteratorIteratorIdOfUpwardEnumerableOfDecidableLE._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Std.Rxc.instIteratorIteratorIdOfUpwardEnumerableOfDecidableLE with_native_code keeping_private_names with_pinned_visibility
port_proof Std.Rxc.Iterator.Monadic.isPlausibleStep_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.Rxc.Iterator.Monadic.step_eq_step by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Std.Rxc.Iterator.ctorIdx with_native_code keeping_private_names with_pinned_visibility
port_definition Std.Rxc.Iterator.instIteratorAccess.match_1 with_native_code keeping_private_names with_pinned_visibility
port_definition Std.Rxc.Iterator.instIteratorLoop.loop.match_1 with_native_code keeping_private_names with_pinned_visibility
port_definition Std.Rxc.Iterator.instIteratorLoop.loop.match_3 with_native_code keeping_private_names with_pinned_visibility
port_definition Std.Rxc.Iterator.instIteratorLoop.match_1 with_native_code keeping_private_names with_pinned_visibility
port_proof Std.Rxc.Iterator.instLawfulDeterministicIterator by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Std.Rxc.Iterator.noConfusionType with_native_code keeping_private_names with_pinned_visibility
port_definition Std.Rxc.Iterator.noConfusion with_native_code keeping_private_names with_pinned_visibility
port_definition Std.Rxc.Iterator.mk.noConfusion with_native_code keeping_private_names with_pinned_visibility
port_proof Std.Rxc.Iterator.mk.inj by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Std.Rxc.Iterator._sizeOf_1 keeping_private_names with_pinned_visibility
port_structural_code Std.Rxc.Iterator._sizeOf_1 on_arg 3 using
  fun {α} inst x => Omega.Std.Rxc.Iterator.casesOn (motive := fun _ => Nat) x
    (fun next upperBound =>
      Nat.add (Nat.add (Nat.succ Nat.zero) (@Omega.Option._sizeOf_1 α inst next))
        (@Omega.SizeOf.sizeOf α inst upperBound))
port_definition Std.Rxc.Iterator._sizeOf_inst with_native_code keeping_private_names with_pinned_visibility
port_proof Std.Rxc.Iterator.mk.sizeOf_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Std.Rxc.Iterator.step with_native_code keeping_private_names with_pinned_visibility
port_proof Std.Rxc.instIteratorIteratorIdOfUpwardEnumerableOfDecidableLE.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Std.Rxi.Iterator.Monadic.step with_native_code keeping_private_names with_pinned_visibility
port_proof Std.Rxi.instIteratorIteratorIdOfUpwardEnumerable._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Std.Rxi.instIteratorIteratorIdOfUpwardEnumerable with_native_code keeping_private_names with_pinned_visibility
port_proof Std.Rxi.Iterator.Monadic.isPlausibleStep_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Std.Rxi.Iterator.Monadic.isPlausibleOutput_iff from OmegaChecks.InitPort.Alternatives.Range.Finite by_constructive_rules keeping_private_names
port_proof Std.Rxi.Iterator.Monadic.step_eq_step by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Std.Rxi.Iterator.ctorIdx with_native_code keeping_private_names with_pinned_visibility
port_definition Std.Rxi.Iterator.instIteratorLoop.match_1 with_native_code keeping_private_names with_pinned_visibility
port_proof Std.Rxi.Iterator.instLawfulDeterministicIterator by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Std.Rxi.Iterator.isPlausibleOutput_iff from OmegaChecks.InitPort.Alternatives.Range.Finite by_constructive_rules keeping_private_names
port_alternative_proof Std.Rxi.Iterator.isPlausibleOutput_next from OmegaChecks.InitPort.Alternatives.Range.Finite by_constructive_rules keeping_private_names
port_definition Std.Rxi.Iterator.noConfusionType with_native_code keeping_private_names with_pinned_visibility
port_definition Std.Rxi.Iterator.noConfusion with_native_code keeping_private_names with_pinned_visibility
port_definition Std.Rxi.Iterator.mk.noConfusion with_native_code keeping_private_names with_pinned_visibility
port_proof Std.Rxi.Iterator.mk.inj by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Std.Rxi.Iterator._sizeOf_1 keeping_private_names with_pinned_visibility
port_structural_code Std.Rxi.Iterator._sizeOf_1 on_arg 3 using
  fun {α} inst x => Omega.Std.Rxi.Iterator.casesOn (motive := fun _ => Nat) x
    (fun next => Nat.add (Nat.succ Nat.zero) (@Omega.Option._sizeOf_1 α inst next))
port_definition Std.Rxi.Iterator._sizeOf_inst with_native_code keeping_private_names with_pinned_visibility
port_proof Std.Rxi.Iterator.mk.sizeOf_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Std.Rxi.Iterator.step with_native_code keeping_private_names with_pinned_visibility
port_private_declaration Std.Rxc.Iterator.Monadic.step.match_1.splitter by_constructive_rules keeping_private_names
port_proof Std.Rxi.Iterator.step_eq_monadicStep by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.Rxi.instIteratorIteratorIdOfUpwardEnumerable.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Std.Rxo.Iterator.Monadic.step with_native_code keeping_private_names with_pinned_visibility
port_proof Std.Rxo.instIteratorIteratorIdOfUpwardEnumerableOfDecidableLT._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Std.Rxo.instIteratorIteratorIdOfUpwardEnumerableOfDecidableLT with_native_code keeping_private_names with_pinned_visibility
port_proof Std.Rxo.Iterator.Monadic.isPlausibleStep_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.Rxo.Iterator.Monadic.step_eq_step by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Std.Rxo.Iterator.ctorIdx with_native_code keeping_private_names with_pinned_visibility
port_definition Std.Rxo.Iterator.instIteratorLoop.match_1 with_native_code keeping_private_names with_pinned_visibility
port_proof Std.Rxo.Iterator.instLawfulDeterministicIterator by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Std.Rxo.Iterator.noConfusionType with_native_code keeping_private_names with_pinned_visibility
port_definition Std.Rxo.Iterator.noConfusion with_native_code keeping_private_names with_pinned_visibility
port_definition Std.Rxo.Iterator.mk.noConfusion with_native_code keeping_private_names with_pinned_visibility
port_proof Std.Rxo.Iterator.mk.inj by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Std.Rxo.Iterator._sizeOf_1 keeping_private_names with_pinned_visibility
port_structural_code Std.Rxo.Iterator._sizeOf_1 on_arg 3 using
  fun {α} inst x => Omega.Std.Rxo.Iterator.casesOn (motive := fun _ => Nat) x
    (fun next upperBound =>
      Nat.add (Nat.add (Nat.succ Nat.zero) (@Omega.Option._sizeOf_1 α inst next))
        (@Omega.SizeOf.sizeOf α inst upperBound))
port_definition Std.Rxo.Iterator._sizeOf_inst with_native_code keeping_private_names with_pinned_visibility
port_proof Std.Rxo.Iterator.mk.sizeOf_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Std.Rxo.Iterator.step with_native_code keeping_private_names with_pinned_visibility
port_proof Std.Rxo.instIteratorIteratorIdOfUpwardEnumerableOfDecidableLT.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility

attribute [defeq] Omega.Std.Rxi.instIteratorIteratorIdOfUpwardEnumerable.eq_1
attribute [defeq] Omega.Std.Rxo.instIteratorIteratorIdOfUpwardEnumerableOfDecidableLT.eq_1
attribute [defeq] Omega.Std.Rxc.instIteratorIteratorIdOfUpwardEnumerableOfDecidableLE.eq_1
attribute [defeq] Omega.Std.Iter.toIterM.eq_1
attribute [backward_defeq] Omega.Std.IterM.IsPlausibleSkipSuccessorOf.eq_1
attribute [backward_defeq] Omega.Std.IterM.Step.toPure.eq_1
attribute [backward_defeq] Omega.Std.IteratorLoop.rel.eq_1

port_direct_simp_rules

attribute [instance] Omega.Std.Rxc.Iterator._sizeOf_inst
attribute [instance] Omega.Std.Rxc.instIteratorIteratorIdOfUpwardEnumerableOfDecidableLE
attribute [instance] Omega.Std.Rxc.Iterator.instLawfulDeterministicIterator
port_grind_pattern Std.Rxc.Iterator.mk.sizeOf_spec

attribute [instance] Omega.Std.Rxo.Iterator._sizeOf_inst
attribute [instance] Omega.Std.Rxo.instIteratorIteratorIdOfUpwardEnumerableOfDecidableLT
attribute [instance] Omega.Std.Rxo.Iterator.instLawfulDeterministicIterator
port_grind_pattern Std.Rxo.Iterator.mk.sizeOf_spec

attribute [instance] Omega.Std.Rxi.Iterator._sizeOf_inst
attribute [instance] Omega.Std.Rxi.instIteratorIteratorIdOfUpwardEnumerable
attribute [instance] Omega.Std.Rxi.Iterator.instLawfulDeterministicIterator
port_grind_pattern Std.Rxi.Iterator.mk.sizeOf_spec
