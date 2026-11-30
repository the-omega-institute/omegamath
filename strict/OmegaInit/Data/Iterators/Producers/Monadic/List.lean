/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Iterators.Consumers.Monadic.Loop
import OmegaInit.SimpLemmas
import OmegaInit.Data.Nat.Basic

port_native_records Std.Iterators.Types.ListIterator

port_definition Std.Iterators.Types.ListIterator.ctorIdx with_native_code with_pinned_visibility
port_definition Std.Iterators.Types.ListIterator.instIterator.match_1 with_native_code with_pinned_visibility
port_private_declaration Std.Iterators.Types.ListIterator.instFinitenessRelation._proof_1
port_definition List.iterM with_native_code with_pinned_visibility
port_proof Std.Iterators.Types.ListIterator.instIterator._proof_2
port_proof Std.Iterators.Types.ListIterator.instIterator._proof_1
port_private_declaration Std.Iterators.Types.ListIterator.instIterator.match_1.eq_3 by_constructive_rules keeping_private_names exposing_proof
port_private_declaration Std.Iterators.Types.ListIterator.instIterator.match_1.eq_2 by_constructive_rules keeping_private_names exposing_proof
port_private_declaration Std.Iterators.Types.ListIterator.instIterator.match_1.splitter by_constructive_rules keeping_private_names exposing_definition
port_private_declaration Std.Iterators.Types.ListIterator.instIterator.match_1.eq_1 by_constructive_rules keeping_private_names exposing_proof
port_definition Std.Iterators.Types.ListIterator._sizeOf_1 with_pinned_visibility
port_definition Std.Iterators.Types.ListIterator._sizeOf_inst with_pinned_visibility
port_definition Std.Iterators.Types.ListIterator.noConfusionType with_pinned_visibility
port_definition Std.Iterators.Types.ListIterator.instIterator.match_3 with_native_code with_pinned_visibility
port_private_declaration Std.Iterators.Types.ListIterator.ext.match_1
port_proof Std.Iterators.Types.ListIterator.mk.sizeOf_spec
port_definition Std.Iterators.Types.ListIterator.noConfusion with_pinned_visibility
port_private_declaration Std.Iterators.Types.ListIterator.instIterator.match_3.eq_1 by_constructive_rules keeping_private_names exposing_proof
port_definition Std.Iterators.Types.ListIterator.instIterator with_native_code with_pinned_visibility
port_private_declaration Std.Iterators.Types.ListIterator.instIterator.match_3.eq_2 by_constructive_rules keeping_private_names exposing_proof
port_private_declaration Std.Iterators.Types.ListIterator.instIterator.match_3.splitter by_constructive_rules keeping_private_names exposing_definition
port_proof Std.Iterators.Types.ListIterator.ext
port_definition Std.Iterators.Types.ListIterator.mk.noConfusion with_pinned_visibility
attribute [instance] Omega.Std.Iterators.Types.ListIterator.instIterator

namespace Omega
private theorem Std.Iterators.Types.ListIterator.instFinitenessRelation._proof_2
    {α : Type u} {m : Type u → Type v} [Pure m]
    {it it' : Std.IterM (α := Std.Iterators.Types.ListIterator α) m α}
    (h : it'.IsPlausibleSuccessorOf it) :
    Nat.lt (sizeOf it'.internalState.list) (sizeOf it.internalState.list) :=
  h.elim fun step pair =>
    Std.IterStep.casesOn (motive := fun s =>
      Eq s.successor (Option.some it') → it.IsPlausibleStep s →
      Nat.lt (sizeOf it'.internalState.list) (sizeOf it.internalState.list)) step
      (fun after _ next plausible =>
        Eq.subst (motive := fun (i : Std.IterM (α := Std.Iterators.Types.ListIterator α) m α) =>
          Nat.lt (sizeOf i.internalState.list) (sizeOf it.internalState.list)) (Option.some.inj next)
          (Eq.subst (motive := fun xs => Nat.lt (sizeOf after.internalState.list) (sizeOf xs))
            plausible.symm (Omega.Nat.lt_add_of_pos_left (Nat.zero_lt_succ _))))
      (fun _ _ impossible => False.elim impossible)
      (fun next _ => False.elim (Eq.subst (motive := fun o =>
        Option.casesOn (motive := fun _ => Prop) o True (fun _ => False)) next True.intro))
      pair.left pair.right
end Omega

port_proof Std.Iterators.Types.ListIterator.instIterator.eq_1
port_proof Std.Iterators.Types.ListIterator.ext_iff
port_proof Std.Iterators.Types.ListIterator.mk.inj
namespace Omega
private def Std.Iterators.Types.ListIterator.instFinitenessRelation {α : Type u} {m : Type u → Type v}
    [Pure m] : Std.Iterators.FinitenessRelation (Std.Iterators.Types.ListIterator α) m where
  Rel it' it := Nat.lt (sizeOf it'.internalState.list) (sizeOf it.internalState.list)
  wf := InvImage.wf (fun (it : Std.IterM (α := Std.Iterators.Types.ListIterator α) m α) => sizeOf it.internalState.list) Nat.lt_wfRel.wf
  subrelation := Std.Iterators.Types.ListIterator.instFinitenessRelation._proof_2

private theorem Std.Iterators.Types.ListIterator.finiteImpl {α : Type u} {m : Type u → Type v}
    [Pure m] : Std.Iterators.Finite (Std.Iterators.Types.ListIterator α) m :=
  Std.Iterators.Finite.of_finitenessRelation Std.Iterators.Types.ListIterator.instFinitenessRelation
end Omega
port_proof Std.Iterators.Types.ListIterator.instFinite using Omega.Std.Iterators.Types.ListIterator.finiteImpl

attribute [instance] Omega.Std.Iterators.Types.ListIterator.instFinite
port_alternative_definition Std.Iterators.Types.ListIterator.instIteratorLoop from OmegaChecks.InitPort.Alternatives.FiniteLoop
attribute [instance] Omega.Std.Iterators.Types.ListIterator.instIteratorLoop
attribute [always_inline, inline] Omega.List.iterM Omega.Std.Iterators.Types.ListIterator.instIterator
attribute [cbv_opaque] Omega.List.iterM
attribute [simp] Omega.Std.Iterators.Types.ListIterator.mk.sizeOf_spec

/- ListIterator.mk.injEq asks for equality of propositions. The pinned proof uses
propositional extensionality. ListIterator.mk.inj proves injectivity directly. -/

/- Open constructor proposition equalities at their pinned types.
Std.Iterators.Types.ListIterator.mk.injEq.
The strict .inj declarations have the pinned types. Both implications of each listed equality are
checked by hasStrictConstructorIff. -/
