/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Control.Id
public import OmegaInit.Data.Option.Basic

private opaque Omega.Std.Internal.idOpaque {α : Sort u} :
    Omega.Subtype (fun f : α → α => Eq f (@Omega.id α)) :=
  Omega.Subtype.mk Omega.id (Eq.refl _)

public def Omega.Std.Shrink (α : Type u) : Type u :=
  Omega.Subtype.val (@Omega.Std.Internal.idOpaque (Type u)) α

namespace Omega.Std.Shrink
public def deflate {α : Type u} (x : α) : Std.Shrink α :=
  cast (Omega.congrFun (Eq.symm (Omega.Subtype.property (@Omega.Std.Internal.idOpaque (Type u)))) α) x
public def inflate {α : Type u} (x : Std.Shrink α) : α :=
  cast (Omega.congrFun (Omega.Subtype.property (@Omega.Std.Internal.idOpaque (Type u))) α) x

private theorem cancelCast {α β : Type u} (e : Eq α β) (x : α) :
    Eq (cast e.symm (cast e x)) x :=
  Eq.rec (motive := fun _ e => Eq (cast (Eq.symm e) (cast e x)) x) (Eq.refl x) e

public theorem inflate_deflate {α : Type u} {x : α} : Eq (inflate (deflate x)) x :=
  cancelCast (Omega.congrFun (Eq.symm (Omega.Subtype.property (@Omega.Std.Internal.idOpaque (Type u)))) α) x

public theorem deflate_inflate {α : Type u} {x : Std.Shrink α} : Eq (deflate (inflate x)) x :=
  cancelCast (Omega.congrFun (Omega.Subtype.property (@Omega.Std.Internal.idOpaque (Type u))) α) x

public theorem inflate_inj {α : Type u} {x y : Std.Shrink α} :
    Omega.Iff (Eq (inflate x) (inflate y)) (Eq x y) :=
  Omega.Iff.intro (fun h => (deflate_inflate (x := x)).symm.trans
    ((Omega.congrArg deflate h).trans deflate_inflate)) (Omega.congrArg inflate)

public theorem deflate_inj {α : Type u} {x y : α} :
    Omega.Iff (Eq (deflate x) (deflate y)) (Eq x y) :=
  Omega.Iff.intro (fun h => (inflate_deflate (x := x)).symm.trans
    ((Omega.congrArg inflate h).trans inflate_deflate)) (Omega.congrArg deflate)
end Omega.Std.Shrink

port_native_records Std.IterM, Std.Iter
port_inductive Std.IterStep
port_definition Std.Iter.toIterM with_native_code
port_definition Std.IterM.toIter with_native_code
port_proof Std.Iter.toIter_toIterM
port_proof Std.Iter.toIter_comp_toIterM
port_proof Std.Iter.toIterM_toIter
port_proof Std.Iter.toIterM_comp_toIter

port_definition Std.IterStep.successor.match_1 with_native_code
port_definition Std.IterStep.successor with_native_code
port_proof Std.IterStep.successor_yield
port_proof Std.IterStep.successor_skip
port_proof Std.IterStep.successor_done
port_definition Std.IterStep.mapIterator with_native_code
port_proof Std.IterStep.mapIterator_yield
port_proof Std.IterStep.mapIterator_skip
port_proof Std.IterStep.mapIterator_done
port_proof Std.IterStep.mapIterator_mapIterator
port_proof Std.IterStep.mapIterator_id
port_proof Std.IterStep.mapIterator_id'

port_definition Std.PlausibleIterStep
port_definition Std.PlausibleIterStep.yield with_native_code
port_definition Std.PlausibleIterStep.skip with_native_code
port_definition Std.PlausibleIterStep.done with_native_code
port_definition Std.PlausibleIterStep.casesOn.match_1 with_native_code
port_definition Std.PlausibleIterStep.casesOn
port_definition Std.IterM.mk' with_native_code
port_proof Std.IterM.mk_internalState by_reflexivity
port_proof Std.IterM.internalState_mk
port_proof Std.Iter.internalState_toIterM
port_proof Std.Iter.toIterM_mk
port_proof Std.IterM.toIter_mk

port_native_records Std.Iterator
port_definition Std.IterM.IsPlausibleStep
port_definition Std.IterM.Step
port_definition Std.IterM.step with_native_code
port_definition Std.Iter.IsPlausibleStep
port_definition Std.Iter.Step

namespace Omega.Std.Iter.Step
@[expose] public def toMonadic {α β : Type u} [Std.Iterator α Omega.Id β]
    {it : Std.Iter (α := α) β} (step : Std.Iter.Step it) : Std.IterM.Step (Std.Iter.toIterM it) :=
  Omega.Subtype.mk (Std.IterStep.mapIterator Std.Iter.toIterM (Omega.Subtype.val step))
    (Omega.Subtype.property step)
end Omega.Std.Iter.Step

namespace Omega.Std.IterM.Step
@[expose] public def toPure {α β : Type u} [Std.Iterator α Omega.Id β]
    {it : Std.IterM (α := α) Omega.Id β} (step : Std.IterM.Step it) : Std.Iter.Step (Std.IterM.toIter it) :=
  Omega.Subtype.mk (Std.IterStep.mapIterator Std.IterM.toIter (Omega.Subtype.val step))
    (Eq.mpr (Omega.congrArg (Std.IterM.IsPlausibleStep it)
      ((Std.IterStep.mapIterator_mapIterator).trans Std.IterStep.mapIterator_id))
      (Omega.Subtype.property step))
end Omega.Std.IterM.Step

port_proof Std.IterM.Step.val_toPure
port_proof Std.IterM.Step.toPure_yield
port_proof Std.IterM.Step.toPure_skip
port_proof Std.IterM.Step.toPure_done
port_definition Std.Iter.step with_native_code

/- The composition theorem below equates functions on iterator steps. Its pinned
proof applies function extensionality. The pointwise composition theorem above
is available for every step.

Std.IterStep.mapIterator_comp

The eight constructor injection equations equate propositions. Their pinned
proofs use propositional extensionality. Their original types remain open.

Std.Iter.mk.injEq
Std.IterM.mk.injEq
Std.IterStep.skip.injEq
Std.IterStep.yield.injEq
Std.Iterators.FinitenessRelation.mk.injEq
Std.Iterators.ProductivenessRelation.mk.injEq
Std.IterM.TerminationMeasures.Finite.mk.injEq
Std.IterM.TerminationMeasures.Productive.mk.injEq
-/
