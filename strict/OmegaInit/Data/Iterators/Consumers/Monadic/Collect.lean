/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Iterators.Consumers.Monadic.Partial
public import OmegaInit.Data.Iterators.Consumers.Monadic.Total
public import OmegaInit.WFExtrinsicFix
public import OmegaInit.Ext
import OmegaInit.Data.Array.Basic

port_definition Std.IterM.toArray.RecursionRel
port_definition Std.IterM.toArray.go.match_1 with_native_code
port_definition Std.IterM.toListRev.match_1 with_native_code
port_alternative_definition Std.IterM.Total.toArray from OmegaChecks.InitPort.Alternatives.Collect
port_alternative_definition Std.IterM.Total.toListRev from OmegaChecks.InitPort.Alternatives.Collect
namespace Omega
@[irreducible] public def Std.IterM.Total.toList {α : Type u} {m : Type u → Type v} {β : Type u}
    [Monad m] [Std.Iterator α m β] [Std.Iterators.Finite α m]
    (it : Std.IterM.Total (α := α) m β) : m (List β) :=
  Functor.map Array.toList (Std.IterM.Total.toArray it)
end Omega

attribute [always_inline, inline] Omega.Std.IterM.Total.toArray Omega.Std.IterM.Total.toListRev Omega.Std.IterM.Total.toList

/- The pinned Std.IterM.toArray.go and Std.IterM.toListRev.go use
WellFounded.extrinsicFix₂ for unrestricted iterators. Std.IterM.toArray,
Std.IterM.toListRev, and Std.IterM.toList depend on those traversals.
A total implementation agreeing on finite identity-monad inputs would decide
whether any Boolean stream ever returns true. The reductions in
OmegaChecks.InitBoundaries.Collector are limitedOmniscienceFromArrayAccumulator,
limitedOmniscienceFromReverseAccumulator, limitedOmniscienceFromMonadicArray,
limitedOmniscienceFromMonadicReverse, and limitedOmniscienceFromMonadicCollector.
The three Total interfaces supply the well-founded step relation through Finite.

The corresponding Std.IterM.toArray_eq_match_step, Std.IterM.toList_eq_match_step,
and Std.IterM.toListRev_eq_match_step require the unrestricted collector again at
the successor. Preserving each step law even just for finite identity-monad inputs
with Nat state and Unit output suffices for the same decision, by
limitedOmniscienceFromMonadicArrayStep, limitedOmniscienceFromMonadicListStep,
and limitedOmniscienceFromMonadicReverseStep. -/
