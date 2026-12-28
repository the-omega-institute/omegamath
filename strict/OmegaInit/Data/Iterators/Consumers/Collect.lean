/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Iterators.Consumers.Partial
public import OmegaInit.Data.Iterators.Consumers.Total
public import OmegaInit.Data.Iterators.Consumers.Monadic.Collect

namespace Omega

@[expose, irreducible] public def Std.Iter.Total.toArray {α β : Type u} [Std.Iterator α Id β]
    [Std.Iterators.Finite α Id] (it : Std.Iter.Total (α := α) β) : Array β :=
  Id.run (Std.IterM.Total.toArray (Std.IterM.ensureTermination (Std.Iter.toIterM it.it)))

@[expose, irreducible] public def Std.Iter.Total.toListRev {α β : Type u} [Std.Iterator α Id β]
    [Std.Iterators.Finite α Id] (it : Std.Iter.Total (α := α) β) : List β :=
  Id.run (Std.IterM.Total.toListRev (Std.IterM.ensureTermination (Std.Iter.toIterM it.it)))

@[irreducible] public def Std.Iter.Total.toList {α β : Type u} [Std.Iterator α Id β]
    [Std.Iterators.Finite α Id] (it : Std.Iter.Total (α := α) β) : List β :=
  Id.run (Std.IterM.Total.toList (Std.IterM.ensureTermination (Std.Iter.toIterM it.it)))

end Omega

attribute [always_inline, inline] Omega.Std.Iter.Total.toArray Omega.Std.Iter.Total.toListRev Omega.Std.Iter.Total.toList

/- Std.Iter.toArray, Std.Iter.toListRev, and Std.Iter.toList admit iterators that
skip indefinitely. Agreement on finite inputs by a total implementation would
decide whether any Boolean stream ever returns true, as shown by
OmegaChecks.InitBoundaries.Collector.limitedOmniscienceFromArray,
limitedOmniscienceFromReverse, and limitedOmniscienceFromCollector.
The same consequence follows from the respective Std.Iter.toArray_eq_match_step,
Std.Iter.toListRev_eq_match_step, or Std.Iter.toList_eq_match_step on finite
iterators over Nat with Unit output. The corresponding witnesses are
limitedOmniscienceFromArrayStep, limitedOmniscienceFromReverseStep, and
limitedOmniscienceFromListStep. -/
