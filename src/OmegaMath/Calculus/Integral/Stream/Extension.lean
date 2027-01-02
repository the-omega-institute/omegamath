/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Integral.Extension

/-!
Omega original.

Stream extensions on a rational interval `D`: a sequence of monotone interval maps, each with values
inside those of the preceding one, and a rate. The value at a rational point is then an ordered
nested sequence of intervals whose widths tend to zero, so it may be irrational. An interval
extension is the special case in which all maps of the sequence are the same.
-/

noncomputable section

@[expose] public section

namespace Omega.Integral

open FiniteRatio (Le Lt zero)
open RatioInterval (Inside Ordered)

/-- A stream extension on `D`: monotone interval maps `map 0, map 1, ...` on `D`, each with values
inside those of the preceding one, and a rate. For every `ε > 0` the rate gives a width
`precision ε > 0` and a stage `stage ε` such that from that stage on every interval inside `D` of at
most that width has a value of width at most `ε`. -/
structure StreamExtension (D : RatioInterval) where
  map : Nat → IntervalMap D
  nested : ∀ n I, Ordered I → Inside I D → Inside ((map n.succ).toFun I) ((map n).toFun I)
  precision : FiniteRatio → FiniteRatio
  precision_pos : ∀ ε, Lt zero ε → Lt zero (precision ε)
  stage : FiniteRatio → Nat
  narrow : ∀ ε I n, Lt zero ε → Ordered I → Inside I D → Le I.width (precision ε) →
    Nat.le (stage ε) n → Le ((map n).toFun I).width ε

namespace StreamExtension

/-- An interval extension is a stream extension whose maps are all the same. -/
def ofExtension {D : RatioInterval} (F : Extension D) : StreamExtension D where
  map _ := F.map
  nested _ _ _ _ := RatioInterval.inside_refl _
  precision := F.precision
  precision_pos := F.precision_pos
  stage _ := Nat.zero
  narrow ε I _ hε o h l _ := F.narrow ε I hε o h l

/-- The enclosures of the value at the rational number `x`, one for every map of the sequence. -/
def value {D : RatioInterval} (F : StreamExtension D) (x : FiniteRatio) : Nat → RatioInterval :=
  fun n => (F.map n).toFun (RatioInterval.point x)

end StreamExtension

end Omega.Integral
