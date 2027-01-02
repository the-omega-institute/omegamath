/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Calculus.Integral.Stream.Extension
public import OmegaMath.Computability.EffectiveFunction.Codes

/-!
Omega original.

Effective functions. A stream extension is effective for a class of functions on the natural numbers
if its interval values, as a function of the level and the argument, and its rate, as a function of
the error, are computed on codes by functions of the class. A family of stream extensions with a
coded parameter is effective if this holds with the parameter as a further argument: one program
serves all members. Later results are proved for families, and a single function is the case without
a parameter.
-/

noncomputable section

@[expose] public section

namespace Omega.Integral

open Computability
open Coding (nat ratio interval)

/-! ### Definitions -/

/-- The stream extension `F` is effective for the class `C`: the interval `F_n(I)` is computable
from the codes of the level `n` and of the interval `I`, and both parts of the rate, the width
`precision ε` and the level `stage ε`, are computable from the code of `ε`. This is a property of
the presentation `F` and not of its values: another stream extension with the same values need not
be effective (`StreamExtension.effective_delayed_iff`). -/
structure StreamExtension.Effective (C : (Nat → Nat) → Prop) {D : RatioInterval}
    (F : StreamExtension D) : Prop where
  map : Computable C (nat.prod interval) interval (fun q => (F.map q.fst).toFun q.snd)
  precision : Computable C ratio ratio F.precision
  stage : Computable C ratio nat F.stage

/-- The family of stream extensions `F x`, where `x` has a code, is effective for the class `C`: the
domain, the interval values and the rate are computable with `x` as a further argument. -/
structure EffectiveFamily (C : (Nat → Nat) → Prop) {X : Type u} (c : Coding X)
    {D : X → RatioInterval} (F : ∀ x, StreamExtension (D x)) : Prop where
  domain : Computable C c interval D
  map : Computable C (c.prod (nat.prod interval)) interval
    (fun q => ((F q.fst).map q.snd.fst).toFun q.snd.snd)
  precision : Computable C (c.prod ratio) ratio (fun q => (F q.fst).precision q.snd)
  stage : Computable C (c.prod ratio) nat (fun q => (F q.fst).stage q.snd)

/-- A stream extension that is effective for a class is effective for every larger class. -/
theorem StreamExtension.Effective.mono {C C' : (Nat → Nat) → Prop} {D : RatioInterval}
    {F : StreamExtension D} (sub : ∀ g, C g → C' g) (hF : F.Effective C) : F.Effective C' :=
  ⟨hF.map.mono sub, hF.precision.mono sub, hF.stage.mono sub⟩

/-- A family that is effective for a class is effective for every larger class. -/
theorem EffectiveFamily.mono {C C' : (Nat → Nat) → Prop} {X : Type u} {c : Coding X}
    {D : X → RatioInterval} {F : ∀ x, StreamExtension (D x)} (sub : ∀ g, C g → C' g)
    (hF : EffectiveFamily C c F) : EffectiveFamily C' c F :=
  ⟨hF.domain.mono sub, hF.map.mono sub, hF.precision.mono sub, hF.stage.mono sub⟩

section

variable {C : (Nat → Nat) → Prop} (h : RecursionClosed C)
include h

/-- **The definition on codes.** A stream extension is effective exactly when three functions of one
natural number belong to the class. They read their argument as the code of a level and an interval,
or as the code of an error, and return the code of the value. -/
theorem StreamExtension.effective_iff {D : RatioInterval} (F : StreamExtension D) :
    Iff (F.Effective C)
      (And (C (fun t => interval.code ((F.map (Pairing.left t)).toFun
          (interval.decode (Pairing.right t)))))
        (And (C (fun t => ratio.code (F.precision (ratio.decode t))))
          (C (fun t => F.stage (ratio.decode t))))) :=
  have args := (Coding.bijective_prod Coding.bijective_nat Coding.bijective_interval).recodes h
  have errors := Coding.bijective_ratio.recodes h
  Iff.intro
    (fun hF => And.intro ((computable_iff_of_recodes h args).mp hF.map)
      (And.intro ((computable_iff_of_recodes h errors).mp hF.precision)
        ((computable_iff_of_recodes h errors).mp hF.stage)))
    (fun hF => ⟨(computable_iff_of_recodes h args).mpr hF.left,
      (computable_iff_of_recodes h errors).mpr hF.right.left,
      (computable_iff_of_recodes h errors).mpr hF.right.right⟩)

/-! ### Families and their members -/

variable {X : Type u} {Y : Type v} {c : Coding X} {d : Coding Y}

namespace EffectiveFamily

variable {D : X → RatioInterval} {F : ∀ x, StreamExtension (D x)} (hF : EffectiveFamily C c F)
include hF

/-- The interval value of a computable member at a computable level and interval is computable. -/
theorem mapAt {p : Y → X} {n : Y → Nat} {I : Y → RatioInterval} (hp : Computable C d c p)
    (hn : Computable C d nat n) (hI : Computable C d interval I) :
    Computable C d interval (fun y => ((F (p y)).map (n y)).toFun (I y)) :=
  h.compose hF.map (h.prodMk hp (h.prodMk hn hI))

/-- The width that a computable member asks for at a computable error is computable. -/
theorem precisionAt {p : Y → X} {ε : Y → FiniteRatio} (hp : Computable C d c p)
    (hε : Computable C d ratio ε) : Computable C d ratio (fun y => (F (p y)).precision (ε y)) :=
  h.compose hF.precision (h.prodMk hp hε)

/-- The level that a computable member asks for at a computable error is computable. -/
theorem stageAt {p : Y → X} {ε : Y → FiniteRatio} (hp : Computable C d c p)
    (hε : Computable C d ratio ε) : Computable C d nat (fun y => (F (p y)).stage (ε y)) :=
  h.compose hF.stage (h.prodMk hp hε)

/-- A computable choice of members of an effective family is an effective family. -/
theorem reindex {p : Y → X} (hp : Computable C d c p) :
    EffectiveFamily C d (fun y => F (p y)) :=
  have i := h.identity (d.prod (nat.prod interval))
  have j := h.identity (d.prod ratio)
  ⟨h.compose hF.domain hp,
    hF.mapAt h (h.compose hp (h.fst i)) (h.fst (h.snd i)) (h.snd (h.snd i)),
    hF.precisionAt h (h.compose hp (h.fst j)) (h.snd j),
    hF.stageAt h (h.compose hp (h.fst j)) (h.snd j)⟩

/-- **Every member of an effective family is effective.** -/
theorem member (x : X) : (F x).Effective C :=
  have i := h.identity (nat.prod interval)
  ⟨hF.mapAt h (h.constant _ c x) (h.fst i) (h.snd i),
    hF.precisionAt h (h.constant _ c x) (h.identity ratio),
    hF.stageAt h (h.constant _ c x) (h.identity ratio)⟩

end EffectiveFamily

/-- An effective stream extension, repeated for every parameter, is an effective family. -/
theorem StreamExtension.Effective.family {D : RatioInterval} {F : StreamExtension D}
    (hF : F.Effective C) (c : Coding X) : EffectiveFamily C c (fun _ : X => F) :=
  ⟨h.constant c interval D, h.compose hF.map (h.snd (h.identity (c.prod (nat.prod interval)))),
    h.compose hF.precision (h.snd (h.identity (c.prod ratio))),
    h.compose hF.stage (h.snd (h.identity (c.prod ratio)))⟩

/-- A stream extension is effective exactly when the family that repeats it is, for any type of
parameters that has an element. -/
theorem StreamExtension.effective_iff_family {D : RatioInterval} (F : StreamExtension D)
    (c : Coding X) (x : X) :
    Iff (F.Effective C) (EffectiveFamily C c (fun _ : X => F)) :=
  Iff.intro (fun hF => hF.family h c) (fun hF => hF.member h x)

/-- The statement about a single stream extension that follows from a statement about families: the
parameter is a natural number on which nothing depends. -/
theorem StreamExtension.Effective.of_family {D : RatioInterval} {F : StreamExtension D}
    (hF : EffectiveFamily C nat (fun _ : Nat => F)) : F.Effective C := hF.member h Nat.zero

end

end Omega.Integral
