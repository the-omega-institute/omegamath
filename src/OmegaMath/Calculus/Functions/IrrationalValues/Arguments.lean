/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Functions.IrrationalValues.Exponential

/-!
Omega original.

Arguments at which a function has a rational value. If `exp(x)`, `sin(x)` or `cos(x)` is a rational
number, the number `x` misses every rational number except zero. If the rational value is not the
value at zero, then `x` is irrational. In particular every zero of the cosine is irrational, and so
is every zero of the sine that is not zero.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioInterval.Sequence

open FiniteRatio (Equivalent)
open RatioInterval (inside_refl)

/-- If one interval of a nested sequence misses `z` and a convergent sequence has the value `z`, the
two sequences miss each other at some level. -/
theorem exists_apart {I J : Nat → RatioInterval} {z : FiniteRatio} (nI : Nested I)
    (cJ : Convergent J) (e : Overlap J (const z))
    (h : Exists fun k : Nat => Not (RatioInterval.Overlap (I k) (point z))) :
    Exists fun n : Nat => Not (RatioInterval.Overlap (I n) (J n)) :=
  h.elim fun k hk => (exists_gap hk).elim fun _ hδ =>
    (cJ.beyond hδ.left k).elim fun m hm => Exists.intro m (fun o =>
      hδ.right (J m) (overlap_mono o (nI k m hm.left) (inside_refl _)) hm.right (e m))

/-- A convergent sequence with the rational value `c` misses every other rational number at some
level. -/
theorem exists_miss {I : Nat → RatioInterval} (cI : Convergent I) {c z : FiniteRatio}
    (hc : Overlap I (const c)) (h : Not (Equivalent c z)) :
    Exists fun k : Nat => Not (RatioInterval.Overlap (I k) (point z)) :=
  have h' : Not (RatioInterval.Overlap (point c) (point z)) := fun o =>
    h (FiniteRatio.le_antisymm o.left o.right)
  (exists_gap h').elim fun _ hδ => (cI.beyond hδ.left Nat.zero).elim fun m hm =>
    Exists.intro m (hδ.right (I m) (RatioInterval.overlap_symm (hc m)) hm.right)

end Omega.RatioInterval.Sequence

namespace Omega.Integral.StreamExtension

open FiniteRatio (Equivalent)
open RatioInterval (Inside Ordered Overlap point inside_trans)
open RatioInterval.Sequence (Convergent Irrational const)

variable {D : RatioInterval} (F : StreamExtension D) {x : Nat → RatioInterval}

/-- Let the value of `F` at the argument `x` be the rational number `c`, and let the value of `F` at
the rational number `r` miss `c`, if `r` lies in the domain. Then `x` misses `r`. -/
theorem argument_misses (cx : Convergent x) (hx : ∀ n, Inside (x n) D) {c : FiniteRatio}
    (e : RatioInterval.Sequence.Overlap (F.along x) (const c)) {r : FiniteRatio}
    (h : ∀ _ : Inside (point r) D, Exists fun k : Nat => Not (Overlap (F.value r k) (point c))) :
    Exists fun n : Nat => Not (Overlap (x n) (point r)) :=
  have outside (o : Not (Inside (point r) D)) : Exists fun n : Nat =>
      Not (Overlap (x n) (point r)) := Exists.intro Nat.zero (fun g =>
    o (inside_trans (And.intro g.left g.right) (hx Nat.zero)))
  (FiniteRatio.lt_or_le r D.lower).elim
    (fun l => outside (fun g => FiniteRatio.lt_iff_not_le.mp l g.left))
    (fun l => (FiniteRatio.lt_or_le D.upper r).elim
      (fun u => outside (fun g => FiniteRatio.lt_iff_not_le.mp u g.right))
      (fun u =>
        have hr : Inside (point r) D := And.intro l u
        (RatioInterval.Sequence.exists_apart (F.nested_value hr) (F.convergent_along cx hx) e
          (h hr)).elim (fun n hn => Exists.intro n (fun o => hn
            (RatioInterval.overlap_of_inside (F.ordered_value hr n) (RatioInterval.inside_refl _)
              ((F.map n).inside _ (x n) (RatioInterval.ordered_point r)
                (And.intro o.left o.right) (hx n)))))))

variable {a : FiniteRatio}
  (irrational : ∀ r, Inside (point r) D → Not (Equivalent r a) → Irrational (F.value r))
include irrational

/-- If `F` is irrational at all rational points except `a` and the value of `F` at the argument `x`
is rational, then `x` misses every rational number except `a`. -/
theorem argument_misses_of_irrational (cx : Convergent x) (hx : ∀ n, Inside (x n) D)
    {c : FiniteRatio} (e : RatioInterval.Sequence.Overlap (F.along x) (const c)) {r : FiniteRatio}
    (hr : Not (Equivalent r a)) : Exists fun n : Nat => Not (Overlap (x n) (point r)) :=
  F.argument_misses cx hx e (fun i => irrational r i hr c)

/-- Let `F` be irrational at all rational points except `a`, where it has the value `v`. An argument
at which `F` has a rational value different from `v` is irrational. -/
theorem irrational_argument {v : FiniteRatio}
    (value : ∀ (_ : Inside (point a) D) (n : Nat), RatioInterval.Mem v (F.value a n))
    (cx : Convergent x) (hx : ∀ n, Inside (x n) D) {c : FiniteRatio}
    (e : RatioInterval.Sequence.Overlap (F.along x) (const c)) (hc : Not (Equivalent v c)) :
    Irrational x := fun r =>
  (FiniteRatio.equivalent_or_not r a).elim
    (fun same => F.argument_misses cx hx e (fun hr =>
      have ha : Inside (point a) D := inside_trans (RatioInterval.inside_of_same
        (RatioInterval.Sequence.point_congr (FiniteRatio.equivalent_symm same))) hr
      RatioInterval.Sequence.exists_miss (F.convergent_value hr) (fun n =>
        RatioInterval.overlap_congr (F.value_congr ha (FiniteRatio.equivalent_symm same) n)
          (RatioInterval.same_refl _) ((RatioInterval.mem_iff_of_ordered
            (F.ordered_value ha n)).mp (value ha n))) hc))
    (F.argument_misses_of_irrational irrational cx hx e)

end Omega.Integral.StreamExtension

namespace Omega.PowerSeries

open FiniteRatio (Equivalent zero one)
open RatioInterval (Inside Overlap point)
open RatioInterval.Sequence (Convergent Irrational const)

variable {D : RatioInterval} {x : Nat → RatioInterval}

/-- If `exp(x)` is a rational number other than one, then `x` is irrational. -/
theorem irrational_of_exp (cx : Convergent x) (hx : ∀ n, Inside (x n) D) {c : FiniteRatio}
    (e : RatioInterval.Sequence.Overlap ((exp D).along x) (const c)) (hc : Not (Equivalent one c)) :
    Irrational x :=
  (exp D).irrational_argument (fun _ hr => (exp_irrational_iff hr).mpr)
    (fun h => one_mem_exp_zero h) cx hx e hc

/-- If `cos(x)` is a rational number other than one, then `x` is irrational. This holds for every
zero of the cosine. -/
theorem irrational_of_cos (cx : Convergent x) (hx : ∀ n, Inside (x n) D) {c : FiniteRatio}
    (e : RatioInterval.Sequence.Overlap ((cos D).along x) (const c)) (hc : Not (Equivalent one c)) :
    Irrational x :=
  (cos D).irrational_argument (fun _ hr => (cos_irrational_iff hr).mpr)
    (fun h => one_mem_cos_zero h) cx hx e hc

/-- If `sin(x)` is a rational number other than zero, then `x` is irrational. -/
theorem irrational_of_sin (cx : Convergent x) (hx : ∀ n, Inside (x n) D) {c : FiniteRatio}
    (e : RatioInterval.Sequence.Overlap ((sin D).along x) (const c))
    (hc : Not (Equivalent zero c)) : Irrational x :=
  (sin D).irrational_argument (fun _ hr => (sin_irrational_iff hr).mpr)
    (fun h => zero_mem_sin_zero h) cx hx e hc

/-- Every zero of the sine misses all rational numbers except zero. -/
theorem sin_zero_misses (cx : Convergent x) (hx : ∀ n, Inside (x n) D)
    (e : RatioInterval.Sequence.Overlap ((sin D).along x) (const zero)) {r : FiniteRatio}
    (hr : Not (Equivalent r zero)) : Exists fun n : Nat => Not (Overlap (x n) (point r)) :=
  (sin D).argument_misses_of_irrational (fun _ h => (sin_irrational_iff h).mpr) cx hx e hr

/-- Every zero of the sine that is not zero is irrational. -/
theorem sin_zero_irrational (cx : Convergent x) (hx : ∀ n, Inside (x n) D)
    (e : RatioInterval.Sequence.Overlap ((sin D).along x) (const zero))
    (h : Exists fun n : Nat => Not (Overlap (x n) (point zero))) : Irrational x := fun r =>
  (FiniteRatio.equivalent_or_not r zero).elim
    (fun s => h.elim fun n hn => Exists.intro n (fun o => hn (RatioInterval.overlap_congr
      (RatioInterval.same_refl _) (RatioInterval.Sequence.point_congr s) o)))
    (sin_zero_misses cx hx e)

end Omega.PowerSeries
