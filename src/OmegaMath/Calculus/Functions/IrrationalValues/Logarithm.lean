/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Functions.IrrationalValues.Arguments
public import OmegaMath.Calculus.Functions.IrrationalValues.Extensions
public import OmegaMath.Calculus.Functions.Logarithm.Inverse

/-!
Omega original.

At a rational number `x > 0` the logarithm is irrational exactly when `x` is not one, because the
exponential function is irrational at all rational numbers except zero. Hence on an interval of
positive length the logarithm does not take rational values at all rational points, and a single
interval extension has the values of the logarithm exactly when the domain is the point one.
-/

noncomputable section

@[expose] public section

namespace Omega.Logarithm

open FiniteRatio (Lt Equivalent equivalent_symm zero one)
open RatioInterval (Inside Ordered point inside_trans)
open RatioInterval.Sequence (Convergent Irrational const)
open Integral (Extension StreamExtension)

variable {D : RatioInterval}

private theorem irrational_log (h : Lt zero D.lower) {x : FiniteRatio} (hx : Inside (point x) D)
    (h1 : Not (Equivalent x one)) : Irrational ((log D h).value x) :=
  have inside : ∀ n, Inside ((log D h).value x n) (((log D h).map Nat.zero).toFun D) := fun n =>
    (log D h).inside_whole (RatioInterval.ordered_point x) hx n
  PowerSeries.irrational_of_exp ((log D h).convergent_value hx) inside (exp_log_point h hx inside)
    (fun e => h1 (equivalent_symm e))

/-- At a rational number `x > 0` the logarithm is irrational exactly when `x` is not one. -/
theorem log_irrational_iff (h : Lt zero D.lower) {x : FiniteRatio} (hx : Inside (point x) D) :
    Iff (Irrational ((log D h).value x)) (Not (Equivalent x one)) :=
  Iff.intro
    (fun i e =>
      have hone : Inside (point one) D := inside_trans
        (RatioInterval.inside_of_same (RatioInterval.Sequence.point_congr (equivalent_symm e))) hx
      i.not_overlap zero (fun n => RatioInterval.overlap_congr
        ((log D h).value_congr hone (equivalent_symm e) n) (RatioInterval.same_refl _)
        ((RatioInterval.mem_iff_of_ordered ((log D h).ordered_value hone n)).mp
          (zero_mem_log_one h n))))
    (irrational_log h hx)

/-- If `log(x)` is a rational number other than zero, then `x` is irrational. -/
theorem irrational_of_log (h : Lt zero D.lower) {x : Nat → RatioInterval} (cx : Convergent x)
    (hx : ∀ n, Inside (x n) D) {c : FiniteRatio}
    (e : RatioInterval.Sequence.Overlap ((log D h).along x) (const c))
    (hc : Not (Equivalent zero c)) : Irrational x :=
  (log D h).irrational_argument (fun _ hr => (log_irrational_iff h hr).mpr)
    (fun _ => zero_mem_log_one h) cx hx e hc

/-- On no rational interval of positive length, with a positive lower end, does the logarithm take a
rational value at every rational point. -/
theorem log_not_rational_values (h : Lt zero D.lower) (p : Lt D.lower D.upper) :
    Not (∀ x, Inside (point x) D → Exists fun r : FiniteRatio =>
      RatioInterval.Sequence.Overlap ((log D h).value x) (const r)) :=
  (log D h).not_rational_values_of_lt (fun _ hx => (log_irrational_iff h hx).mpr) p

/-- On an interval of positive length no interval extension has the values of the logarithm at the
rational points. -/
theorem log_not_extension (h : Lt zero D.lower) (p : Lt D.lower D.upper) :
    Not (Exists (fun G : Extension D => ∀ x, Inside (point x) D →
      RatioInterval.Sequence.Overlap ((log D h).value x)
        ((StreamExtension.ofExtension G).value x))) :=
  (log D h).not_extension_of_lt (fun _ hx => (log_irrational_iff h hx).mpr) p

/-- An interval extension has the values of the logarithm at the rational points of an ordered
interval exactly when the interval is the point one. -/
theorem log_extension_iff (h : Lt zero D.lower) (o : Ordered D) :
    Iff (Exists (fun G : Extension D => ∀ x, Inside (point x) D →
        RatioInterval.Sequence.Overlap ((log D h).value x)
          ((StreamExtension.ofExtension G).value x)))
      (And (Equivalent D.lower one) (Equivalent D.upper one)) :=
  (log D h).extension_iff_point (fun _ hx => (log_irrational_iff h hx).mpr)
    (fun hone n => (RatioInterval.mem_iff_of_ordered ((log D h).ordered_value hone n)).mp
      (zero_mem_log_one h n)) o

end Omega.Logarithm
