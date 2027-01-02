/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Functions.Arctangent.Irrational
public import OmegaMath.Calculus.Functions.Pi.Machin
public import OmegaMath.Calculus.Functions.Pi.Sine

/-!
Omega original.

The number `pi` is irrational, and for rational `a` and `b` the number `a pi + b` is irrational
exactly when `a` is not zero. Because `sin pi = 0` and `pi` is positive, this follows from the
theorem that the only rational zero of the sine is zero. In terms of Machin's enclosure: for every
rational number one of the intervals `machinEnclosure M` does not contain it.
-/

noncomputable section

@[expose] public section

namespace Omega.Pi

open FiniteRatio (Le Lt Equivalent zero one)
open RatioInterval (Inside Overlap point)
open RatioInterval.Sequence (const Irrational)
open Arithmetic.Machin (machinEnclosure)

private theorem misses_zero {x : Nat → RatioInterval}
    (h : RatioInterval.Sequence.Precedes (const zero) x) :
    Exists fun n : Nat => Not (Overlap (x n) (point zero)) :=
  h.elim fun n hn => ⟨n, fun o => FiniteRatio.lt_iff_not_le.mp hn o.left⟩

/-- The number `pi` is irrational: for every rational number some computed interval of `pi` does not
contain it. -/
theorem pi_irrational : Irrational pi :=
  PowerSeries.sin_zero_irrational isDyadic_pi.convergent pi_inside (sin_pi pi_inside)
    (misses_zero pi_pos)

/-- For rational `a` and `b` the number `a pi + b` is irrational exactly when `a` is not zero. -/
theorem pi_affine_irrational_iff (a b : FiniteRatio) :
    Iff (Irrational (RatioInterval.Sequence.add (RatioInterval.Sequence.mul (const a) pi)
      (const b))) (Not (Equivalent a zero)) :=
  RatioInterval.Sequence.irrational_affine_iff isDyadic_pi.convergent pi_irrational a b

/-- A rational multiple `a pi` is irrational exactly when `a` is not zero. -/
theorem pi_multiple_irrational_iff (a : FiniteRatio) :
    Iff (Irrational (RatioInterval.Sequence.mul (const a) pi)) (Not (Equivalent a zero)) :=
  RatioInterval.Sequence.irrational_scale_iff isDyadic_pi.convergent pi_irrational a

/-- The number `pi / 2` is irrational. -/
theorem halfPi_irrational : Irrational halfPi :=
  have i := RatioInterval.inside_refl (point one)
  have cq := (Arctangent.arctan (point one)).convergent_value i
  have quarter : Irrational ((Arctangent.arctan (point one)).value one) :=
    (Arctangent.arctan_irrational_iff i).mpr (FiniteRatio.ne_zero_of_pos FiniteRatio.zero_lt_one)
  ((RatioInterval.Sequence.irrational_scale_iff cq quarter _).mpr (FiniteRatio.ne_zero_of_pos
    (Arithmetic.Machin.natural_pos (Nat.succ_ne_zero _)))).of_overlap
    ((RatioInterval.Sequence.convergent_const _).mul cq).nested isDyadic_halfPi.convergent
    (RatioInterval.Sequence.overlap_symm (overlap_halfPi i))

/-- For every rational number `r` one of the rational intervals of Machin's enclosure does not
contain `r`. -/
theorem machinEnclosure_irrational : Irrational machinEnclosure :=
  pi_irrational.of_overlap isDyadic_pi.nested convergent_machinEnclosure
    (fun n => RatioInterval.overlap_symm (overlap_machinEnclosure n n))

end Omega.Pi
