/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Functions.Arctangent.Integral
public import OmegaMath.Calculus.Functions.IrrationalValues.LinearForms
public import OmegaMath.Calculus.Functions.Pi.Total

/-!
Omega original.

The number `pi` as an integral: `pi = 4 ∫ dx / (1 + x²)`, where `x` runs from `0` to `1`.
-/

noncomputable section

@[expose] public section

namespace Omega.Pi

open Omega.Polynomial (Variables Expr e0 e1 e2 e3 e4)
open FiniteRatio (zero one)
open RatioInterval (Inside point inside_trans)
open RatioInterval.Sequence (ConvergentSequence convergentRing convergentRingLaws constantSequence)
open RatioInterval.Sequence (left_inside right_inside)
open Arctangent (arctan slope)
open Arithmetic.Machin (natural four)

variable {D : RatioInterval}

/-- The difference `F(y) - F(x)` may be computed from the values of `F` at all levels. -/
theorem overlap_difference (F : Integral.StreamExtension D) {x y : FiniteRatio}
    (hx : Inside (point x) D) (hy : Inside (point y) D) :
    RatioInterval.Sequence.Overlap (F.difference y x)
      (RatioInterval.Sequence.add (F.value y) (RatioInterval.Sequence.neg (F.value x))) :=
  let level := RatioInterval.Sequence.sampleLevel F.stage
  have same {z : FiniteRatio} (hz : Inside (point z) D) :
      RatioInterval.Sequence.Overlap (F.value z) (F.value z) :=
    RatioInterval.Sequence.overlap_self_iff.mpr (F.ordered_value hz)
  RatioInterval.Sequence.overlap_add
    (RatioInterval.Sequence.overlap_sample (F.nested_value hy) (F.nested_value hy) (same hy)
      (fun n => level (RatioInterval.Sequence.shift Nat.one n)) (fun n => n))
    (RatioInterval.Sequence.overlap_neg
      (RatioInterval.Sequence.overlap_sample (F.nested_value hx) (F.nested_value hx) (same hx)
        (fun n => level (RatioInterval.Sequence.shift Nat.one n)) (fun n => n)))

/-- Four times the integral of `1 / (1 + x²)` from `0` to `1` is `pi`. -/
theorem overlap_four_integral (h : Inside ⟨zero, one⟩ D) : RatioInterval.Sequence.Overlap
    (RatioInterval.Sequence.mul (RatioInterval.Sequence.const (natural four))
      ((slope D).integral zero one)) pi :=
  have h1 : Inside (point one) D := inside_trans (right_inside FiniteRatio.zero_le_one) h
  have h0 : Inside (point zero) D := inside_trans (left_inside FiniteRatio.zero_le_one) h
  let F := constantSequence (natural four)
  let I : ConvergentSequence := ⟨(slope D).integral zero one,
    ((slope D).isDyadic_integral FiniteRatio.zero_le_one h).convergent⟩
  let A : ConvergentSequence := (arctan D).element h1
  let B : ConvergentSequence := (arctan D).element h0
  let R : ConvergentSequence := ⟨(arctan D).difference one zero,
    ((arctan D).isDyadic_difference h1 h0).convergent⟩
  have value : convergentRing.eqv I (convergentRing.add A (convergentRing.neg B)) :=
    convergentRingLaws.trans (b := R) (Arctangent.integral_slope FiniteRatio.zero_le_one h)
      (overlap_difference (arctan D) h0 h1)
  have start : convergentRing.eqv B convergentRing.zero := Arctangent.hasValue_arctan_zero
  have quarter : convergentRing.eqv piElement (convergentRing.mul F A) := overlap_pi h1
  LinearForms.proveOf₄ convergentRingLaws
    (.cons F (.cons I (.cons A (.cons B (.cons piElement (.nil convergentRing)))))) (e0.mul e1) e4
    e0 e1 (e2.add e3.neg) e0.neg e3 .zero Expr.one.neg e4 (e0.mul e2) .zero .zero .zero
    value start quarter (convergentRingLaws.refl _) rfl

end Omega.Pi
