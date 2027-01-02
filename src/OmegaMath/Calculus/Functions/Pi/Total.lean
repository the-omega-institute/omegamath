/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Functions.Arctangent.Order
public import OmegaMath.Calculus.Functions.Pi.Periods

/-!
Omega original.

Sine, cosine and arctangent as total functions on the ring of convergent sequences. A convergent
sequence lies in its interval at level zero, and the function is computed on that interval. The
value on any other domain is the same number. In this form the addition formulas, the values at `pi`
and the periods have no hypotheses.
-/

noncomputable section

@[expose] public section

namespace Omega.Pi

open Omega.Polynomial (Variables Expr prove proveOf proveOf₂ e0 e1 e2 e3 e4)
open FiniteRatio (Le Lt Equivalent zero one)
open RatioInterval (Inside Overlap point)
open RatioInterval.Sequence (ConvergentSequence convergentRing convergentRingLaws)
open RatioInterval.Sequence (const Convergent)
open PowerSeries (sin cos)
open Arctangent (arctan)

variable {D : RatioInterval} {X Y : ConvergentSequence}

/-- All intervals of a convergent sequence lie in the one at level zero. -/
theorem inside_first (X : ConvergentSequence) (n : Nat) : Inside (X.val n) (X.val Nat.zero) :=
  X.property.nested Nat.zero n (Nat.zero_le n)

/-- The sine of a convergent sequence. -/
def sinOf (X : ConvergentSequence) : ConvergentSequence :=
  sinAt (X.val Nat.zero) X.val X.property (inside_first X)

/-- The cosine of a convergent sequence. -/
def cosOf (X : ConvergentSequence) : ConvergentSequence :=
  cosAt (X.val Nat.zero) X.val X.property (inside_first X)

/-- The arctangent of a convergent sequence. -/
def arctanOf (X : ConvergentSequence) : ConvergentSequence :=
  ⟨(arctan (X.val Nat.zero)).along X.val,
    (arctan (X.val Nat.zero)).convergent_along X.property (inside_first X)⟩

/-- The sine computed on any domain is `sinOf`. -/
theorem sin_along (X : ConvergentSequence) :
    RatioInterval.Sequence.Overlap ((sin D).along X.val) (sinOf X).val := fun n =>
  PowerSeries.overlap_sin D (X.val Nat.zero)
    ((RatioInterval.overlap_self_iff _).mpr (X.property.ordered n)) n

/-- The cosine computed on any domain is `cosOf`. -/
theorem cos_along (X : ConvergentSequence) :
    RatioInterval.Sequence.Overlap ((cos D).along X.val) (cosOf X).val := fun n =>
  PowerSeries.overlap_cos D (X.val Nat.zero)
    ((RatioInterval.overlap_self_iff _).mpr (X.property.ordered n)) n

/-- The arctangent computed on any domain that contains the argument is `arctanOf`. -/
theorem arctan_along (X : ConvergentSequence) (h : ∀ n, Inside (X.val n) D) :
    RatioInterval.Sequence.Overlap ((arctan D).along X.val) (arctanOf X).val :=
  Arctangent.overlap_arctan_along X.property.ordered X.property.ordered h (inside_first X)
    (RatioInterval.Sequence.overlap_self_iff.mpr X.property.ordered)

/-- Equal numbers have equal sines. -/
theorem sinOf_congr (h : convergentRing.eqv X Y) : convergentRing.eqv (sinOf X) (sinOf Y) :=
  fun n => PowerSeries.overlap_sin (X.val Nat.zero) (Y.val Nat.zero) (h n) n

/-- Equal numbers have equal cosines. -/
theorem cosOf_congr (h : convergentRing.eqv X Y) : convergentRing.eqv (cosOf X) (cosOf Y) :=
  fun n => PowerSeries.overlap_cos (X.val Nat.zero) (Y.val Nat.zero) (h n) n

/-- Two numbers are equal exactly when their arctangents are equal. -/
theorem arctanOf_congr_iff :
    Iff (convergentRing.eqv (arctanOf X) (arctanOf Y)) (convergentRing.eqv X Y) :=
  Arctangent.overlap_arctan_iff X.property Y.property (inside_first X) (inside_first Y)

/-- `sin(x + y) = sin x cos y + cos x sin y`. -/
theorem sinOf_add (X Y : ConvergentSequence) :
    convergentRing.eqv (sinOf (convergentRing.add X Y)) (convergentRing.add
      (convergentRing.mul (sinOf X) (cosOf Y)) (convergentRing.mul (cosOf X) (sinOf Y))) :=
  sin_add X.property Y.property (convergentRing.add X Y).property (inside_first X)
    (inside_first Y) (inside_first _) (convergentRingLaws.refl _)

/-- `cos(x + y) = cos x cos y - sin x sin y`. -/
theorem cosOf_add (X Y : ConvergentSequence) :
    convergentRing.eqv (cosOf (convergentRing.add X Y)) (convergentRing.add
      (convergentRing.mul (cosOf X) (cosOf Y)) (convergentRing.neg
        (convergentRing.mul (sinOf X) (sinOf Y)))) :=
  cos_add X.property Y.property (convergentRing.add X Y).property (inside_first X)
    (inside_first Y) (inside_first _) (convergentRingLaws.refl _)

/-- `sin(-x) = -sin x`. -/
theorem sinOf_neg (X : ConvergentSequence) :
    convergentRing.eqv (sinOf (convergentRing.neg X)) (convergentRing.neg (sinOf X)) :=
  (sin_cos_neg (convergentRingLaws.refl (convergentRing.neg X))).left

/-- `cos(-x) = cos x`. -/
theorem cosOf_neg (X : ConvergentSequence) :
    convergentRing.eqv (cosOf (convergentRing.neg X)) (cosOf X) :=
  (sin_cos_neg (convergentRingLaws.refl (convergentRing.neg X))).right

/-- `cos² x + sin² x = 1`. -/
theorem cosOf_sinOf_square (X : ConvergentSequence) :
    convergentRing.eqv (convergentRing.add (convergentRing.mul (cosOf X) (cosOf X))
      (convergentRing.mul (sinOf X) (sinOf X))) convergentRing.one :=
  convergentRingLaws.symm fun n =>
    PowerSeries.cos_sin_square_of_overlap (X.property.ordered n) (X.property.ordered n)
      (inside_first X n) (inside_first X n)
      ((RatioInterval.overlap_self_iff _).mpr (X.property.ordered n)) n

/-- `sin 0 = 0`. -/
theorem sinOf_zero : convergentRing.eqv (sinOf convergentRing.zero) convergentRing.zero :=
  fun n => RatioInterval.overlap_symm (RatioInterval.overlap_of_inside
    (RatioInterval.ordered_point zero) (RatioInterval.inside_refl _)
    ((RatioInterval.mem_iff_of_ordered ((sinOf convergentRing.zero).property.ordered n)).mp
      (PowerSeries.zero_mem_sin_zero (RatioInterval.inside_refl (point zero)) n)))

/-- `cos 0 = 1`. -/
theorem cosOf_zero : convergentRing.eqv (cosOf convergentRing.zero) convergentRing.one :=
  fun n => RatioInterval.overlap_symm (RatioInterval.overlap_of_inside
    (RatioInterval.ordered_point one) (RatioInterval.inside_refl _)
    ((RatioInterval.mem_iff_of_ordered ((cosOf convergentRing.zero).property.ordered n)).mp
      (PowerSeries.one_mem_cos_zero (RatioInterval.inside_refl (point zero)) n)))

/-- `sin pi = 0`. -/
theorem sinOf_pi : convergentRing.eqv (sinOf piElement) convergentRing.zero := sin_pi pi_inside

/-- `cos pi = -1`. -/
theorem cosOf_pi :
    convergentRing.eqv (cosOf piElement) (convergentRing.neg convergentRing.one) :=
  cos_pi pi_inside

/-- `sin(x + pi) = -sin x`. -/
theorem sinOf_add_pi (X : ConvergentSequence) : convergentRing.eqv
    (sinOf (convergentRing.add X piElement)) (convergentRing.neg (sinOf X)) :=
  (sin_cos_add_pi X.property (convergentRing.add X piElement).property (inside_first X)
    (inside_first _) (convergentRingLaws.refl _)).left

/-- `cos(x + pi) = -cos x`. -/
theorem cosOf_add_pi (X : ConvergentSequence) : convergentRing.eqv
    (cosOf (convergentRing.add X piElement)) (convergentRing.neg (cosOf X)) :=
  (sin_cos_add_pi X.property (convergentRing.add X piElement).property (inside_first X)
    (inside_first _) (convergentRingLaws.refl _)).right

/-- `sin(x + 2 pi) = sin x`. -/
theorem sinOf_add_two_pi (X : ConvergentSequence) : convergentRing.eqv
    (sinOf (convergentRing.add X (convergentRing.add piElement piElement))) (sinOf X) :=
  (sin_cos_add_two_pi X.property (convergentRing.add X
    (convergentRing.add piElement piElement)).property (inside_first X) (inside_first _)
    (convergentRingLaws.refl _)).left

/-- `cos(x + 2 pi) = cos x`. -/
theorem cosOf_add_two_pi (X : ConvergentSequence) : convergentRing.eqv
    (cosOf (convergentRing.add X (convergentRing.add piElement piElement))) (cosOf X) :=
  (sin_cos_add_two_pi X.property (convergentRing.add X
    (convergentRing.add piElement piElement)).property (inside_first X) (inside_first _)
    (convergentRingLaws.refl _)).right

/-- `sin(pi / 2 - x) = cos x`. -/
theorem sinOf_halfPi_sub (X : ConvergentSequence) : convergentRing.eqv
    (sinOf (convergentRing.add halfElement (convergentRing.neg X))) (cosOf X) :=
  (sin_cos_halfPi_sub X.property (convergentRing.add halfElement (convergentRing.neg X)).property
    (inside_first X) (inside_first _) (convergentRingLaws.refl _)).left

/-- `cos(pi / 2 - x) = sin x`. -/
theorem cosOf_halfPi_sub (X : ConvergentSequence) : convergentRing.eqv
    (cosOf (convergentRing.add halfElement (convergentRing.neg X))) (sinOf X) :=
  (sin_cos_halfPi_sub X.property (convergentRing.add halfElement (convergentRing.neg X)).property
    (inside_first X) (inside_first _) (convergentRingLaws.refl _)).right

end Omega.Pi
