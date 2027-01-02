/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Functions.Pi.Basic

/-!
Omega original.

Sine and cosine at `x + pi`, `x + 2 pi`, `pi - x` and `pi / 2 - x` for a convergent sequence `x` of
intervals. Sine and cosine have the period `2 pi`, and adding `pi` changes both signs. The sum or
difference is given by any convergent sequence `z` that overlaps it, and the values may be computed
on any domains that contain the arguments.
-/

noncomputable section

@[expose] public section

namespace Omega.Pi

open Omega.Polynomial (Variables Expr prove proveOf proveOf₂ e0 e1 e2 e3 e4)
open FiniteRatio (Le Lt Equivalent zero one)
open RatioInterval (Inside Ordered Overlap point inside_trans inside_refl)
open RatioInterval.Sequence (ConvergentSequence convergentRing convergentRingLaws)
open RatioInterval.Sequence (const Convergent convergent_const)
open Integral (StreamExtension)
open PowerSeries (sin cos)

variable {D F : RatioInterval} {x z : Nat → RatioInterval}

/-- The value of the sine at a convergent sequence, as an element of the ring. -/
def sinAt (D : RatioInterval) (x : Nat → RatioInterval) (cx : Convergent x)
    (hx : ∀ n, Inside (x n) D) : ConvergentSequence :=
  ⟨(sin D).along x, (sin D).convergent_along cx hx⟩

/-- The value of the cosine at a convergent sequence, as an element of the ring. -/
def cosAt (D : RatioInterval) (x : Nat → RatioInterval) (cx : Convergent x)
    (hx : ∀ n, Inside (x n) D) : ConvergentSequence :=
  ⟨(cos D).along x, (cos D).convergent_along cx hx⟩

/-- `sin(x + pi) = -sin x` and `cos(x + pi) = -cos x`. -/
theorem sin_cos_add_pi (cx : Convergent x) (cz : Convergent z) (hx : ∀ n, Inside (x n) D)
    (hz : ∀ n, Inside (z n) F)
    (e : RatioInterval.Sequence.Overlap z (RatioInterval.Sequence.add x pi)) :
    And (RatioInterval.Sequence.Overlap ((sin F).along z)
        (RatioInterval.Sequence.neg ((sin D).along x)))
      (RatioInterval.Sequence.Overlap ((cos F).along z)
        (RatioInterval.Sequence.neg ((cos D).along x))) :=
  have cp := isDyadic_pi.convergent
  let P := pi Nat.zero
  let s := sinAt D x cx hx
  let c := cosAt D x cx hx
  let S := sinAt P pi cp pi_inside
  let C := cosAt P pi cp pi_inside
  have vs : convergentRing.eqv S convergentRing.zero := sin_pi pi_inside
  have vc : convergentRing.eqv C (convergentRing.neg convergentRing.one) := cos_pi pi_inside
  let Z := sinAt F z cz hz
  let W := cosAt F z cz hz
  have sine : convergentRing.eqv Z (convergentRing.add (convergentRing.mul s C)
      (convergentRing.mul c S)) := sin_add cx cp cz hx pi_inside hz e
  have cosine : convergentRing.eqv W (convergentRing.add (convergentRing.mul c C)
      (convergentRing.neg (convergentRing.mul s S))) := cos_add cx cp cz hx pi_inside hz e
  let vars := Variables.cons s (.cons c (.cons S (.cons C (.nil convergentRing))))
  And.intro
    (convergentRingLaws.trans sine (proveOf₂ convergentRingLaws vars
      ((e0.mul e3).add (e1.mul e2)) e0.neg e0 e3 Expr.one.neg e1 e2 .zero vc vs rfl))
    (convergentRingLaws.trans cosine (proveOf₂ convergentRingLaws vars
      ((e1.mul e3).add (e0.mul e2).neg) e1.neg e1 e3 Expr.one.neg e0.neg e2 .zero vc vs rfl))

/-- `sin(x + 2 pi) = sin x` and `cos(x + 2 pi) = cos x`: sine and cosine have the period
`2 pi`. -/
theorem sin_cos_add_two_pi (cx : Convergent x) (cz : Convergent z) (hx : ∀ n, Inside (x n) D)
    (hz : ∀ n, Inside (z n) F) (e : RatioInterval.Sequence.Overlap z
      (RatioInterval.Sequence.add x (RatioInterval.Sequence.add pi pi))) :
    And (RatioInterval.Sequence.Overlap ((sin F).along z) ((sin D).along x))
      (RatioInterval.Sequence.Overlap ((cos F).along z) ((cos D).along x)) :=
  let X : ConvergentSequence := ⟨x, cx⟩
  let Z : ConvergentSequence := ⟨z, cz⟩
  let m := convergentRing.add X piElement
  have inM (n : Nat) : Inside (m.val n) (m.val Nat.zero) :=
    m.property.nested Nat.zero n (Nat.zero_le n)
  have given : convergentRing.eqv Z (convergentRing.add X (convergentRing.add piElement
      piElement)) := e
  have step : convergentRing.eqv Z (convergentRing.add m piElement) :=
    convergentRingLaws.trans given
      (convergentRingLaws.symm (convergentRingLaws.add_assoc X piElement piElement))
  have first := sin_cos_add_pi cx m.property hx inM (convergentRingLaws.refl m)
  have second := sin_cos_add_pi m.property cz inM hz step
  let s := sinAt D x cx hx
  let c := cosAt D x cx hx
  let S := sinAt (m.val Nat.zero) m.val m.property inM
  let C := cosAt (m.val Nat.zero) m.val m.property inM
  have s1 : convergentRing.eqv S (convergentRing.neg s) := first.left
  have c1 : convergentRing.eqv C (convergentRing.neg c) := first.right
  have s2 : convergentRing.eqv (sinAt F z cz hz) (convergentRing.neg S) := second.left
  have c2 : convergentRing.eqv (cosAt F z cz hz) (convergentRing.neg C) := second.right
  And.intro
    (convergentRingLaws.trans s2 (convergentRingLaws.trans (convergentRingLaws.neg_congr s1)
      (convergentRingLaws.neg_neg s)))
    (convergentRingLaws.trans c2 (convergentRingLaws.trans (convergentRingLaws.neg_congr c1)
      (convergentRingLaws.neg_neg c)))

/-- `sin(-x) = -sin x` and `cos(-x) = cos x` for a sequence `x` of intervals. -/
theorem sin_cos_neg
    (e : RatioInterval.Sequence.Overlap z (RatioInterval.Sequence.neg x)) :
    And (RatioInterval.Sequence.Overlap ((sin F).along z)
        (RatioInterval.Sequence.neg ((sin D).along x)))
      (RatioInterval.Sequence.Overlap ((cos F).along z) ((cos D).along x)) :=
  And.intro (fun n => PowerSeries.overlap_sin_neg F D (e n) n)
    (fun n => PowerSeries.overlap_cos_neg F D (e n) n)

/-- `sin(pi - x) = sin x` and `cos(pi - x) = -cos x`. -/
theorem sin_cos_pi_sub (cx : Convergent x) (cz : Convergent z) (hx : ∀ n, Inside (x n) D)
    (hz : ∀ n, Inside (z n) F) (e : RatioInterval.Sequence.Overlap z
      (RatioInterval.Sequence.add pi (RatioInterval.Sequence.neg x))) :
    And (RatioInterval.Sequence.Overlap ((sin F).along z) ((sin D).along x))
      (RatioInterval.Sequence.Overlap ((cos F).along z)
        (RatioInterval.Sequence.neg ((cos D).along x))) :=
  let X : ConvergentSequence := ⟨x, cx⟩
  let Z : ConvergentSequence := ⟨z, cz⟩
  have inN (n : Nat) : Inside (RatioInterval.Sequence.neg x n) D.neg :=
    RatioInterval.inside_neg_iff.mpr (hx n)
  have given : convergentRing.eqv Z (convergentRing.add piElement (convergentRing.neg X)) := e
  have turned := sin_cos_add_pi cx.neg cz inN hz (convergentRingLaws.trans given
    (convergentRingLaws.add_comm piElement (convergentRing.neg X)))
  have reflected := sin_cos_neg (F := D.neg) (D := D)
    (RatioInterval.Sequence.overlap_self_iff.mpr cx.neg.ordered)
  let s := sinAt D x cx hx
  let c := cosAt D x cx hx
  let S := sinAt D.neg _ cx.neg inN
  let C := cosAt D.neg _ cx.neg inN
  have s1 : convergentRing.eqv S (convergentRing.neg s) := reflected.left
  have c1 : convergentRing.eqv C c := reflected.right
  have s2 : convergentRing.eqv (sinAt F z cz hz) (convergentRing.neg S) := turned.left
  have c2 : convergentRing.eqv (cosAt F z cz hz) (convergentRing.neg C) := turned.right
  And.intro
    (convergentRingLaws.trans s2 (convergentRingLaws.trans (convergentRingLaws.neg_congr s1)
      (convergentRingLaws.neg_neg s)))
    (convergentRingLaws.trans c2 (convergentRingLaws.neg_congr c1))

/-- `sin(pi / 2 - x) = cos x` and `cos(pi / 2 - x) = sin x`. -/
theorem sin_cos_halfPi_sub (cx : Convergent x) (cz : Convergent z) (hx : ∀ n, Inside (x n) D)
    (hz : ∀ n, Inside (z n) F) (e : RatioInterval.Sequence.Overlap z
      (RatioInterval.Sequence.add halfPi (RatioInterval.Sequence.neg x))) :
    And (RatioInterval.Sequence.Overlap ((sin F).along z) ((cos D).along x))
      (RatioInterval.Sequence.Overlap ((cos F).along z) ((sin D).along x)) :=
  have ch := isDyadic_halfPi.convergent
  let H := halfPi Nat.zero
  have inN (n : Nat) : Inside (RatioInterval.Sequence.neg x n) D.neg :=
    RatioInterval.inside_neg_iff.mpr (hx n)
  have reflected := sin_cos_neg (F := D.neg) (D := D)
    (RatioInterval.Sequence.overlap_self_iff.mpr cx.neg.ordered)
  let s := sinAt D x cx hx
  let c := cosAt D x cx hx
  let S := sinAt D.neg _ cx.neg inN
  let C := cosAt D.neg _ cx.neg inN
  let A := sinAt H halfPi ch halfPi_inside
  let B := cosAt H halfPi ch halfPi_inside
  have a1 : convergentRing.eqv A convergentRing.one := sin_halfPi halfPi_inside
  have b0 : convergentRing.eqv B convergentRing.zero := cos_halfPi halfPi_inside
  have s1 : convergentRing.eqv S (convergentRing.neg s) := reflected.left
  have c1 : convergentRing.eqv C c := reflected.right
  have sine : convergentRing.eqv (sinAt F z cz hz) (convergentRing.add (convergentRing.mul A C)
      (convergentRing.mul B S)) := sin_add ch cx.neg cz halfPi_inside inN hz e
  have cosine : convergentRing.eqv (cosAt F z cz hz) (convergentRing.add (convergentRing.mul B C)
      (convergentRing.neg (convergentRing.mul A S))) :=
    cos_add ch cx.neg cz halfPi_inside inN hz e
  let vars := Variables.cons A (.cons B (.cons S (.cons C (.nil convergentRing))))
  And.intro
    (convergentRingLaws.trans sine (convergentRingLaws.trans (proveOf₂ convergentRingLaws vars
      ((e0.mul e3).add (e1.mul e2)) e3 e3 e0 .one e2 e1 .zero a1 b0 rfl) c1))
    (convergentRingLaws.trans cosine (convergentRingLaws.trans (proveOf₂ convergentRingLaws vars
      ((e1.mul e3).add (e0.mul e2).neg) e2.neg e2.neg e0 .one e3 e1 .zero a1 b0 rfl)
      (convergentRingLaws.trans (convergentRingLaws.neg_congr s1)
        (convergentRingLaws.neg_neg s))))

end Omega.Pi
