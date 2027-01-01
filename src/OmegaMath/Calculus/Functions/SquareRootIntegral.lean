/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Functions.PrimitiveRules
public import OmegaMath.Calculus.Functions.SquareRoot

/-!
Omega original.

The function `x ↦ (2 / 3) x √x` is a primitive of the square root on every rational interval of
nonnegative numbers, so the integral of the square root from `a` to `b` is
`(2 / 3) (b √b - a √a)`.

The proof compares rational approximations. If `u² ≤ x` and `y ≤ v²` for nonnegative numbers, then
`y (2 v - 3 u) + x u ≥ 0`, because `(v - u)² (2 v + u) ≥ 0`.
-/

noncomputable section

@[expose] public section

namespace Omega.SquareRoot

open Omega.Polynomial (Variables prove e0 e1 e2 e3)
open FiniteRatio (Le Equivalent zero one natDiv)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Same Inside Ordered point)
open Integral (StreamExtension)

/-- If `u, v, y ≥ 0`, `u² ≤ x` and `y ≤ v²`, then `y (2 v - 3 u) + x u ≥ 0`. -/
theorem tangent_nonneg {u v x y : FiniteRatio} (hu : Le zero u) (hv : Le zero v)
    (hy : Le zero y) (hx : Le (u.mul u) x) (h : Le y (v.mul v)) :
    Le zero ((y.mul ((v.add v).sub (u.add (u.add u)))).add (x.mul u)) :=
  let t := (v.add v).sub (u.add (u.add u))
  have cube : Le ((u.mul u).mul u) (x.mul u) := FiniteRatio.mul_le_mul_of_nonneg_right hu hx
  (FiniteRatio.le_total zero t).elim
    (fun pos => ratioOrderedLaws.add_nonneg (FiniteRatio.mul_nonneg hy pos)
      (FiniteRatio.le_trans (FiniteRatio.mul_nonneg (ratioOrderedLaws.square_nonneg u) hu) cube))
    (fun neg =>
      have square : Le zero (((v.sub u).mul (v.sub u)).mul ((v.add v).add u)) :=
        FiniteRatio.mul_nonneg (ratioOrderedLaws.square_nonneg _)
          (ratioOrderedLaws.add_nonneg (ratioOrderedLaws.add_nonneg hv hv) hu)
      FiniteRatio.le_trans square (FiniteRatio.le_trans (FiniteRatio.le_of_equivalent
          (prove rationalRing rationalRingLaws
            (.cons u (.cons v (Variables.nil rationalRing)))
            (.mul (.mul (.sub e1 e0) (.sub e1 e0)) (.add (.add e1 e1) e0))
            (.add (.mul (.mul e1 e1) (.sub (.add e1 e1) (.add e0 (.add e0 e0))))
              (.mul (.mul e0 e0) e0)) rfl))
        (FiniteRatio.add_le_add (FiniteRatio.mul_le_mul_of_nonpos_right neg h) cube)))

/-- The number two thirds. -/
def twoThirds : FiniteRatio := natDiv Nat.one.succ Nat.one.succ.succ

private theorem three_twoThirds (z : FiniteRatio) :
    Equivalent ((twoThirds.mul z).add ((twoThirds.mul z).add (twoThirds.mul z))) (z.add z) :=
  have whole : Equivalent (twoThirds.add (twoThirds.add twoThirds)) (one.add one) := rfl
  equivalent_trans (prove rationalRing rationalRingLaws
      (.cons twoThirds (.cons z (Variables.nil rationalRing)))
      (.add (.mul e0 e1) (.add (.mul e0 e1) (.mul e0 e1)))
      (.mul (.add e0 (.add e0 e0)) e1) rfl)
    (equivalent_trans (FiniteRatio.mul_congr whole (equivalent_refl z))
      (prove rationalRing rationalRingLaws (.cons z (Variables.nil rationalRing))
        (.mul (.add .one .one) e0) (.add e0 e0) rfl))

private theorem le_of_three {a b : FiniteRatio}
    (h : Le (a.add (a.add a)) (b.add (b.add b))) : Le a b :=
  (FiniteRatio.lt_or_le b a).elim (fun s => False.elim (FiniteRatio.lt_iff_not_le.mp
    (FiniteRatio.add_lt_add_of_lt_of_le s (FiniteRatio.add_le_add s.left s.left)) h)) (fun l => l)

/-- The function `x ↦ (2 / 3) x √x` on an interval of nonnegative numbers as a stream extension. -/
def sqrtPrimitive (D : RatioInterval) (h : Le zero D.lower) : StreamExtension D :=
  ((StreamExtension.identity D).mul (sqrt D h)).smul twoThirds

/-- The function `x ↦ (2 / 3) x √x` is a primitive of the square root: for rational `x ≤ y` in `D`
the difference of its values at `y` and `x` overlaps `(y - x) √[x, y]` at every level. -/
theorem primitive_sqrt (D : RatioInterval) (h : Le zero D.lower) :
    (sqrt D h).Primitive (sqrtPrimitive D h).value D :=
  fun x y l g n =>
    let F := sqrt D h
    let X := F.value x n
    let Y := F.value y n
    have hx : Le zero x := FiniteRatio.le_trans h g.left
    have hy : Le zero y := FiniteRatio.le_trans hx l
    have inX : Inside (point x) D := And.intro g.left (FiniteRatio.le_trans l g.right)
    have inY : Inside (point y) D := And.intro (FiniteRatio.le_trans g.left l) g.right
    have oX : Ordered X := F.ordered_value inX n
    have oY : Ordered Y := F.ordered_value inY n
    have bX := sqrt_bounds h (RatioInterval.ordered_point x) inX n
    have bY := sqrt_bounds h (RatioInterval.ordered_point y) inY n
    have uX : Le zero X.upper := FiniteRatio.le_trans bX.left oX
    have uY : Le zero Y.upper := FiniteRatio.le_trans bY.left oY
    have hr : Le zero twoThirds := FiniteRatio.natDiv_nonneg _ _
    have scaled {z : FiniteRatio} {J : RatioInterval} (hz : Le zero z) (o : Ordered J) :
        Same ((point twoThirds).mul ((point z).mul J))
          ⟨twoThirds.mul (z.mul J.lower), twoThirds.mul (z.mul J.upper)⟩ :=
      RatioInterval.same_trans (RatioInterval.mul_congr (RatioInterval.same_refl _)
          (RatioInterval.point_mul_of_nonneg hz o))
        (RatioInterval.point_mul_of_nonneg hr (FiniteRatio.mul_le_mul_of_nonneg_left hz o))
    have right : Same ((point (y.sub x)).mul ((F.map n).toFun ⟨x, y⟩))
        ⟨(y.sub x).mul X.lower, (y.sub x).mul Y.upper⟩ :=
      RatioInterval.point_mul_of_nonneg (FiniteRatio.sub_nonneg_iff.mpr l)
        ((F.map n).ordered ⟨x, y⟩ l g)
    have left : Same (((sqrtPrimitive D h).value y n).add ((sqrtPrimitive D h).value x n).neg)
        ⟨(twoThirds.mul (y.mul Y.lower)).sub (twoThirds.mul (x.mul X.upper)),
          (twoThirds.mul (y.mul Y.upper)).sub (twoThirds.mul (x.mul X.lower))⟩ :=
      RatioInterval.add_congr (scaled hy oY) (RatioInterval.neg_congr (scaled hx oX))
    have triple (p q : FiniteRatio) : Equivalent
        (((twoThirds.mul p).sub (twoThirds.mul q)).add
          (((twoThirds.mul p).sub (twoThirds.mul q)).add
            ((twoThirds.mul p).sub (twoThirds.mul q))))
        ((p.add p).sub (q.add q)) :=
      equivalent_trans (prove rationalRing rationalRingLaws
          (.cons (twoThirds.mul p) (.cons (twoThirds.mul q) (Variables.nil rationalRing)))
          (.add (.sub e0 e1) (.add (.sub e0 e1) (.sub e0 e1)))
          (.sub (.add e0 (.add e0 e0)) (.add e1 (.add e1 e1))) rfl)
        (FiniteRatio.add_congr (three_twoThirds p) (FiniteRatio.neg_congr (three_twoThirds q)))
    have first : Le ((twoThirds.mul (y.mul Y.lower)).sub (twoThirds.mul (x.mul X.upper)))
        ((y.sub x).mul Y.upper) :=
      FiniteRatio.le_trans
        (le_of_three (b := (y.sub x).mul Y.lower) (FiniteRatio.sub_nonneg_iff.mp
          (FiniteRatio.le_congr (equivalent_refl zero)
            (equivalent_trans (prove rationalRing rationalRingLaws
                (.cons x (.cons y (.cons X.upper (.cons Y.lower (Variables.nil rationalRing)))))
                (.add (.mul e0 (.sub (.add e2 e2) (.add e3 (.add e3 e3)))) (.mul e1 e3))
                (.sub (.add (.mul (.sub e1 e0) e3)
                    (.add (.mul (.sub e1 e0) e3) (.mul (.sub e1 e0) e3)))
                  (.sub (.add (.mul e1 e3) (.mul e1 e3)) (.add (.mul e0 e2) (.mul e0 e2)))) rfl)
              (FiniteRatio.add_congr (equivalent_refl _)
                (FiniteRatio.neg_congr (equivalent_symm (triple _ _)))))
            (tangent_nonneg bY.left uX hx bY.right.left bX.right.right))))
        (FiniteRatio.mul_le_mul_of_nonneg_left (FiniteRatio.sub_nonneg_iff.mpr l) oY)
    have second : Le ((y.sub x).mul X.lower)
        ((twoThirds.mul (y.mul Y.upper)).sub (twoThirds.mul (x.mul X.lower))) :=
      le_of_three (FiniteRatio.sub_nonneg_iff.mp
        (FiniteRatio.le_congr (equivalent_refl zero)
          (equivalent_trans (prove rationalRing rationalRingLaws
              (.cons x (.cons y (.cons X.lower (.cons Y.upper (Variables.nil rationalRing)))))
              (.add (.mul e1 (.sub (.add e3 e3) (.add e2 (.add e2 e2)))) (.mul e0 e2))
              (.sub (.sub (.add (.mul e1 e3) (.mul e1 e3)) (.add (.mul e0 e2) (.mul e0 e2)))
                (.add (.mul (.sub e1 e0) e2)
                  (.add (.mul (.sub e1 e0) e2) (.mul (.sub e1 e0) e2)))) rfl)
            (FiniteRatio.add_congr (equivalent_symm (triple _ _)) (equivalent_refl _)))
          (tangent_nonneg bX.left uY hy bX.right.left bY.right.right)))
    RatioInterval.overlap_congr (RatioInterval.same_symm left) (RatioInterval.same_symm right)
      (And.intro first second)

/-- The integral of the square root from `a` to `b` overlaps `(2 / 3) (b √b - a √a)`, for rational
`0 ≤ a ≤ b`. -/
theorem integral_sqrt {D : RatioInterval} (h : Le zero D.lower) {a b : FiniteRatio} (hab : Le a b)
    (g : Inside ⟨a, b⟩ D) :
    RatioInterval.Sequence.Overlap ((sqrt D h).integral a b)
      ((sqrtPrimitive D h).difference b a) :=
  (primitive_sqrt D h).overlap_integral hab g

end Omega.SquareRoot
