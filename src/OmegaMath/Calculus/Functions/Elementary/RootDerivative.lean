/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Functions.Elementary.Reciprocal
public import OmegaMath.Calculus.Functions.SquareRootIntegral

/-!
Omega original.

The derivative of the square root and the square root of a stream extension. On an interval of
positive numbers the derivative of `√x` is `√x / (2 x)`, which is the same function as `1 / (2 √x)`.
If the values of `F` lie in such an interval, `√F` is a stream extension, its square is `F`, and its
derivative is `F' / (2 √F)`.
-/

noncomputable section

@[expose] public section

namespace Omega.SquareRoot

open Omega.Polynomial (Variables prove e0 e1 e2 e3 e4)
open FiniteRatio (Le Lt Equivalent zero one)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Same Inside Ordered Overlap Mem AvoidsZero point inside_trans inside_refl)
open RatioInterval.Sequence (Convergent overlap_mono left_inside right_inside)
open Integral (StreamExtension)
open Integral.StreamExtension (reciprocal)

variable {D E K : RatioInterval}

/-- An ordered interval with positive lower endpoint avoids zero. -/
theorem avoidsZero_of_pos (o : Ordered D) (h : Lt zero D.lower) : AvoidsZero D :=
  Or.inl (And.intro h (FiniteRatio.lt_of_lt_of_le h o))

/-- The function `√x / (2 x)` on an interval of positive numbers. -/
def slope (D : RatioInterval) (o : Ordered D) (h : Lt zero D.lower) : StreamExtension D :=
  ((sqrt D (FiniteRatio.le_of_lt h)).mul (reciprocal D (avoidsZero_of_pos o h))).smul one.half

private theorem halved {z : FiniteRatio} (hz : Lt zero z) (w : FiniteRatio) :
    Equivalent ((one.half.mul z.inv).mul (z.mul (w.add w))) w :=
  equivalent_trans (prove rationalRing rationalRingLaws
      (.cons one.half (.cons z (.cons z.inv (.cons w (Variables.nil rationalRing)))))
      (.mul (.mul e0 e2) (.mul e1 (.add e3 e3))) (.mul (.mul (.add e0 e0) (.mul e1 e2)) e3) rfl)
    (equivalent_trans (FiniteRatio.mul_congr (equivalent_trans
        (FiniteRatio.mul_congr (FiniteRatio.half_add_half one)
          (FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos hz)))
        (FiniteRatio.one_mul one)) (equivalent_refl w))
      (FiniteRatio.one_mul w))

private theorem weight_nonneg {z : FiniteRatio} (hz : Lt zero z) :
    Le zero (one.half.mul z.inv) :=
  FiniteRatio.mul_nonneg (FiniteRatio.le_of_lt (FiniteRatio.half_pos FiniteRatio.zero_lt_one))
    (FiniteRatio.le_of_lt (FiniteRatio.inv_pos_iff.mpr hz))

/-- The derivative of `√x` on an interval of positive numbers is `√x / (2 x)`. -/
theorem primitive_slope (o : Ordered D) (h : Lt zero D.lower) :
    (slope D o h).Primitive (sqrt D (FiniteRatio.le_of_lt h)).value D :=
  fun x y l i n =>
    let I : RatioInterval := ⟨x, y⟩
    let k := FiniteRatio.le_of_lt h
    let F := sqrt D k
    let X := F.value x n
    let Y := F.value y n
    let V := (F.map n).toFun I
    let d := y.sub x
    have hx : Lt zero x := FiniteRatio.lt_of_lt_of_le h i.left
    have hy : Lt zero y := FiniteRatio.lt_of_lt_of_le hx l
    have inX : Inside (point x) D := inside_trans (left_inside l) i
    have inY : Inside (point y) D := inside_trans (right_inside l) i
    have bX := sqrt_bounds k (RatioInterval.ordered_point x) inX n
    have bY := sqrt_bounds k (RatioInterval.ordered_point y) inY n
    have uX : Le zero X.upper := FiniteRatio.le_trans bX.left (F.ordered_value inX n)
    have uY : Le zero Y.upper := FiniteRatio.le_trans bY.left (F.ordered_value inY n)
    have oV : Ordered V := (F.map n).ordered I l i
    have pV : Le zero V.lower := (sqrt_bounds (I := I) k l i n).left
    have lowV : Le V.lower X.lower :=
      ((F.map n).inside (point x) I (RatioInterval.ordered_point x) (left_inside l) i).left
    have highV : Le Y.upper V.upper :=
      ((F.map n).inside (point y) I (RatioInterval.ordered_point y) (right_inside l) i).right
    have hd : Le zero d := FiniteRatio.sub_nonneg_iff.mpr l
    have hh : Le zero one.half :=
      FiniteRatio.le_of_lt (FiniteRatio.half_pos FiniteRatio.zero_lt_one)
    have pI : Le zero I.inv.lower := FiniteRatio.le_of_lt (FiniteRatio.inv_pos_iff.mpr hy)
    have oI : Ordered I.inv := FiniteRatio.inv_le_inv_of_pos hx l
    have corner (a b : FiniteRatio) : Equivalent (d.mul (one.half.mul (a.mul b)))
        ((one.half.mul b).mul (d.mul a)) :=
      prove rationalRing rationalRingLaws
        (.cons d (.cons one.half (.cons a (.cons b (Variables.nil rationalRing)))))
        (.mul e0 (.mul e1 (.mul e2 e3))) (.mul (.mul e1 e3) (.mul e0 e2)) rfl
    have product := RatioInterval.mul_same_of_nonneg pV pI oV oI
    have oP : Ordered (V.mul I.inv) := RatioInterval.ordered_mul _ _
    have scaled : Same ((point one.half).mul (V.mul I.inv))
        ⟨one.half.mul (V.lower.mul y.inv), one.half.mul (V.upper.mul x.inv)⟩ :=
      RatioInterval.same_trans (RatioInterval.point_mul_of_nonneg hh oP)
      (And.intro (FiniteRatio.mul_congr (equivalent_refl _) product.left)
        (FiniteRatio.mul_congr (equivalent_refl _) product.right))
    have right : Same ((point d).mul (((slope D o h).map n).toFun I))
        ⟨(one.half.mul y.inv).mul (d.mul V.lower), (one.half.mul x.inv).mul (d.mul V.upper)⟩ :=
      RatioInterval.same_trans
        (RatioInterval.point_mul_of_nonneg hd (RatioInterval.ordered_mul _ _))
        (And.intro
          (equivalent_trans (FiniteRatio.mul_congr (equivalent_refl _) scaled.left)
            (corner V.lower y.inv))
          (equivalent_trans (FiniteRatio.mul_congr (equivalent_refl _) scaled.right)
            (corner V.upper x.inv)))
    have first : Le (Y.lower.sub X.upper) ((one.half.mul x.inv).mul (d.mul V.upper)) :=
      let w := Y.lower.sub X.upper
      have tangent : Le (x.mul (w.add w)) (d.mul Y.lower) :=
        FiniteRatio.sub_nonneg_iff.mp (FiniteRatio.le_congr (equivalent_refl zero)
          (prove rationalRing rationalRingLaws
            (.cons x (.cons y (.cons X.upper (.cons Y.lower (Variables.nil rationalRing)))))
            (.add (.mul e0 (.sub (.add e2 e2) (.add e3 (.add e3 e3)))) (.mul e1 e3))
            (.sub (.mul (.sub e1 e0) e3) (.mul e0 (.add (.sub e3 e2) (.sub e3 e2)))) rfl)
          (tangent_nonneg bY.left uX (FiniteRatio.le_of_lt hx) bY.right.left bX.right.right))
      FiniteRatio.le_congr (halved hx w) (equivalent_refl _)
        (FiniteRatio.mul_le_mul_of_nonneg_left (weight_nonneg hx) (FiniteRatio.le_trans tangent
          (FiniteRatio.mul_le_mul_of_nonneg_left hd
            (FiniteRatio.le_trans (F.ordered_value inY n) highV))))
    have second : Le ((one.half.mul y.inv).mul (d.mul V.lower)) (Y.upper.sub X.lower) :=
      let w := Y.upper.sub X.lower
      have tangent : Le (d.mul X.lower) (y.mul (w.add w)) :=
        FiniteRatio.sub_nonneg_iff.mp (FiniteRatio.le_congr (equivalent_refl zero)
          (prove rationalRing rationalRingLaws
            (.cons x (.cons y (.cons X.lower (.cons Y.upper (Variables.nil rationalRing)))))
            (.add (.mul e1 (.sub (.add e3 e3) (.add e2 (.add e2 e2)))) (.mul e0 e2))
            (.sub (.mul e1 (.add (.sub e3 e2) (.sub e3 e2))) (.mul (.sub e1 e0) e2)) rfl)
          (tangent_nonneg bX.left uY (FiniteRatio.le_of_lt hy) bX.right.left bY.right.right))
      FiniteRatio.le_congr (equivalent_refl _) (halved hy w)
        (FiniteRatio.mul_le_mul_of_nonneg_left (weight_nonneg hy) (FiniteRatio.le_trans
          (FiniteRatio.mul_le_mul_of_nonneg_left hd lowV) tangent))
    RatioInterval.overlap_congr (RatioInterval.same_refl _) (RatioInterval.same_symm right)
      (And.intro first second)

/-! ### The form `1 / (2 √x)` -/

/-- An interval that contains the square roots of the numbers in `D`. -/
def rootRange (D : RatioInterval) : RatioInterval :=
  ⟨FiniteRatio.min one D.lower, FiniteRatio.max one D.upper⟩

/-- The endpoints of the range of the square root are in order. -/
theorem ordered_rootRange (D : RatioInterval) : Ordered (rootRange D) :=
  FiniteRatio.le_trans (FiniteRatio.min_le_left _ _) (FiniteRatio.le_max_left _ _)

/-- If `D.lower > 0`, the range of the square root has a positive lower endpoint. -/
theorem rootRange_pos (h : Lt zero D.lower) : Lt zero (rootRange D).lower :=
  FiniteRatio.min_elim (Lt zero) FiniteRatio.zero_lt_one h

/-- The square roots of the rational points of `D` lie in the computed range. -/
theorem staysIn_rootRange (h : Lt zero D.lower) :
    (sqrt D (FiniteRatio.le_of_lt h)).StaysIn D (rootRange D) :=
  fun x hx n =>
    let F := sqrt D (FiniteRatio.le_of_lt h)
    have b := sqrt_bounds (FiniteRatio.le_of_lt h) (RatioInterval.ordered_point x) hx n
    have u : Le zero (F.value x n).upper := FiniteRatio.le_trans b.left (F.ordered_value hx n)
    let r := (rootRange D).lower
    let R := (rootRange D).upper
    have hr : Le zero r := FiniteRatio.le_of_lt (rootRange_pos h)
    have hR : Le one R := FiniteRatio.le_max_left _ _
    have pR : Le zero R := FiniteRatio.le_trans (FiniteRatio.le_of_lt FiniteRatio.zero_lt_one) hR
    have low : Le (r.mul r) r := FiniteRatio.le_congr (equivalent_refl _) (FiniteRatio.one_mul r)
      (FiniteRatio.mul_le_mul_of_nonneg_right hr (FiniteRatio.min_le_left _ _))
    have high : Le R (R.mul R) := FiniteRatio.le_congr (FiniteRatio.one_mul R) (equivalent_refl _)
      (FiniteRatio.mul_le_mul_of_nonneg_right pR hR)
    And.intro
      (le_of_square_le pR (FiniteRatio.le_trans b.right.left (FiniteRatio.le_trans hx.right
        (FiniteRatio.le_trans (FiniteRatio.le_max_right _ _) high))))
      (le_of_square_le u (FiniteRatio.le_trans low (FiniteRatio.le_trans
        (FiniteRatio.min_le_right _ _) (FiniteRatio.le_trans hx.left b.right.right))))

/-- The function `1 / √x` on an interval of positive numbers. -/
def inverseRoot (D : RatioInterval) (h : Lt zero D.lower) : StreamExtension D :=
  (sqrt D (FiniteRatio.le_of_lt h)).reciprocalOf (rootRange D) (ordered_rootRange D)
    (avoidsZero_of_pos (ordered_rootRange D) (rootRange_pos h))

/-- The functions `√x / x` and `1 / √x` have the same values. -/
theorem agree_inverseRoot (o : Ordered D) (h : Lt zero D.lower) :
    ((sqrt D (FiniteRatio.le_of_lt h)).mul (reciprocal D (avoidsZero_of_pos o h))).Agree
      (inverseRoot D h) D :=
  fun x hx =>
    let k := FiniteRatio.le_of_lt h
    let F := sqrt D k
    let R := reciprocal D (avoidsZero_of_pos o h)
    let A := inverseRoot D h
    have px : Lt zero x := FiniteRatio.lt_of_lt_of_le h hx.left
    have unit (n : Nat) : Inside (point one) ((F.value x n).mul (A.value x n)) :=
      (RatioInterval.mem_iff_of_ordered (RatioInterval.ordered_mul _ _)).mp
        (F.mul_reciprocalOf (ordered_rootRange D)
          (avoidsZero_of_pos (ordered_rootRange D) (rootRange_pos h)) (inside_refl D)
          (staysIn_rootRange h) hx n)
    have cancel (n : Nat) :
        Inside (point one) (((F.value x n).mul (F.value x n)).mul (R.value x n)) :=
      (RatioInterval.mem_iff_of_ordered (RatioInterval.ordered_mul _ _)).mp
        (RatioInterval.mem_congr (FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos px))
          (RatioInterval.mem_mul (RatioInterval.mem_of_inside (RatioInterval.ordered_point x)
              (inside_sqrt_mul_self k (RatioInterval.ordered_point x) hx n)
              (RatioInterval.mem_point x))
            (RatioInterval.mem_point x.inv)))
    have alone {J P : RatioInterval} (oJ : Ordered J) (i : Inside (point one) P) :
        Inside J (P.mul J) :=
      inside_trans (RatioInterval.inside_of_same (RatioInterval.same_symm
          ((RatioInterval.one_mul_iff J).mpr oJ)))
        (RatioInterval.mul_inside (RatioInterval.ordered_point one) oJ i (inside_refl J))
    have arrange (S A R : RatioInterval) :
        Same (((S.mul S).mul R).mul A) ((S.mul A).mul (S.mul R)) :=
      RatioInterval.same_trans (RatioInterval.mul_congr (RatioInterval.mul_assoc S S R)
          (RatioInterval.same_refl A))
        (RatioInterval.same_trans (RatioInterval.mul_comm _ A)
          (RatioInterval.same_trans (RatioInterval.same_symm (RatioInterval.mul_assoc A S _))
            (RatioInterval.mul_congr (RatioInterval.mul_comm A S) (RatioInterval.same_refl _))))
    have cA := A.convergent_value hx
    have cQ := (F.mul R).convergent_value hx
    have total := ((F.convergent_value hx).mul cA).mul cQ
    RatioInterval.Sequence.overlap_trans_of_convergent cQ.nested total cA.nested
      (RatioInterval.Sequence.overlap_of_contained cQ.ordered
        (fun n => alone (cQ.ordered n) (unit n)))
      (RatioInterval.Sequence.overlap_symm (RatioInterval.Sequence.overlap_of_contained cA.ordered
        (fun n => inside_trans (alone (cA.ordered n) (cancel n))
          (RatioInterval.inside_of_same (arrange _ _ _)))))

/-- The derivative of `√x` on an interval of positive numbers is `1 / (2 √x)`. -/
theorem primitive_inverseRoot (o : Ordered D) (h : Lt zero D.lower) :
    ((inverseRoot D h).smul one.half).Primitive (sqrt D (FiniteRatio.le_of_lt h)).value D :=
  (primitive_slope o h).of_agree (inside_refl D) (inside_refl D)
    (fun _ hx => (sqrt D (FiniteRatio.le_of_lt h)).convergent_value hx)
    (fun x hx n => RatioInterval.overlap_mul ((RatioInterval.overlap_self_iff _).mpr
      (RatioInterval.ordered_point _)) (agree_inverseRoot o h x hx n))

end Omega.SquareRoot

namespace Omega.Integral.StreamExtension

open FiniteRatio (Le Lt zero one)
open RatioInterval (Same Inside Ordered Overlap Mem point inside_trans inside_refl)

variable {D E K : RatioInterval}

/-! ### The square root of a function -/

/-- The function `√F` for a stream extension `F` whose values lie in an ordered interval `E` of
nonnegative numbers. Its rate is the one of `F` after the one of `√x` on `E`. -/
def sqrtOf (F : StreamExtension D) (E : RatioInterval) (o : Ordered E) (h : Le zero E.lower) :
    StreamExtension D := (SquareRoot.sqrt E h).compose F (fun _ => o)

/-- The square of `√F` is `F`. -/
theorem sqrtOf_mul_self (F : StreamExtension D) (o : Ordered E) (h : Le zero E.lower)
    (hK : Inside K D) (s : F.StaysIn K E) :
    ((F.sqrtOf E o h).mul (F.sqrtOf E o h)).Agree F K :=
  fun x hx n =>
    have oJ := F.ordered_value (inside_trans hx hK) n
    have oC := ordered_confineInterval E oJ
    RatioInterval.overlap_of_inside oC
      (SquareRoot.inside_sqrt_mul_self h oC (confineInterval_inside o _) n)
      ((confineInterval_inside_self_iff o).mpr (s x hx n))

/-- No value of `√F` lies below zero. -/
theorem sqrtOf_nonneg (F : StreamExtension D) (o : Ordered E) (h : Le zero E.lower)
    (hK : Inside K D) {x : FiniteRatio} (hx : Inside (point x) K) (n : Nat) :
    Le zero ((F.sqrtOf E o h).value x n).lower :=
  (SquareRoot.sqrt_bounds h (ordered_confineInterval E (F.ordered_value (inside_trans hx hK) n))
    (confineInterval_inside o _) n).left

/-- The rule for the square root: if `f` is the derivative of `F` on `K` and the values of `F` lie
in an interval `E` of positive numbers, then `1 / (2 √F) f` is the derivative of `√F`. -/
theorem Primitive.sqrtOf {f F : StreamExtension D} (hF : f.Primitive F.value K)
    (hK : Inside K D) (o : Ordered E) (h : Lt zero E.lower) (s : F.StaysIn K E) :
    ((((F.sqrtOf E o (FiniteRatio.le_of_lt h)).reciprocalOf (SquareRoot.rootRange E)
        (SquareRoot.ordered_rootRange E) (SquareRoot.avoidsZero_of_pos
          (SquareRoot.ordered_rootRange E) (SquareRoot.rootRange_pos h))).smul one.half).mul
      f).Primitive (F.sqrtOf E o (FiniteRatio.le_of_lt h)).value K :=
  (SquareRoot.primitive_inverseRoot o h).compose hF hK s (fun _ => o)

/-- The values of `√F` lie in the computed range of the square root on `E`, so the reciprocal in the
derivative of `√F` is the reciprocal of `√F`. -/
theorem staysIn_sqrtOf (F : StreamExtension D) (o : Ordered E) (h : Lt zero E.lower)
    (hK : Inside K D) :
    (F.sqrtOf E o (FiniteRatio.le_of_lt h)).StaysIn K (SquareRoot.rootRange E) :=
  fun x hx n =>
    have oJ := F.ordered_value (inside_trans hx hK) n
    have oC := ordered_confineInterval E oJ
    have iC := confineInterval_inside o (F.value x n)
    have left := RatioInterval.Sequence.left_inside oC
    RatioInterval.Sequence.overlap_mono
      (SquareRoot.staysIn_rootRange h _ (inside_trans left iC) n)
      (((SquareRoot.sqrt E (FiniteRatio.le_of_lt h)).map n).inside _ _
        (RatioInterval.ordered_point _) left iC)
      (inside_refl _)

end Omega.Integral.StreamExtension
