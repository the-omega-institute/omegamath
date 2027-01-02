/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Functions.Elementary.Agreement
public import OmegaMath.Calculus.Integral.Reciprocal

/-!
Omega original.

The reciprocal of a stream extension. On an interval whose endpoints have the same sign and are not
zero the function `1 / x` is a stream extension with the rate `ε / (δ⁻² + 1)`, where `δ` is the
distance of the interval from zero, and its derivative is `-(1 / x)²`. If the values of `F` lie in
such an interval, `1 / F` is a stream extension, its product with `F` is one, and its derivative is
`-(1 / F)² F'`.
-/

noncomputable section

@[expose] public section

namespace Omega.Integral

open Omega.Polynomial (Variables prove e0 e1 e2 e3)
open FiniteRatio (Le Lt Equivalent zero one)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Same Inside Ordered Overlap Mem AvoidsZero point inside_trans inside_refl)
open RatioInterval.Sequence (Convergent overlap_mono left_inside right_inside)

variable {D E K : RatioInterval}

/-- An ordered interval inside an interval that avoids zero avoids zero. -/
theorem avoidsZero_of_inside_avoidsZero {I : RatioInterval} (h : AvoidsZero D) (o : Ordered I)
    (i : Inside I D) : AvoidsZero I :=
  h.elim
    (fun p => Or.inl (And.intro (FiniteRatio.lt_of_lt_of_le p.left i.left)
      (FiniteRatio.lt_of_lt_of_le p.left (FiniteRatio.le_trans i.left o))))
    (fun n => Or.inr (And.intro
      (FiniteRatio.lt_of_le_of_lt (FiniteRatio.le_trans o i.right) n.right)
      (FiniteRatio.lt_of_le_of_lt i.right n.right)))

/-- The smaller one of the absolute values of the two endpoints. -/
def gap (D : RatioInterval) : FiniteRatio := FiniteRatio.min D.lower.abs D.upper.abs

/-- The gap of an interval that avoids zero is positive. -/
theorem gap_pos (h : AvoidsZero D) : Lt zero (gap D) :=
  have far {x : FiniteRatio} : Or (Lt zero x) (Lt x zero) → Lt zero x.abs := fun s =>
    s.elim (fun p => FiniteRatio.lt_of_lt_of_le p (FiniteRatio.le_abs_self x))
      (fun n => FiniteRatio.lt_of_lt_of_le (FiniteRatio.neg_pos_of_neg n)
        (FiniteRatio.neg_le_abs x))
  FiniteRatio.min_elim (Lt zero)
    (far (h.elim (fun p => Or.inl p.left) (fun n => Or.inr n.left)))
    (far (h.elim (fun p => Or.inl p.right) (fun n => Or.inr n.right)))

/-- Every point of an interval that avoids zero has at least the absolute value of the gap. -/
theorem gap_le_abs (h : AvoidsZero D) {x : FiniteRatio} (hx : Inside (point x) D) :
    Le (gap D) x.abs :=
  h.elim
    (fun p => FiniteRatio.le_trans (FiniteRatio.min_le_left _ _)
      (FiniteRatio.le_trans (FiniteRatio.le_of_equivalent
          (FiniteRatio.abs_of_nonneg (FiniteRatio.le_of_lt p.left)))
        (FiniteRatio.le_trans hx.left (FiniteRatio.le_abs_self x))))
    (fun n => FiniteRatio.le_trans (FiniteRatio.min_le_right _ _)
      (FiniteRatio.le_trans (FiniteRatio.le_of_equivalent
          (FiniteRatio.abs_of_nonpos (FiniteRatio.le_of_lt n.right)))
        (FiniteRatio.le_trans (FiniteRatio.neg_le_neg hx.right) (FiniteRatio.neg_le_abs x))))

/-- On ordered intervals whose endpoints have at least the absolute value `δ > 0`, the inverted
interval is at most `1 / δ²` times as wide as the interval, if it is ordered. -/
theorem width_inv_le_of_far {δ : FiniteRatio} (hδ : Lt zero δ) {I : RatioInterval} (o : Ordered I)
    (hl : Le δ I.lower.abs) (hu : Le δ I.upper.abs) :
    Le I.inv.width ((δ.mul δ).inv.mul I.width) :=
  let s := δ.mul δ
  have hs : Lt zero s := FiniteRatio.mul_pos hδ hδ
  have bound : Le (s.mul I.inv.width.abs) I.width :=
    FiniteRatio.le_congr (equivalent_refl _)
      (FiniteRatio.abs_of_nonneg (FiniteRatio.sub_nonneg_iff.mpr o))
      (RatioInterval.abs_width_inv_le hδ hl hu)
  FiniteRatio.le_trans (FiniteRatio.le_abs_self _)
    (FiniteRatio.le_of_mul_le_mul_left hs (FiniteRatio.le_congr (equivalent_refl _)
      (equivalent_symm (equivalent_trans (equivalent_symm (rationalRingLaws.mul_assoc s s.inv _))
        (equivalent_trans (FiniteRatio.mul_congr
            (FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos hs)) (equivalent_refl _))
          (FiniteRatio.one_mul I.width)))) bound))

namespace StreamExtension

/-- The function `1 / x` as a stream extension on an interval that avoids zero. Its value at an
interval is the exact interval of the reciprocals. -/
def reciprocal (D : RatioInterval) (h : AvoidsZero D) : StreamExtension D :=
  ofExtension (Extension.ofFactor
    { toFun := RatioInterval.inv
      ordered := fun _ o i =>
        (RatioInterval.ordered_inv_iff (avoidsZero_of_inside_avoidsZero h o i)).mpr o
      inside := fun _ _ o i j => (RatioInterval.inside_inv_iff
        (avoidsZero_of_inside_avoidsZero h o (inside_trans i j))
        (avoidsZero_of_inside_avoidsZero h
          (FiniteRatio.le_trans i.left (FiniteRatio.le_trans o i.right)) j)).mpr i }
    ((gap D).mul (gap D)).inv
    (FiniteRatio.le_of_lt (FiniteRatio.inv_pos_iff.mpr
      (FiniteRatio.mul_pos (gap_pos h) (gap_pos h))))
    (fun _ o i => width_inv_le_of_far (gap_pos h) o
      (gap_le_abs h (And.intro i.left (FiniteRatio.le_trans o i.right)))
      (gap_le_abs h (And.intro (FiniteRatio.le_trans i.left o) i.right))))

/-- The values of `1 / x` at overlapping intervals overlap, also for different domains. -/
theorem overlap_reciprocal (h : AvoidsZero D) (k : AvoidsZero E) {I J : RatioInterval}
    (oI : Ordered I) (oJ : Ordered J) (i : Inside I D) (j : Inside J E) (g : Overlap I J)
    (n m : Nat) :
    Overlap (((reciprocal D h).map n).toFun I) (((reciprocal E k).map m).toFun J) :=
  (RatioInterval.overlap_inv_iff (avoidsZero_of_inside_avoidsZero h oI i)
    (avoidsZero_of_inside_avoidsZero k oJ j)).mpr g

/-- The derivative of `1 / x` is `-(1 / x)²`. -/
theorem primitive_reciprocal (h : AvoidsZero D) :
    ((reciprocal D h).mul (reciprocal D h)).neg.Primitive (reciprocal D h).value D :=
  fun x y l i n =>
    let I : RatioInterval := ⟨x, y⟩
    have hx : Inside (point x) D := inside_trans (left_inside l) i
    have hy : Inside (point y) D := inside_trans (right_inside l) i
    have nonzero {z : FiniteRatio} (hz : Inside (point z) D) : Not (Equivalent z zero) :=
      FiniteRatio.ne_zero_of_le_abs (gap_pos h) (gap_le_abs h hz)
    have member {z : FiniteRatio} (hz : Inside (point z) I) : Mem z.inv I.inv :=
      RatioInterval.mem_of_inside (I := point z.inv) (RatioInterval.ordered_point _)
        (((reciprocal D h).map n).inside (point z) I (RatioInterval.ordered_point z) hz i)
        (RatioInterval.mem_point _)
    have difference : Equivalent ((y.sub x).mul (x.inv.mul y.inv).neg) (y.inv.sub x.inv) :=
      equivalent_trans (prove rationalRing rationalRingLaws
          (.cons x (.cons y (.cons x.inv (.cons y.inv (Variables.nil rationalRing)))))
          (.mul (.sub e1 e0) (.neg (.mul e2 e3)))
          (.sub (.mul (.mul e0 e2) e3) (.mul (.mul e1 e3) e2)) rfl)
        (FiniteRatio.add_congr
          (equivalent_trans (FiniteRatio.mul_congr
            (FiniteRatio.mul_inv_cancel_of_ne (nonzero hx)) (equivalent_refl _))
            (FiniteRatio.one_mul _))
          (FiniteRatio.neg_congr (equivalent_trans (FiniteRatio.mul_congr
            (FiniteRatio.mul_inv_cancel_of_ne (nonzero hy)) (equivalent_refl _))
            (FiniteRatio.one_mul _))))
    RatioInterval.overlap_of_mem (x := y.inv.sub x.inv)
      (RatioInterval.ordered_add (RatioInterval.ordered_point _)
        ((RatioInterval.ordered_neg_iff _).mpr (RatioInterval.ordered_point _)))
      (RatioInterval.ordered_mul _ _)
      (RatioInterval.mem_add_of_ordered (RatioInterval.ordered_point _)
        ((RatioInterval.ordered_neg_iff _).mpr (RatioInterval.ordered_point _))
        (RatioInterval.mem_point _) (RatioInterval.mem_neg_iff.mpr (RatioInterval.mem_point _)))
      (RatioInterval.mem_congr difference (RatioInterval.mem_mul (RatioInterval.mem_point _)
        (RatioInterval.mem_neg_iff.mpr
          (RatioInterval.mem_mul (member (left_inside l)) (member (right_inside l))))))

/-! ### The reciprocal of a function -/

/-- The function `1 / F` for a stream extension `F` whose values lie in an ordered interval `E` that
avoids zero. Its rate is the one of `F` after the one of `1 / x` on `E`. -/
def reciprocalOf (F : StreamExtension D) (E : RatioInterval) (o : Ordered E) (h : AvoidsZero E) :
    StreamExtension D := (reciprocal E h).compose F (fun _ => o)

/-- The product of `F` and `1 / F` contains one at every level. -/
theorem mul_reciprocalOf (F : StreamExtension D) (o : Ordered E) (h : AvoidsZero E)
    (hK : Inside K D) (s : F.StaysIn K E) {x : FiniteRatio} (hx : Inside (point x) K) (n : Nat) :
    Mem one ((F.mul (F.reciprocalOf E o h)).value x n) :=
  let J := F.value x n
  let C := confineInterval E J
  have oJ : Ordered J := F.ordered_value (inside_trans hx hK) n
  have oC : Ordered C := ordered_confineInterval E oJ
  have iC : Inside C E := confineInterval_inside o J
  have a : AvoidsZero C := avoidsZero_of_inside_avoidsZero h oC iC
  have first : Inside (point C.lower) C := left_inside oC
  have second : Inside (point C.lower.inv) C.inv :=
    (RatioInterval.inside_inv_iff (I := point C.lower)
      (avoidsZero_of_inside_avoidsZero a (RatioInterval.ordered_point _) first) a).mpr first
  RatioInterval.mem_congr (FiniteRatio.mul_inv_cancel_of_ne
      (FiniteRatio.ne_zero_of_le_abs (gap_pos a) (gap_le_abs a first)))
    (RatioInterval.mem_mul
      (RatioInterval.mem_of_inside (I := point C.lower) (RatioInterval.ordered_point _)
        (inside_trans first ((confineInterval_inside_self_iff o).mpr (s x hx n)))
        (RatioInterval.mem_point _))
      (RatioInterval.mem_of_inside (I := point C.lower.inv) (RatioInterval.ordered_point _) second
        (RatioInterval.mem_point _)))

/-- The rule for the reciprocal: if `f` is the derivative of `F` on `K` and the values of `F` lie in
an interval `E` that avoids zero, then `-(1 / F)² f` is the derivative of `1 / F`. -/
theorem Primitive.reciprocalOf {f F : StreamExtension D} (hF : f.Primitive F.value K)
    (hK : Inside K D) (o : Ordered E) (h : AvoidsZero E) (s : F.StaysIn K E) :
    (((F.reciprocalOf E o h).mul (F.reciprocalOf E o h)).neg.mul f).Primitive
      (F.reciprocalOf E o h).value K :=
  (primitive_reciprocal h).compose hF hK s (fun _ => o)

end StreamExtension

end Omega.Integral
