/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.PolynomialError.Bound
public import OmegaMath.Algebra.QuadraticExt.Polynomial
public import OmegaMath.Arithmetic.RatioInterval.Members
public import OmegaMath.Arithmetic.RatioInterval.Product
public import OmegaMath.Arithmetic.RatioInterval.Width

/-!
Omega original.

Two interval values of a polynomial with rational coefficients: by Horner's rule, and as the sum
of the coefficients times interval powers. Both contain the values at all points of the interval,
Horner's value lies inside the sum of powers, and its width is at most the width of the interval
times an explicit number.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioPolynomial

open Omega.Polynomial (Expr Variables prove e0 e1 e2 e3)
open FiniteRatio (Le Equivalent zero one min max abs)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Mem Same Inside Ordered point mem_iff mem_iff_of_ordered width magnitude)

/-- The interval value of `p` at `I` by Horner's rule: `a₀ + I (a₁ + I (a₂ + ...))`. -/
def horner (p : List FiniteRatio) (I : RatioInterval) : RatioInterval :=
  List.rec (motive := fun _ => RatioInterval) (point zero)
    (fun a _ rest => (point a).add (I.mul rest)) p

/-- The interval `a₀ W + a₁ W I + a₂ W I² + ...`, every power formed separately. -/
def powerTerms (p : List FiniteRatio) (I W : RatioInterval) : RatioInterval :=
  List.rec (motive := fun _ => RatioInterval → RatioInterval) (fun _ => point zero)
    (fun a _ rest W => ((point a).mul W).add (rest (W.mul I))) p W

/-- The interval value of `p` at `I` in power-sum form: the sum of the coefficients times the
interval powers of `I`. -/
def powerSum (p : List FiniteRatio) (I : RatioInterval) : RatioInterval :=
  powerTerms p I (point one)

/-- Horner's interval value has its endpoints in order, also at a reversed interval. -/
theorem ordered_horner (p : List FiniteRatio) (I : RatioInterval) : Ordered (horner p I) :=
  List.rec (motive := fun p => Ordered (horner p I)) (RatioInterval.ordered_point zero)
    (fun a p _ => RatioInterval.ordered_add (RatioInterval.ordered_point a)
      (RatioInterval.ordered_mul I (horner p I))) p

/-- The value of `p` at a point of `I` lies in Horner's interval value at `I`. -/
theorem value_mem_horner (p : List FiniteRatio) {I : RatioInterval} {y : FiniteRatio}
    (hy : Mem y I) : Mem (value p y) (horner p I) :=
  List.rec (motive := fun p => Mem (value p y) (horner p I)) (RatioInterval.mem_point zero)
    (fun a p ih => RatioInterval.mem_add_of_ordered (RatioInterval.ordered_point a)
      (RatioInterval.ordered_mul I (horner p I)) (RatioInterval.mem_point a)
      (RatioInterval.mem_mul hy ih)) p

private theorem inside_trans {I J K : RatioInterval} (h : Inside I J) (g : Inside J K) :
    Inside I K :=
  And.intro (FiniteRatio.le_trans g.left h.left) (FiniteRatio.le_trans h.right g.right)

private theorem inside_of_same {I J : RatioInterval} (h : Same I J) : Inside I J :=
  And.intro (FiniteRatio.ge_of_equivalent h.left) (FiniteRatio.le_of_equivalent h.right)

private theorem mul_horner_inside (p : List FiniteRatio) (I : RatioInterval) :
    ∀ W, Inside (W.mul (horner p I)) (powerTerms p I W) :=
  List.rec (motive := fun p => ∀ W, Inside (W.mul (horner p I)) (powerTerms p I W))
    (fun W => inside_of_same (RatioInterval.same_trans
      (RatioInterval.mul_comm W (point zero)) (RatioInterval.zero_mul W)))
    (fun a p ih W => inside_trans
      (RatioInterval.mul_add_inside W (point a) (I.mul (horner p I)))
      (RatioInterval.inside_add (inside_of_same (RatioInterval.mul_comm W (point a)))
        (inside_trans
          (inside_of_same (RatioInterval.same_symm (RatioInterval.mul_assoc W I (horner p I))))
          (ih (W.mul I))))) p

/-- Horner's interval value lies inside the power-sum value. -/
theorem horner_inside_powerSum (p : List FiniteRatio) (I : RatioInterval) :
    Inside (horner p I) (powerSum p I) :=
  inside_trans (inside_of_same (RatioInterval.same_symm
    ((RatioInterval.one_mul_iff (horner p I)).mpr (ordered_horner p I))))
    (mul_horner_inside p I (point one))

/-- The value of `p` at a point of `I` lies in the power-sum value at `I`. -/
theorem value_mem_powerSum (p : List FiniteRatio) {I : RatioInterval} {y : FiniteRatio}
    (hy : Mem y I) : Mem (value p y) (powerSum p I) :=
  RatioInterval.mem_of_inside (ordered_horner p I) (horner_inside_powerSum p I)
    (value_mem_horner p hy)

/-- If `I` is ordered and lies inside `J`, Horner's value at `I` lies inside that at `J`. -/
theorem horner_inside (p : List FiniteRatio) {I J : RatioInterval} (o : Ordered I)
    (h : Inside I J) : Inside (horner p I) (horner p J) :=
  List.rec (motive := fun p => Inside (horner p I) (horner p J))
    (And.intro (FiniteRatio.le_refl zero) (FiniteRatio.le_refl zero))
    (fun a p ih => RatioInterval.inside_add
      (And.intro (FiniteRatio.le_refl a) (FiniteRatio.le_refl a))
      (RatioInterval.mul_inside o (ordered_horner p I) h ih)) p

private theorem magnitude_add_le (I J : RatioInterval) :
    Le (magnitude (I.add J)) ((magnitude I).add (magnitude J)) :=
  FiniteRatio.max_le
    (FiniteRatio.le_trans (FiniteRatio.abs_add_le I.lower J.lower)
      (FiniteRatio.add_le_add (FiniteRatio.le_max_left _ _) (FiniteRatio.le_max_left _ _)))
    (FiniteRatio.le_trans (FiniteRatio.abs_add_le I.upper J.upper)
      (FiniteRatio.add_le_add (FiniteRatio.le_max_right _ _) (FiniteRatio.le_max_right _ _)))

/-- If the points of `I` have absolute value at most `X`, Horner's value at `I` has magnitude at
most the value at `X` of the polynomial with the absolute values of the coefficients. -/
theorem magnitude_horner_le (p : List FiniteRatio) {I : RatioInterval} {X : FiniteRatio}
    (hX : Le (magnitude I) X) : Le (magnitude (horner p I)) (value (absolute p) X) :=
  List.rec (motive := fun p => Le (magnitude (horner p I)) (value (absolute p) X))
    (FiniteRatio.max_le (FiniteRatio.le_refl zero) (FiniteRatio.le_refl zero))
    (fun a p ih => FiniteRatio.le_trans (magnitude_add_le (point a) (I.mul (horner p I)))
      (FiniteRatio.add_le_add
        (FiniteRatio.max_le (FiniteRatio.le_refl a.abs) (FiniteRatio.le_refl a.abs))
        (FiniteRatio.le_trans
          (FiniteRatio.le_of_equivalent (RatioInterval.magnitude_mul I (horner p I)))
          (FiniteRatio.mul_le_mul hX ih (RatioInterval.magnitude_nonneg _)
            (FiniteRatio.le_trans (RatioInterval.magnitude_nonneg I) hX))))) p

/-- The first derivative of `a + X q` at `x` is `q(x) + x q'(x)`. -/
theorem derivativeAt_one_cons (a : FiniteRatio) (q : List FiniteRatio) (x : FiniteRatio) :
    Equivalent (derivativeAt Nat.zero.succ (List.cons a q) x)
      ((value q x).add (x.mul (derivativeAt Nat.zero.succ q x))) :=
  have hom := ratios.isHom_id ratiosLaws
  ratiosLaws.trans (CoeffList.aeval_congr ratiosLaws ratiosLaws hom
      (CoeffList.hasse_succ_cons ratiosLaws Nat.zero a q) (equivalent_refl x))
    (ratiosLaws.trans (CoeffList.aeval_add ratiosLaws hom _ _ x)
      (ratiosLaws.add_congr (derivativeAt_zero q x)
        (CoeffList.aeval_shift ratiosLaws hom (CoeffList.hasse ratios Nat.zero.succ q) x)))

/-- The width of Horner's interval value is at most the width of the interval times the first
derivative, at a bound `X` of the points of the interval, of the polynomial with the absolute
values of the coefficients. -/
theorem abs_width_horner_le_derivativeAt (p : List FiniteRatio) {I : RatioInterval}
    {X : FiniteRatio}
    (hX : Le (magnitude I) X) :
    Le (width (horner p I)).abs ((width I).abs.mul (derivativeAt Nat.zero.succ (absolute p) X)) :=
  let w := (width I).abs
  have hw : Le zero w := FiniteRatio.abs_nonneg (width I)
  have h0 : Le zero X := FiniteRatio.le_trans (RatioInterval.magnitude_nonneg I) hX
  have still (c : FiniteRatio) : Equivalent (width (point c)).abs zero := FiniteRatio.abs_sub_self c
  List.rec (motive := fun p => Le (width (horner p I)).abs
      (w.mul (derivativeAt Nat.zero.succ (absolute p) X)))
    (FiniteRatio.le_congr (equivalent_symm (still zero))
      (equivalent_symm (FiniteRatio.mul_zero w)) (FiniteRatio.le_refl zero))
    (fun a p ih =>
      let d := derivativeAt Nat.zero.succ (absolute p) X
      let v := value (absolute p) X
      have product : Le (width (I.mul (horner p I))).abs ((X.mul (w.mul d)).add (v.mul w)) :=
        FiniteRatio.le_trans (RatioInterval.abs_width_mul_le I (horner p I))
          (FiniteRatio.add_le_add (FiniteRatio.mul_le_mul hX ih (FiniteRatio.abs_nonneg _) h0)
            (FiniteRatio.mul_le_mul_of_nonneg_right hw (magnitude_horner_le p hX)))
      FiniteRatio.le_trans (RatioInterval.abs_width_add_le (point a) (I.mul (horner p I)))
        (FiniteRatio.le_congr
          (equivalent_symm (ratiosLaws.add_of_left_zero (still a) _))
          (equivalent_trans
            (prove rationalRing rationalRingLaws
              (.cons X (.cons w (.cons d (.cons v (Variables.nil rationalRing)))))
              (.add (.mul e0 (.mul e1 e2)) (.mul e3 e1)) (.mul e1 (.add e3 (.mul e0 e2))) rfl)
            (FiniteRatio.mul_congr (equivalent_refl w)
              (equivalent_symm (derivativeAt_one_cons a.abs (absolute p) X))))
          product)) p

/-- The interval value depends only on the values of the endpoints. -/
theorem horner_congr (p : List FiniteRatio) {I J : RatioInterval} (h : Same I J) :
    Same (horner p I) (horner p J) :=
  List.rec (motive := fun p => Same (horner p I) (horner p J))
    (RatioInterval.same_refl (point zero))
    (fun a _ ih => RatioInterval.add_congr (RatioInterval.same_refl (point a))
      (RatioInterval.mul_congr h ih)) p

/-- Overlapping intervals have overlapping interval values. No order of the endpoints is needed. -/
theorem overlap_horner (p : List FiniteRatio) {I J : RatioInterval}
    (h : RatioInterval.Overlap I J) : RatioInterval.Overlap (horner p I) (horner p J) :=
  List.rec (motive := fun p => RatioInterval.Overlap (horner p I) (horner p J))
    ((RatioInterval.overlap_self_iff (point zero)).mpr (RatioInterval.ordered_point zero))
    (fun a _ ih => RatioInterval.overlap_add
      ((RatioInterval.overlap_self_iff (point a)).mpr (RatioInterval.ordered_point a))
      (RatioInterval.overlap_mul h ih)) p

/-! ### The slope bound -/

/-- A bound for the change of a polynomial relative to the change of its argument in `K`. For
`a + X q` it is the bound of `q` times the magnitude of `K`, plus the magnitude of the interval
value of `q`. -/
def slopeBound (p : List FiniteRatio) (K : RatioInterval) : FiniteRatio :=
  List.rec (motive := fun _ => FiniteRatio) zero
    (fun _ q bound => (K.magnitude.mul bound).add (horner q K).magnitude) p

/-- The slope bound is nonnegative. -/
theorem slopeBound_nonneg (p : List FiniteRatio) (K : RatioInterval) : Le zero (slopeBound p K) :=
  List.rec (motive := fun p => Le zero (slopeBound p K)) (FiniteRatio.le_refl zero)
    (fun _ q ih => FiniteRatio.le_congr (rationalRingLaws.add_zero zero) (equivalent_refl _)
      (FiniteRatio.add_le_add (FiniteRatio.mul_nonneg (RatioInterval.magnitude_nonneg K) ih)
        (RatioInterval.magnitude_nonneg (horner q K)))) p

/-- On an ordered interval inside `K` the width of Horner's interval value is at most the slope
bound times the width of the interval. -/
theorem abs_width_horner_le (p : List FiniteRatio) {I K : RatioInterval} (o : Ordered I)
    (h : Inside I K) : Le (width (horner p I)).abs ((slopeBound p K).mul (width I).abs) :=
  let v := (width I).abs
  have still (c : FiniteRatio) : Equivalent (width (point c)).abs zero := FiniteRatio.abs_sub_self c
  List.rec (motive := fun p => Le (width (horner p I)).abs ((slopeBound p K).mul v))
    (FiniteRatio.le_congr (equivalent_symm (still zero))
      (equivalent_symm (FiniteRatio.zero_mul v)) (FiniteRatio.le_refl zero))
    (fun a q ih =>
      have first : Le ((magnitude I).mul (width (horner q I)).abs)
          ((magnitude K).mul ((slopeBound q K).mul v)) :=
        FiniteRatio.mul_le_mul (RatioInterval.magnitude_le_of_inside o h) ih
          (FiniteRatio.abs_nonneg _) (RatioInterval.magnitude_nonneg K)
      have second : Le ((magnitude (horner q I)).mul v) ((magnitude (horner q K)).mul v) :=
        FiniteRatio.mul_le_mul_of_nonneg_right (FiniteRatio.abs_nonneg (width I))
          (RatioInterval.magnitude_le_of_inside (ordered_horner q I) (horner_inside q o h))
      FiniteRatio.le_trans (RatioInterval.abs_width_add_le (point a) (I.mul (horner q I)))
        (FiniteRatio.le_congr (equivalent_symm (ratiosLaws.add_of_left_zero (still a) _))
          (prove rationalRing rationalRingLaws
            (.cons (magnitude K) (.cons (slopeBound q K) (.cons (magnitude (horner q K))
              (.cons v (Variables.nil rationalRing)))))
            (.add (.mul e0 (.mul e1 e3)) (.mul e2 e3)) (.mul (.add (.mul e0 e1) e2) e3) rfl)
          (FiniteRatio.le_trans (RatioInterval.abs_width_mul_le I (horner q I))
            (FiniteRatio.add_le_add first second)))) p

/-- The slope bound on `K` is at most the first derivative, at any bound `X` of the points of `K`,
of the polynomial with the absolute values of the coefficients. -/
theorem slopeBound_le_derivativeAt (p : List FiniteRatio) {K : RatioInterval} {X : FiniteRatio}
    (hX : Le (magnitude K) X) :
    Le (slopeBound p K) (derivativeAt Nat.zero.succ (absolute p) X) :=
  List.rec (motive := fun p =>
      Le (slopeBound p K) (derivativeAt Nat.zero.succ (absolute p) X))
    (FiniteRatio.le_refl zero)
    (fun a q ih => FiniteRatio.le_congr (equivalent_refl _)
      (equivalent_trans (rationalRingLaws.add_comm _ _)
        (equivalent_symm (derivativeAt_one_cons a.abs (absolute q) X)))
      (FiniteRatio.add_le_add
        (FiniteRatio.mul_le_mul hX ih (slopeBound_nonneg q K)
          (FiniteRatio.le_trans (RatioInterval.magnitude_nonneg K) hX))
        (magnitude_horner_le q hX))) p

end Omega.RatioPolynomial
