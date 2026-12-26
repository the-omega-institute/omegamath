/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Algebra.Semiring.Hasse
public import OmegaMath.Arithmetic.RatioInterval.MeanValue

/-!
Omega original.

Polynomials with exact rational coefficients, at rational points and on rational intervals. The
interval value is Horner's rule carried out with interval sums and products. It contains the value
at every point of the interval, it shrinks with the interval, and its width is at most an
explicit constant times the width of the interval.
-/

noncomputable section

@[expose] public section

namespace Omega

namespace FiniteRatio

/-- The exact ratios as a commutative semiring. -/
abbrev semiring : CommSemiringOps FiniteRatio Equivalent := rationalRing.toCommSemiringOps

/-- The exact ratios satisfy the laws of a commutative semiring. -/
theorem semiringLaws : semiring.Laws := rationalRingLaws.toCommSemiringLaws

/-- The value at `x` of the polynomial with coefficient list `p`, constant coefficient first. -/
abbrev polyEval (p : List FiniteRatio) (x : FiniteRatio) : FiniteRatio :=
  CoeffList.eval semiring p x

/-- The coefficient list of the derivative. -/
abbrev derivative (p : List FiniteRatio) : List FiniteRatio :=
  CoeffList.hasse semiring Nat.one p

/-- The value of a polynomial depends only on the value of the point. -/
theorem polyEval_congr (p : List FiniteRatio) {x y : FiniteRatio} (h : Equivalent x y) :
    Equivalent (polyEval p x) (polyEval p y) :=
  CoeffList.aeval_congr semiringLaws semiringLaws (semiring.isHom_id semiringLaws)
    (fun _ => equivalent_refl _) h

/-- The product rule for `a + X q`: its derivative at `x` is `q x + x * q' x`. -/
theorem polyEval_derivative_cons (a : FiniteRatio) (q : List FiniteRatio) (x : FiniteRatio) :
    Equivalent (polyEval (derivative (List.cons a q)) x)
      ((polyEval q x).add (x.mul (polyEval (derivative q) x))) :=
  let R := semiring
  have law := semiringLaws
  have hom := R.isHom_id law
  law.trans (CoeffList.aeval_congr law law hom (CoeffList.hasse_succ_cons law Nat.zero a q)
      (law.refl x))
    (law.trans (CoeffList.aeval_add law hom (CoeffList.hasse R Nat.zero q)
        (List.cons R.zero (derivative q)) x)
      (law.add_congr (CoeffList.aeval_congr law law hom (CoeffList.hasse_zero law q) (law.refl x))
        (CoeffList.aeval_shift law hom (derivative q) x)))

end FiniteRatio

namespace RatioInterval

open Omega.Polynomial (Variables prove e0 e1 e2 e3 e4 e5)
open FiniteRatio (Le Lt Equivalent zero one polyEval derivative)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)

/-- The interval operations in the shape expected by the evaluation of polynomials. The laws of a
semiring fail for them: products distribute over sums only as an inclusion. -/
def operations : CommSemiringOps RatioInterval Same where
  constant := fun flag => Bool.rec (point zero) (point one) flag
  add := add
  mul := mul

/-- The interval value of a polynomial: Horner's rule with interval sums and products. -/
abbrev polyValue (p : List FiniteRatio) (I : RatioInterval) : RatioInterval :=
  CoeffList.aeval operations point p I

/-- The interval value of a polynomial is ordered, for every pair of endpoints. -/
theorem ordered_polyValue (p : List FiniteRatio) (I : RatioInterval) : Ordered (polyValue p I) :=
  List.rec (motive := fun p => Ordered (polyValue p I)) (FiniteRatio.le_refl zero)
    (fun a q _ => ordered_add (FiniteRatio.le_refl a) (ordered_mul I (polyValue q I))) p

/-- The value of a polynomial at a point of an interval lies in its interval value. -/
theorem mem_polyValue (p : List FiniteRatio) {x : FiniteRatio} {I : RatioInterval}
    (h : Mem x I) : Mem (polyEval p x) (polyValue p I) :=
  List.rec (motive := fun p => Mem (polyEval p x) (polyValue p I)) (mem_lower (point zero))
    (fun a q ih =>
      have b := mul_between h ih
      (mem_iff_of_ordered (ordered_polyValue (List.cons a q) I)).mpr
        (And.intro (FiniteRatio.add_le_add_left b.left a)
          (FiniteRatio.add_le_add_left b.right a))) p

/-- An ordered interval inside another one gives an interval value inside the other value. -/
theorem polyValue_inside (p : List FiniteRatio) {I J : RatioInterval} (o : Ordered I)
    (h : Inside I J) : Inside (polyValue p I) (polyValue p J) :=
  have refl : ∀ K : RatioInterval, Inside K K := fun K =>
    And.intro (FiniteRatio.le_refl K.lower) (FiniteRatio.le_refl K.upper)
  List.rec (motive := fun p => Inside (polyValue p I) (polyValue p J)) (refl (point zero))
    (fun a q ih => inside_add (refl (point a)) (mul_inside o (ordered_polyValue q I) h ih)) p

/-- The interval value depends only on the values of the endpoints. -/
theorem polyValue_congr (p : List FiniteRatio) {I J : RatioInterval} (h : Same I J) :
    Same (polyValue p I) (polyValue p J) :=
  List.rec (motive := fun p => Same (polyValue p I) (polyValue p J)) (same_refl (point zero))
    (fun a _ ih => add_congr (same_refl (point a)) (mul_congr h ih)) p

/-- A bound for the change of a polynomial relative to the change of its argument in `K`. For
`a + X q` it is the bound of `q` times the magnitude of `K`, plus the magnitude of the interval
value of `q`. -/
def slopeBound (p : List FiniteRatio) (K : RatioInterval) : FiniteRatio :=
  List.rec (motive := fun _ => FiniteRatio) zero
    (fun _ q bound => (K.magnitude.mul bound).add (polyValue q K).magnitude) p

/-- The slope bound is nonnegative. -/
theorem slopeBound_nonneg (p : List FiniteRatio) (K : RatioInterval) : Le zero (slopeBound p K) :=
  List.rec (motive := fun p => Le zero (slopeBound p K)) (FiniteRatio.le_refl zero)
    (fun _ q ih => FiniteRatio.le_trans (FiniteRatio.mul_nonneg (magnitude_nonneg K) ih)
      (FiniteRatio.le_congr (rationalRingLaws.add_zero _) (equivalent_refl _)
        (FiniteRatio.add_le_add_left (magnitude_nonneg (polyValue q K)) _))) p

/-- On an ordered interval inside `K` the width of the interval value is at most the slope bound
times the width of the interval. -/
theorem abs_width_polyValue_le (p : List FiniteRatio) {I K : RatioInterval} (o : Ordered I)
    (h : Inside I K) :
    Le (polyValue p I).width.abs ((slopeBound p K).mul I.width.abs) :=
  List.rec (motive := fun p =>
      Le (polyValue p I).width.abs ((slopeBound p K).mul I.width.abs))
    (FiniteRatio.le_congr (equivalent_symm (FiniteRatio.abs_sub_self zero))
      (equivalent_symm (FiniteRatio.zero_mul _)) (FiniteRatio.le_refl zero))
    (fun a q ih =>
      let J := polyValue q I
      let v := I.width.abs
      have nv := FiniteRatio.abs_nonneg I.width
      have drop : Le (add (point a) (mul I J)).width.abs (mul I J).width.abs :=
        FiniteRatio.le_congr (equivalent_refl _)
          (equivalent_trans (FiniteRatio.add_congr (FiniteRatio.abs_sub_self a)
            (equivalent_refl _)) (rationalRingLaws.zero_add _))
          (abs_width_add_le (point a) (mul I J))
      have first : Le (I.magnitude.mul J.width.abs)
          (K.magnitude.mul ((slopeBound q K).mul v)) :=
        FiniteRatio.mul_le_mul (magnitude_le_of_inside o h) ih (FiniteRatio.abs_nonneg _)
          (magnitude_nonneg K)
      have second : Le (J.magnitude.mul v) ((polyValue q K).magnitude.mul v) :=
        FiniteRatio.mul_le_mul_of_nonneg_right nv
          (magnitude_le_of_inside (ordered_polyValue q I) (polyValue_inside q o h))
      FiniteRatio.le_trans drop (FiniteRatio.le_trans (abs_width_mul_le I J)
        (FiniteRatio.le_congr (equivalent_refl _)
          (prove rationalRing rationalRingLaws
            (.cons K.magnitude (.cons (slopeBound q K) (.cons (polyValue q K).magnitude
              (.cons v (Variables.nil rationalRing)))))
            (.add (.mul e0 (.mul e1 e3)) (.mul e2 e3))
            (.mul (.add (.mul e0 e1) e2) e3) rfl)
          (FiniteRatio.add_le_add first second)))) p

/-! ### The derivative of a polynomial -/

/-- The factor of `(y - x)^2` in the expansion of `p y` at `x`. -/
def remainder (p : List FiniteRatio) (x y : FiniteRatio) : FiniteRatio :=
  List.rec (motive := fun _ => FiniteRatio) zero
    (fun _ q rest => (polyEval (derivative q) x).add (y.mul rest)) p

/-- The expansion `p y = p x + p' x * (y - x) + r * (y - x)^2` with the explicit remainder
`r`. -/
theorem polyEval_expand (p : List FiniteRatio) (x y : FiniteRatio) :
    Equivalent (polyEval p y) (((polyEval p x).add
      ((polyEval (derivative p) x).mul (y.sub x))).add
        ((remainder p x y).mul ((y.sub x).mul (y.sub x)))) :=
  let w := y.sub x
  List.rec (motive := fun p => Equivalent (polyEval p y) (((polyEval p x).add
      ((polyEval (derivative p) x).mul w)).add ((remainder p x y).mul (w.mul w))))
    (prove rationalRing rationalRingLaws (.cons w (Variables.nil rationalRing))
      .zero (.add (.add .zero (.mul .zero e0)) (.mul .zero (.mul e0 e0))) rfl)
    (fun a q ih =>
      equivalent_trans (FiniteRatio.add_congr (equivalent_refl a)
        (FiniteRatio.mul_congr (equivalent_refl y) ih))
        (equivalent_trans
          (prove rationalRing rationalRingLaws
            (.cons a (.cons x (.cons y (.cons (polyEval q x)
              (.cons (polyEval (derivative q) x) (.cons (remainder q x y)
                (Variables.nil rationalRing)))))))
            (.add e0 (.mul e2 (.add (.add e3 (.mul e4 (.sub e2 e1)))
              (.mul e5 (.mul (.sub e2 e1) (.sub e2 e1))))))
            (.add (.add (.add e0 (.mul e1 e3)) (.mul (.add e3 (.mul e1 e4)) (.sub e2 e1)))
              (.mul (.add e4 (.mul e2 e5)) (.mul (.sub e2 e1) (.sub e2 e1)))) rfl)
          (FiniteRatio.add_congr (FiniteRatio.add_congr (equivalent_refl _)
            (FiniteRatio.mul_congr
              (equivalent_symm (FiniteRatio.polyEval_derivative_cons a q x))
              (equivalent_refl w))) (equivalent_refl _)))) p

/-- A bound for the remainder of the expansion at points of `K`. -/
def curvatureBound (p : List FiniteRatio) (K : RatioInterval) : FiniteRatio :=
  List.rec (motive := fun _ => FiniteRatio) zero
    (fun _ q bound => (polyValue (derivative q) K).magnitude.add (K.magnitude.mul bound)) p

/-- At points of `K` the remainder is at most the curvature bound. -/
theorem abs_remainder_le (p : List FiniteRatio) {x y : FiniteRatio} {K : RatioInterval}
    (hx : Mem x K) (hy : Mem y K) : Le (remainder p x y).abs (curvatureBound p K) :=
  List.rec (motive := fun p => Le (remainder p x y).abs (curvatureBound p K))
    (FiniteRatio.le_of_equivalent (FiniteRatio.abs_zero (equivalent_refl zero)))
    (fun _ q ih => FiniteRatio.le_trans (FiniteRatio.abs_add_le _ _)
      (FiniteRatio.add_le_add (abs_le_magnitude (mem_polyValue (derivative q) hx))
        (FiniteRatio.le_congr (equivalent_symm (FiniteRatio.abs_mul y (remainder q x y)))
          (equivalent_refl _) (FiniteRatio.mul_le_mul (abs_le_magnitude hy) ih
            (FiniteRatio.abs_nonneg _) (magnitude_nonneg K))))) p

/-- On every interval a polynomial has its formal derivative as derivative, with the curvature
bound as constant. -/
theorem hasDerivative_polyEval (p : List FiniteRatio) (K : RatioInterval) :
    HasDerivative (polyEval p) (polyEval (derivative p)) (curvatureBound p K) K :=
  fun x y hx hy =>
    let w := y.sub x
    let r := remainder p x y
    have sq : Le zero (w.mul w) := (FiniteRatio.le_total zero w).elim
      (fun h => FiniteRatio.mul_nonneg h h)
      (fun h => FiniteRatio.le_congr (rationalRingLaws.mul_zero w) (equivalent_refl _)
        (FiniteRatio.mul_le_mul_of_nonpos_left h h))
    have e : Equivalent (((polyEval p y).sub (polyEval p x)).sub
        ((polyEval (derivative p) x).mul w)) ((w.mul w).mul r) :=
      equivalent_trans (FiniteRatio.add_congr (FiniteRatio.add_congr (polyEval_expand p x y)
          (equivalent_refl _)) (equivalent_refl _))
        (prove rationalRing rationalRingLaws
          (.cons (polyEval p x) (.cons (polyEval (derivative p) x) (.cons w (.cons r
            (Variables.nil rationalRing)))))
          (.sub (.sub (.add (.add e0 (.mul e1 e2)) (.mul e3 (.mul e2 e2))) e0) (.mul e1 e2))
          (.mul (.mul e2 e2) e3) rfl)
    FiniteRatio.le_congr (equivalent_symm (equivalent_trans (FiniteRatio.abs_congr e)
        (FiniteRatio.abs_mul_of_nonneg_left sq r))) (FiniteRatio.mul_comm (w.mul w) _)
      (FiniteRatio.mul_le_mul_of_nonneg_left sq (abs_remainder_le p hx hy))

/-- The increment of a polynomial between `x ≤ y` in `K` lies between the least and the greatest
endpoint of the interval value of its derivative on `K`, times `y - x`. -/
theorem increment_between (p : List FiniteRatio) {x y : FiniteRatio} {K : RatioInterval}
    (hx : Mem x K) (hy : Mem y K) (l : Le x y) :
    And (Le ((polyValue (derivative p) K).lower.mul (y.sub x))
        ((polyEval p y).sub (polyEval p x)))
      (Le ((polyEval p y).sub (polyEval p x))
        ((polyValue (derivative p) K).upper.mul (y.sub x))) :=
  have h := hasDerivative_polyEval p K
  have range := fun z (hz : Mem z K) => (mem_iff_of_ordered
    (ordered_polyValue (derivative p) K)).mp (mem_polyValue (derivative p) hz)
  And.intro (mul_le_increment h (fun z hz => (range z hz).left) hx hy l)
    (increment_le_mul h (fun z hz => (range z hz).right) hx hy l)

/-- If the interval value of the derivative on `K` avoids zero, the polynomial is strictly
monotone on `K`. -/
theorem strictlyMonotone_of_avoidsZero (p : List FiniteRatio) {K : RatioInterval}
    (h : AvoidsZero (polyValue (derivative p) K)) :
    Or (StrictlyIncreasing (polyEval p) K) (StrictlyDecreasing (polyEval p) K) :=
  have range := fun z (hz : Mem z K) => (mem_iff_of_ordered
    (ordered_polyValue (derivative p) K)).mp (mem_polyValue (derivative p) hz)
  h.elim
    (fun pos => Or.inl (strictlyIncreasing_of_derivative_pos (hasDerivative_polyEval p K)
      (fun z hz => FiniteRatio.lt_of_lt_of_le pos.left (range z hz).left)))
    (fun neg => Or.inr (strictlyDecreasing_of_derivative_neg (hasDerivative_polyEval p K)
      (fun z hz => FiniteRatio.lt_of_le_of_lt (range z hz).right neg.right)))

end RatioInterval

end Omega
