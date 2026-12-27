/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.PolynomialError.Quotient
public import OmegaMath.Calculus.PolynomialError.Interval

/-!
Omega original.

Rational intervals that contain the error of a Taylor polynomial at a finite step, for every
order, and in particular for the increment `p(x + h) - p(x)`, for the error of the tangent and for
the error of the second-order jet. For a pure power the interval can be a single point, and the
error is that point.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioPolynomial

open Omega.Polynomial (Expr Variables prove e0 e1 e2 e3)
open FiniteRatio (Le Lt Equivalent zero one min max abs)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open CoeffList (hasse monomial)
open RatioInterval (Mem Ordered point mem_iff)

/-- The value of `p` at `x + h` minus its Taylor polynomial at `x` with terms below degree `n`. -/
def error (n : Nat) (p : List FiniteRatio) (x h : FiniteRatio) : FiniteRatio :=
  (value p (x.add h)).sub (taylorSum n p x h)

/-- The exact Taylor formula: `p(x + h)` is the Taylor polynomial with terms below degree `n` plus
`h ^ n` times the Taylor quotient. -/
theorem value_add_eq (n : Nat) (p : List FiniteRatio) (x h : FiniteRatio) :
    Equivalent (value p (x.add h))
      ((taylorSum n p x h).add ((ratios.pow h n).mul (quotient n p x h))) :=
  CoeffList.aeval_add_eq_sum_add_taylorQuotient ratiosLaws ratiosLaws
    (ratios.isHom_id ratiosLaws) n p x h

/-- The error of the Taylor polynomial is `h ^ n` times the Taylor quotient. -/
theorem error_eq (n : Nat) (p : List FiniteRatio) (x h : FiniteRatio) :
    Equivalent (error n p x h) ((ratios.pow h n).mul (quotient n p x h)) :=
  equivalent_trans (FiniteRatio.add_congr (value_add_eq n p x h) (equivalent_refl _))
    (FiniteRatio.add_sub_cancel_left _ _)

/-- The exact error of the second-order jet: `p(x + h)` is
`p(x) + p^[1](x) h + p^[2](x) h² + h³ q` with `q` the Taylor quotient of order three. -/
theorem value_add_eq_jet_add (p : List FiniteRatio) (x h : FiniteRatio) :
    Equivalent (value p (x.add h))
      ((((value p x).add ((derivativeAt Nat.zero.succ p x).mul h)).add
          ((derivativeAt Nat.zero.succ.succ p x).mul (h.mul h))).add
        ((h.mul (h.mul h)).mul (quotient Nat.zero.succ.succ.succ p x h))) :=
  CoeffList.aeval_add_eq_jet_add ratiosLaws ratiosLaws (ratios.isHom_id ratiosLaws) p x h

private theorem scaled_mem {c q e : FiniteRatio} {J : RatioInterval} (hq : Mem q J)
    (he : Equivalent (c.mul q) e) : Mem e ((point c).mul J) :=
  RatioInterval.mem_congr he (RatioInterval.mem_mul (RatioInterval.mem_point c) hq)

/-- If the divided-power derivative of order `n` lies in `J` at every rational point between `x` and
`x + h`, the error of the Taylor polynomial with terms below degree `n` lies in `h ^ n J`. The
step may have either sign. -/
theorem error_mem (n : Nat) (p : List FiniteRatio) {x h : FiniteRatio} {J : RatioInterval}
    (g : ∀ y, Mem y ⟨x, x.add h⟩ → Mem (derivativeAt n p y) J) :
    Mem (error n p x h) ((point (ratios.pow h n)).mul J) :=
  scaled_mem (quotient_mem n p g) (equivalent_symm (error_eq n p x h))

/-- The exact increment: `p(x + h) - p(x)` is `h` times the Taylor quotient of order one. -/
theorem increment_eq (p : List FiniteRatio) (x h : FiniteRatio) :
    Equivalent ((value p (x.add h)).sub (value p x))
      (h.mul (quotient Nat.zero.succ p x h)) :=
  let q := quotient Nat.zero.succ p x h
  equivalent_trans
    (FiniteRatio.add_congr (value_add_eq Nat.zero.succ p x h) (equivalent_refl _))
    (equivalent_trans
      (FiniteRatio.add_congr (FiniteRatio.add_congr (FiniteRatio.add_congr (equivalent_refl zero)
        (FiniteRatio.mul_congr (derivativeAt_zero p x) (equivalent_refl one)))
        (equivalent_refl _)) (equivalent_refl _))
      (prove rationalRing rationalRingLaws
        (.cons (value p x) (.cons h (.cons q (Variables.nil rationalRing))))
        (.sub (.add (.add .zero (.mul e0 .one)) (.mul (.mul e1 .one) e2)) e0)
        (.mul e1 e2) rfl))

/-- The exact error of the tangent: `p(x + h) - p(x) - h p'(x)` is `h²` times the Taylor quotient of
order two. -/
theorem tangent_error_eq (p : List FiniteRatio) (x h : FiniteRatio) :
    Equivalent
      (((value p (x.add h)).sub (value p x)).sub (h.mul (derivativeAt Nat.zero.succ p x)))
      ((h.mul h).mul (quotient Nat.zero.succ.succ p x h)) :=
  let q := quotient Nat.zero.succ.succ p x h
  let d := derivativeAt Nat.zero.succ p x
  equivalent_trans
    (FiniteRatio.add_congr (FiniteRatio.add_congr (value_add_eq Nat.zero.succ.succ p x h)
      (equivalent_refl _)) (equivalent_refl _))
    (equivalent_trans
      (FiniteRatio.add_congr (FiniteRatio.add_congr (FiniteRatio.add_congr
        (FiniteRatio.add_congr (FiniteRatio.add_congr (equivalent_refl zero)
          (FiniteRatio.mul_congr (derivativeAt_zero p x) (equivalent_refl one)))
          (equivalent_refl _)) (equivalent_refl _)) (equivalent_refl _)) (equivalent_refl _))
      (prove rationalRing rationalRingLaws
        (.cons (value p x) (.cons h (.cons q (.cons d (Variables.nil rationalRing)))))
        (.sub (.sub (.add (.add (.add .zero (.mul e0 .one)) (.mul e3 (.mul e1 .one)))
          (.mul (.mul e1 (.mul e1 .one)) e2)) e0) (.mul e1 e3))
        (.mul (.mul e1 e1) e2) rfl))

/-- If the first derivative lies in `J` at every rational point between `x` and `x + h`, the
increment `p(x + h) - p(x)` lies in `h J`. -/
theorem increment_mem (p : List FiniteRatio) {x h : FiniteRatio} {J : RatioInterval}
    (g : ∀ y, Mem y ⟨x, x.add h⟩ → Mem (derivativeAt Nat.zero.succ p y) J) :
    Mem ((value p (x.add h)).sub (value p x)) ((point h).mul J) :=
  scaled_mem (quotient_mem _ p g) (equivalent_symm (increment_eq p x h))

/-- If the second divided-power derivative lies in `J` at every rational point between `x` and
`x + h`, the error `p(x + h) - p(x) - h p'(x)` of the tangent lies in `h² J`. -/
theorem tangent_error_mem (p : List FiniteRatio) {x h : FiniteRatio} {J : RatioInterval}
    (g : ∀ y, Mem y ⟨x, x.add h⟩ → Mem (derivativeAt Nat.zero.succ.succ p y) J) :
    Mem (((value p (x.add h)).sub (value p x)).sub (h.mul (derivativeAt Nat.zero.succ p x)))
      ((point (h.mul h)).mul J) :=
  scaled_mem (quotient_mem _ p g) (equivalent_symm (tangent_error_eq p x h))

/-- If the third divided-power derivative lies in `J` at every rational point between `x` and
`x + h`, the error of the second-order jet, `p(x + h) - (p(x) + p^[1](x) h + p^[2](x) h²)`, lies in
`h³ J`. -/
theorem jet_error_mem (p : List FiniteRatio) {x h : FiniteRatio} {J : RatioInterval}
    (g : ∀ y, Mem y ⟨x, x.add h⟩ → Mem (derivativeAt Nat.zero.succ.succ.succ p y) J) :
    Mem ((value p (x.add h)).sub
        (((value p x).add ((derivativeAt Nat.zero.succ p x).mul h)).add
          ((derivativeAt Nat.zero.succ.succ p x).mul (h.mul h))))
      ((point (h.mul (h.mul h))).mul J) :=
  scaled_mem (quotient_mem Nat.zero.succ.succ.succ p g)
    (equivalent_symm (equivalent_trans
      (FiniteRatio.add_congr (value_add_eq_jet_add p x h) (equivalent_refl _))
      (FiniteRatio.add_sub_cancel_left _ _)))

/-! ### Interval values of the derivative -/

/-- For `x` and `x + h` in `I`, the error of the Taylor polynomial with terms below degree `n` lies
in `h ^ n` times Horner's interval value of the derivative of order `n` at `I`. -/
theorem error_mem_horner (n : Nat) (p : List FiniteRatio) {x h : FiniteRatio}
    {I : RatioInterval} (hx : Mem x I) (hh : Mem (x.add h) I) :
    Mem (error n p x h) ((point (ratios.pow h n)).mul (horner (hasse ratios n p) I)) :=
  error_mem n p (fun _ hy => value_mem_horner (hasse ratios n p)
    (RatioInterval.mem_of_between hx hh hy))

/-- For `x` and `x + h` in `I`, the error of the Taylor polynomial with terms below degree `n` lies
in `h ^ n` times the power-sum interval value of the derivative of order `n` at `I`. -/
theorem error_mem_powerSum (n : Nat) (p : List FiniteRatio) {x h : FiniteRatio}
    {I : RatioInterval} (hx : Mem x I) (hh : Mem (x.add h) I) :
    Mem (error n p x h) ((point (ratios.pow h n)).mul (powerSum (hasse ratios n p) I)) :=
  error_mem n p (fun _ hy => value_mem_powerSum (hasse ratios n p)
    (RatioInterval.mem_of_between hx hh hy))

/-- For `x` and `x + h` in `I`, the increment `p(x + h) - p(x)` lies in `h` times the power-sum
interval value of the first derivative at `I`. -/
theorem increment_mem_powerSum (p : List FiniteRatio) {x h : FiniteRatio}
    {I : RatioInterval} (hx : Mem x I) (hh : Mem (x.add h) I) :
    Mem ((value p (x.add h)).sub (value p x))
      ((point h).mul (powerSum (hasse ratios Nat.zero.succ p) I)) :=
  increment_mem p (fun _ hy => value_mem_powerSum _ (RatioInterval.mem_of_between hx hh hy))

/-- For `x` and `x + h` in `I`, the increment `p(x + h) - p(x)` lies in `h` times Horner's interval
value of the first derivative at `I`. -/
theorem increment_mem_horner (p : List FiniteRatio) {x h : FiniteRatio}
    {I : RatioInterval} (hx : Mem x I) (hh : Mem (x.add h) I) :
    Mem ((value p (x.add h)).sub (value p x))
      ((point h).mul (horner (hasse ratios Nat.zero.succ p) I)) :=
  increment_mem p (fun _ hy => value_mem_horner _ (RatioInterval.mem_of_between hx hh hy))

/-- For `x` and `x + h` in `I`, the error `p(x + h) - p(x) - h p'(x)` lies in `h²` times the
power-sum interval value of the second divided-power derivative at `I`. -/
theorem tangent_error_mem_powerSum (p : List FiniteRatio) {x h : FiniteRatio}
    {I : RatioInterval} (hx : Mem x I) (hh : Mem (x.add h) I) :
    Mem (((value p (x.add h)).sub (value p x)).sub (h.mul (derivativeAt Nat.zero.succ p x)))
      ((point (h.mul h)).mul (powerSum (hasse ratios Nat.zero.succ.succ p) I)) :=
  tangent_error_mem p (fun _ hy => value_mem_powerSum _ (RatioInterval.mem_of_between hx hh hy))

/-- For `x` and `x + h` in `I`, the error of the second-order jet lies in `h³` times the power-sum
interval value of the third divided-power derivative at `I`. -/
theorem jet_error_mem_powerSum (p : List FiniteRatio) {x h : FiniteRatio}
    {I : RatioInterval} (hx : Mem x I) (hh : Mem (x.add h) I) :
    Mem ((value p (x.add h)).sub
        (((value p x).add ((derivativeAt Nat.zero.succ p x).mul h)).add
          ((derivativeAt Nat.zero.succ.succ p x).mul (h.mul h))))
      ((point (h.mul (h.mul h))).mul (powerSum (hasse ratios Nat.zero.succ.succ.succ p) I)) :=
  jet_error_mem p (fun _ hy => value_mem_powerSum _ (RatioInterval.mem_of_between hx hh hy))

/-! ### Explicit bounds -/

/-- Points between two points of absolute value at most `X` have absolute value at most `X`. -/
theorem abs_le_of_between {a b y X : FiniteRatio} (ha : Le a.abs X) (hb : Le b.abs X)
    (hy : Mem y ⟨a, b⟩) : Le y.abs X :=
  (mem_iff.mp hy).elim (fun up => FiniteRatio.abs_le_between up.left up.right ha hb)
    (fun down => FiniteRatio.abs_le_between down.left down.right hb ha)

/-- A bound of the absolute value of the derivative of order `n` between `x` and `x + h` bounds the
absolute value of the Taylor quotient. -/
theorem abs_quotient_le_of_bound (n : Nat) (p : List FiniteRatio) {x h M : FiniteRatio}
    (g : ∀ y, Mem y ⟨x, x.add h⟩ → Le (derivativeAt n p y).abs M) :
    Le (quotient n p x h).abs M :=
  FiniteRatio.abs_le_iff.mpr (And.intro
    (le_quotient n p (fun y hy => (FiniteRatio.abs_le_iff.mp (g y hy)).left))
    (quotient_le n p (fun y hy => (FiniteRatio.abs_le_iff.mp (g y hy)).right)))

/-- If `|x| ≤ X` and `|x + h| ≤ X`, the error of the Taylor polynomial with terms below degree `n`
is at most `|h ^ n|` times the derivative of order `n` at `X` of the polynomial with the absolute
values of the coefficients. -/
theorem abs_error_le (n : Nat) (p : List FiniteRatio) {x h X : FiniteRatio}
    (hx : Le x.abs X) (hh : Le (x.add h).abs X) :
    Le (error n p x h).abs ((ratios.pow h n).abs.mul (derivativeAt n (absolute p) X)) :=
  FiniteRatio.le_trans (FiniteRatio.le_of_equivalent (equivalent_trans
      (FiniteRatio.abs_congr (error_eq n p x h)) (FiniteRatio.abs_mul _ _)))
    (FiniteRatio.mul_le_mul_of_nonneg_left (FiniteRatio.abs_nonneg _)
      (abs_quotient_le_of_bound n p
        (fun _ hy => abs_derivativeAt_le n p (abs_le_of_between hx hh hy))))

/-- If `|x| ≤ X` and `|x + h| ≤ X`, the Taylor quotient of order `n` differs from the derivative of
order `n` at `x` by at most `|h|` times the derivative of order `n + 1` at `X` of the polynomial
with the absolute values of the coefficients. For `n = 1` this compares the difference quotient
with the first derivative. -/
theorem abs_quotient_sub_derivativeAt_le (n : Nat) (p : List FiniteRatio)
    {x h X : FiniteRatio} (hx : Le x.abs X) (hh : Le (x.add h).abs X) :
    Le ((quotient n p x h).sub (derivativeAt n p x)).abs
      (h.abs.mul (derivativeAt n.succ (absolute p) X)) :=
  have gap : Equivalent ((quotient n p x h).sub (derivativeAt n p x))
      (h.mul (quotient n.succ p x h)) :=
    equivalent_trans
      (FiniteRatio.add_congr (CoeffList.taylorQuotient_eq_add ratiosLaws ratiosLaws
        (ratios.isHom_id ratiosLaws) n p x h) (equivalent_refl _))
      (FiniteRatio.add_sub_cancel_left (derivativeAt n p x) _)
  FiniteRatio.le_trans (FiniteRatio.le_of_equivalent
      (equivalent_trans (FiniteRatio.abs_congr gap) (FiniteRatio.abs_mul _ _)))
    (FiniteRatio.mul_le_mul_of_nonneg_left (FiniteRatio.abs_nonneg h)
      (abs_quotient_le_of_bound n.succ p
        (fun _ hy => abs_derivativeAt_le n.succ p (abs_le_of_between hx hh hy))))

/-! ### Pure powers -/

/-- The derivative of order `n` of `c X ^ n` is `c` everywhere. -/
theorem derivativeAt_monomial (n : Nat) (c y : FiniteRatio) :
    Equivalent (derivativeAt n (monomial ratios n c) y) c :=
  ratiosLaws.trans (CoeffList.aeval_congr ratiosLaws ratiosLaws (ratios.isHom_id ratiosLaws)
    (CoeffList.hasse_monomial ratiosLaws n c) (equivalent_refl y))
    (CoeffList.aeval_C ratiosLaws c y)

/-- The Taylor quotient of order `n` of `c X ^ n` is `c` for every point and step. -/
theorem quotient_monomial (n : Nat) (c x h : FiniteRatio) :
    Equivalent (quotient n (monomial ratios n c) x h) c :=
  RatioInterval.mem_point_iff.mp (quotient_mem n _ (fun y _ =>
    RatioInterval.mem_point_iff.mpr (derivativeAt_monomial n c y)))

/-- For `c X ^ n` the error of the Taylor polynomial with terms below degree `n` is exactly
`c h ^ n`, so the enclosure of the error is attained at every point and every step. -/
theorem error_monomial (n : Nat) (c x h : FiniteRatio) :
    Equivalent (error n (monomial ratios n c) x h) ((ratios.pow h n).mul c) :=
  equivalent_trans (error_eq n _ x h)
    (FiniteRatio.mul_congr (equivalent_refl _) (quotient_monomial n c x h))

end Omega.RatioPolynomial
