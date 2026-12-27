/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.PolynomialError.Enclosure

/-!
Omega original.

The centred second difference `(p(x + h) - 2 p(x) + p(x - h)) / h²` of a polynomial with rational
coefficients differs from the ordinary second derivative by `h²` times a sum of two Taylor
quotients of order four. This gives an interval and an explicit bound for the difference, attained
by every multiple of `X⁴`.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioPolynomial

open Omega.Polynomial (Expr Variables prove e0 e1 e2 e3 e4 e5)
open FiniteRatio (Le Equivalent zero one abs)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open CoeffList (monomial)
open RatioInterval (Mem point mem_iff)

/-- The second difference `p(x + h) + p(x - h) - 2 p(x)`. -/
def secondDifference (p : List FiniteRatio) (x h : FiniteRatio) : FiniteRatio :=
  ((value p (x.add h)).add (value p (x.sub h))).sub ((value p x).add (value p x))

/-- The sum of the two Taylor quotients of order four at the steps `h` and `-h`. -/
def fourthQuotients (p : List FiniteRatio) (x h : FiniteRatio) : FiniteRatio :=
  let four := Nat.zero.succ.succ.succ.succ
  (quotient four p x h).add (quotient four p x h.neg)

private def sumExpr (h : Expr) : Expr :=
  .add (.add (.add (.add .zero (.mul e0 .one)) (.mul e1 (.mul h .one)))
    (.mul e2 (.mul h (.mul h .one)))) (.mul e3 (.mul h (.mul h (.mul h .one))))

private def powerExpr (h : Expr) : Expr := .mul h (.mul h (.mul h (.mul h .one)))

/-- The exact second difference: `p(x + h) + p(x - h) - 2 p(x) = h² (2 p^[2](x) + h² s)` with `s`
the sum of the Taylor quotients of order four at `h` and `-h`. -/
theorem secondDifference_eq (p : List FiniteRatio) (x h : FiniteRatio) :
    let second := derivativeAt Nat.zero.succ.succ p x
    Equivalent (secondDifference p x h)
      ((h.mul h).mul ((second.add second).add ((h.mul h).mul (fourthQuotients p x h)))) :=
  let four := Nat.zero.succ.succ.succ.succ
  let d := fun k => derivativeAt k p x
  let a := quotient four p x h
  let b := quotient four p x h.neg
  let vars : Variables FiniteRatio := .cons (d Nat.zero) (.cons (d Nat.zero.succ)
    (.cons (d Nat.zero.succ.succ) (.cons (d Nat.zero.succ.succ.succ)
      (.cons h (.cons a (.cons b (Variables.nil rationalRing)))))))
  have start := equivalent_symm (derivativeAt_zero p x)
  equivalent_trans
    (FiniteRatio.add_congr
      (FiniteRatio.add_congr (value_add_eq four p x h) (value_add_eq four p x h.neg))
      (FiniteRatio.neg_congr (FiniteRatio.add_congr start start)))
    (prove rationalRing rationalRingLaws vars
      (.sub (.add (.add (sumExpr e4) (.mul (powerExpr e4) e5))
          (.add (sumExpr (.neg e4)) (.mul (powerExpr (.neg e4)) Omega.Polynomial.e6)))
        (.add e0 e0))
      (.mul (.mul e4 e4) (.add (.add e2 e2) (.mul (.mul e4 e4) (.add e5 Omega.Polynomial.e6))))
      rfl)

/-- For `h ≠ 0` the centred second difference divided by `h²` differs from `2 p^[2](x)` by exactly
`h²` times the sum of the two Taylor quotients of order four. -/
theorem secondDifference_div_sub (p : List FiniteRatio) (x : FiniteRatio) {h : FiniteRatio}
    (hh : Not (Equivalent h zero)) :
    let second := derivativeAt Nat.zero.succ.succ p x
    Equivalent (((h.mul h).inv.mul (secondDifference p x h)).sub (second.add second))
      ((h.mul h).mul (fourthQuotients p x h)) :=
  have hs : Not (Equivalent (h.mul h) zero) := fun e =>
    (FiniteRatio.mul_eq_zero_iff.mp e).elim hh hh
  equivalent_trans
    (FiniteRatio.add_congr (equivalent_trans
      (FiniteRatio.mul_congr (equivalent_refl _) (secondDifference_eq p x h))
      (FiniteRatio.inv_mul_cancel_left hs _)) (equivalent_refl _))
    (FiniteRatio.add_sub_cancel_left _ _)

/-- Both neighbours and the centre lie between `x - h` and `x + h`, whatever the sign of `h`. -/
private theorem centre_mem (x h : FiniteRatio) : Mem x ⟨x.sub h, x.add h⟩ :=
  have shift {s t : FiniteRatio} (k : Le s t) : Le (x.add s) (x.add t) :=
    FiniteRatio.add_le_add_left k x
  have base : Equivalent (x.add zero) x := rationalRingLaws.add_zero x
  mem_iff.mpr ((FiniteRatio.le_total zero h).elim
    (fun k => Or.inl (And.intro
      (FiniteRatio.le_congr (equivalent_refl _) base (shift (FiniteRatio.neg_nonpos k)))
      (FiniteRatio.le_congr base (equivalent_refl _) (shift k))))
    (fun k => Or.inr (And.intro
      (FiniteRatio.le_congr (equivalent_refl _) base (shift k))
      (FiniteRatio.le_congr base (equivalent_refl _) (shift (FiniteRatio.neg_nonneg k))))))

private theorem both_mem (p : List FiniteRatio) {x h : FiniteRatio} {J : RatioInterval}
    (g : ∀ y, Mem y ⟨x.sub h, x.add h⟩ →
      Mem (derivativeAt Nat.zero.succ.succ.succ.succ p y) J) :
    And (Mem (quotient Nat.zero.succ.succ.succ.succ p x h) J)
      (Mem (quotient Nat.zero.succ.succ.succ.succ p x h.neg) J) :=
  let I : RatioInterval := ⟨x.sub h, x.add h⟩
  And.intro
    (quotient_mem _ p (fun y hy =>
      g y (RatioInterval.mem_of_between (centre_mem x h) (RatioInterval.mem_upper I) hy)))
    (quotient_mem _ p (fun y hy =>
      g y (RatioInterval.mem_of_between (centre_mem x h) (RatioInterval.mem_lower I) hy)))

private theorem mem_add_self {J : RatioInterval} {a b : FiniteRatio} (ha : Mem a J)
    (hb : Mem b J) : Mem (a.add b) (J.add J) :=
  (FiniteRatio.le_total J.lower J.upper).elim
    (fun o => RatioInterval.mem_add_of_ordered o o ha hb)
    (fun o =>
      have low {c : FiniteRatio} (hc : Mem c J) : Le J.upper c :=
        FiniteRatio.le_trans (FiniteRatio.le_min o (FiniteRatio.le_refl J.upper)) hc.left
      have high {c : FiniteRatio} (hc : Mem c J) : Le c J.lower :=
        FiniteRatio.le_trans hc.right (FiniteRatio.max_le (FiniteRatio.le_refl J.lower) o)
      mem_iff.mpr (Or.inr (And.intro (FiniteRatio.add_le_add (low ha) (low hb))
        (FiniteRatio.add_le_add (high ha) (high hb)))))

/-- If the fourth divided-power derivative lies in `J` at every rational point between `x - h` and
`x + h`, the centred second difference divided by `h²` differs from `2 p^[2](x)`, the ordinary
second derivative, by an element of `h² (J + J)`. -/
theorem secondDifference_div_sub_mem (p : List FiniteRatio) {x h : FiniteRatio}
    {J : RatioInterval} (hh : Not (Equivalent h zero))
    (g : ∀ y, Mem y ⟨x.sub h, x.add h⟩ →
      Mem (derivativeAt Nat.zero.succ.succ.succ.succ p y) J) :
    let second := derivativeAt Nat.zero.succ.succ p x
    Mem (((h.mul h).inv.mul (secondDifference p x h)).sub (second.add second))
      ((point (h.mul h)).mul (J.add J)) :=
  have both := both_mem p g
  RatioInterval.mem_congr (equivalent_symm (secondDifference_div_sub p x hh))
    (RatioInterval.mem_mul (RatioInterval.mem_point (h.mul h)) (mem_add_self both.left both.right))

/-- If the fourth divided-power derivative has absolute value at most `M` at every rational point
between `x - h` and `x + h`, the centred second difference divided by `h²` differs from the ordinary
second derivative by at most `2 M h²`. -/
theorem abs_secondDifference_div_sub_le (p : List FiniteRatio) {x h M : FiniteRatio}
    (hh : Not (Equivalent h zero))
    (g : ∀ y, Mem y ⟨x.sub h, x.add h⟩ →
      Le (derivativeAt Nat.zero.succ.succ.succ.succ p y).abs M) :
    let second := derivativeAt Nat.zero.succ.succ p x
    Le (((h.mul h).inv.mul (secondDifference p x h)).sub (second.add second)).abs
      ((M.add M).mul (h.mul h)) :=
  have hs : Le zero (h.mul h) := (FiniteRatio.le_total zero h).elim
    (fun k => FiniteRatio.mul_nonneg k k)
    (fun k => FiniteRatio.le_congr (equivalent_refl zero)
      (prove rationalRing rationalRingLaws (.cons h (Variables.nil rationalRing))
        (.mul (.neg e0) (.neg e0)) (.mul e0 e0) rfl)
      (FiniteRatio.mul_nonneg (FiniteRatio.neg_nonneg k) (FiniteRatio.neg_nonneg k)))
  let I : RatioInterval := ⟨x.sub h, x.add h⟩
  let four := Nat.zero.succ.succ.succ.succ
  have up : Le (quotient four p x h).abs M := abs_quotient_le_of_bound _ p (fun y hy =>
    g y (RatioInterval.mem_of_between (centre_mem x h) (RatioInterval.mem_upper I) hy))
  have down : Le (quotient four p x h.neg).abs M := abs_quotient_le_of_bound _ p (fun y hy =>
    g y (RatioInterval.mem_of_between (centre_mem x h) (RatioInterval.mem_lower I) hy))
  FiniteRatio.le_congr
    (equivalent_symm (equivalent_trans (FiniteRatio.abs_congr (secondDifference_div_sub p x hh))
      (FiniteRatio.abs_mul_of_nonneg_left hs _)))
    (FiniteRatio.mul_comm (h.mul h) (M.add M))
    (FiniteRatio.mul_le_mul_of_nonneg_left hs
      (FiniteRatio.le_trans (FiniteRatio.abs_add_le _ _) (FiniteRatio.add_le_add up down)))

/-- If `|x| + |h| ≤ X`, the centred second difference divided by `h²` differs from the ordinary
second derivative by at most `C h²`, where `C` is twice the fourth divided-power derivative at `X`
of the polynomial with the absolute values of the coefficients. -/
theorem abs_secondDifference_div_sub_le_explicit (p : List FiniteRatio) {x h X : FiniteRatio}
    (hh : Not (Equivalent h zero)) (hX : Le (x.abs.add h.abs) X) :
    let second := derivativeAt Nat.zero.succ.succ p x
    let fourth := derivativeAt Nat.zero.succ.succ.succ.succ (absolute p) X
    Le (((h.mul h).inv.mul (secondDifference p x h)).sub (second.add second)).abs
      ((fourth.add fourth).mul (h.mul h)) :=
  have upper : Le (x.add h).abs X := FiniteRatio.le_trans (FiniteRatio.abs_add_le x h) hX
  have lower : Le (x.sub h).abs X :=
    FiniteRatio.le_trans (FiniteRatio.abs_add_le x h.neg)
      (FiniteRatio.le_congr (FiniteRatio.add_congr (equivalent_refl _)
        (equivalent_symm (FiniteRatio.abs_neg h))) (equivalent_refl X) hX)
  abs_secondDifference_div_sub_le p hh
    (fun _ hy => abs_derivativeAt_le _ p (abs_le_of_between lower upper hy))

/-- For `c X⁴` the centred second difference divided by `h²` differs from the ordinary second
derivative by exactly `2 c h²`, at every point and every step `h ≠ 0`. -/
theorem secondDifference_div_sub_monomial (c x : FiniteRatio) {h : FiniteRatio}
    (hh : Not (Equivalent h zero)) :
    let p := monomial ratios Nat.zero.succ.succ.succ.succ c
    let second := derivativeAt Nat.zero.succ.succ p x
    Equivalent (((h.mul h).inv.mul (secondDifference p x h)).sub (second.add second))
      ((c.add c).mul (h.mul h)) :=
  equivalent_trans (secondDifference_div_sub _ x hh)
    (equivalent_trans (FiniteRatio.mul_congr (equivalent_refl _)
      (FiniteRatio.add_congr (quotient_monomial _ c x h) (quotient_monomial _ c x h.neg)))
      (FiniteRatio.mul_comm _ _))

end Omega.RatioPolynomial
