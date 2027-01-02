/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.RatioInterval.Sequence.RealOrder
public import OmegaMath.Calculus.GridScheme.Exact.Near

/-!
Omega original.

Calculations with inequalities of real numbers that are given by sequences of intervals. An
inequality follows from a sum of proved inequalities by an identity in the ring, and a common
positive factor that is a sum of ones can be removed. The relation `Within x b` says that the
absolute value of `x` is at most `b`; it respects products, and a rational `b` gives a bound of the
distance from zero.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioInterval.Sequence.RealNumber

open Omega.Polynomial (Expr Variables prove e0 e1 e2 e3)
open FiniteRatio (Le Lt Equivalent zero one)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)

variable {x y : RealNumber}

/-! ### Inequalities -/

/-- An inequality follows from an inequality `s ≤ t` and an identity `x + t = y + s`. -/
theorem atMost_of_certificate {s t : RealNumber} (h : AtMost s t)
    (e : Equal (ring.add x t) (ring.add y s)) : AtMost x y :=
  have same : Equal (ring.sub t s) (ring.sub y x) :=
    ringLaws.trans (prove ring ringLaws (.cons x (.cons s (.cons t (.nil ring)))) (e2.sub e1)
      ((e0.add e2).sub (e0.add e1)) rfl)
      (ringLaws.trans (ringLaws.add_congr e (ringLaws.refl _)) (prove ring ringLaws
        (.cons x (.cons s (.cons y (.nil ring)))) ((e2.add e1).sub (e0.add e1)) (e2.sub e0) rfl))
  atMost_iff_sub.mpr (atMost_congr (ringLaws.refl ring.zero) same (atMost_iff_sub.mp h))

/-! ### Sums of ones -/

/-- The ratio `n + 1`, written as a sum of ones. -/
def ratioNumeral (n : Nat) : FiniteRatio :=
  Nat.rec (motive := fun _ => FiniteRatio) one (fun _ c => c.add one) n

/-- The real number `n + 1`, written as a sum of ones. -/
def numeral (n : Nat) : RealNumber :=
  Nat.rec (motive := fun _ => RealNumber) ring.one (fun _ x => ring.add x ring.one) n

/-- The two sums of ones are equal. -/
theorem numeral_equal (n : Nat) : Equal (numeral n) (ofRatio (ratioNumeral n)) :=
  Nat.rec (motive := fun n => Equal (numeral n) (ofRatio (ratioNumeral n)))
    (ringLaws.refl ring.one)
    (fun n ih => ringLaws.trans (ringLaws.add_congr ih (ringLaws.refl ring.one))
      (ringLaws.symm (ofRatio_isHom.map_add (ratioNumeral n) one))) n

/-- A sum of ones is positive. -/
theorem ratioNumeral_pos (n : Nat) : Lt zero (ratioNumeral n) :=
  Nat.rec (motive := fun n => Lt zero (ratioNumeral n)) FiniteRatio.zero_lt_one
    (fun _ ih => FiniteRatio.lt_congr (rationalRingLaws.add_zero zero) (equivalent_refl _)
      (FiniteRatio.add_lt_add_of_lt_of_le ih FiniteRatio.zero_lt_one.left)) n

/-- A sum of ones is nonnegative. -/
theorem numeral_nonneg (n : Nat) : AtMost ring.zero (numeral n) :=
  atMost_congr (ringLaws.refl ring.zero) (ringLaws.symm (numeral_equal n))
    (atMost_ofRatio_iff.mpr (ratioNumeral_pos n).left)

/-- An inequality between the same positive multiples of two numbers holds for the numbers. -/
theorem atMost_of_multiple (n : Nat)
    (h : AtMost (ring.mul (numeral n) x) (ring.mul (numeral n) y)) :
    AtMost x y :=
  let c := ratioNumeral n
  let d := c.inv
  let N := numeral n
  have hc : Lt zero c := ratioNumeral_pos n
  have unit : Equal (ring.mul (ofRatio d) N) ring.one :=
    ringLaws.trans (ringLaws.mul_congr (ringLaws.refl (ofRatio d)) (numeral_equal n))
      (ringLaws.trans (ringLaws.symm (ofRatio_isHom.map_mul d c))
        (ofRatio_isHom.congr (equivalent_trans (rationalRingLaws.mul_comm d c)
          (FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos hc)))))
  have back (z : RealNumber) : Equal (ring.mul (ofRatio d) (ring.mul N z)) z :=
    ringLaws.trans (ringLaws.symm (ringLaws.mul_assoc _ _ _))
      (ringLaws.trans (ringLaws.mul_congr unit (ringLaws.refl z)) (ringLaws.one_mul z))
  atMost_congr (back x) (back y)
    (atMost_mul_left (atMost_ofRatio_iff.mpr (FiniteRatio.inv_nonneg hc.left)) h)

/-- An inequality follows from the inequality of the doubled numbers. -/
theorem atMost_of_twice (h : AtMost (ring.add x x) (ring.add y y)) : AtMost x y :=
  have double (z : RealNumber) : Equal (ring.add z z) (ring.mul (numeral Nat.zero.succ) z) :=
    prove ring ringLaws (.cons z (.nil ring)) (e0.add e0) ((Expr.one.add .one).mul e0) rfl
  atMost_of_multiple Nat.zero.succ (atMost_congr (double x) (double y) h)

/-! ### Bounds of the absolute value -/

/-- The absolute value of `x` is at most `b`: both `x` and `-x` are at most `b`. -/
def Within (x b : RealNumber) : Prop := And (AtMost x b) (AtMost (ring.neg x) b)

/-- A bound of the absolute value is nonnegative. -/
theorem Within.nonneg {b : RealNumber} (h : Within x b) : AtMost ring.zero b :=
  atMost_of_twice (atMost_of_certificate (atMost_add h.left h.right) (prove ring ringLaws
      (.cons b (.cons x (Variables.nil ring))) (.add (.add .zero .zero) (.add e0 e0)) (.add (.add e0
      e0) (.add e1 (.neg e1))) rfl))

/-- A nonnegative number is a bound of its own absolute value. -/
theorem Within.of_nonneg {b : RealNumber} (h : AtMost ring.zero b) : Within b b :=
  And.intro (atMost_refl b) (atMost_of_certificate (atMost_add h h)
      (prove ring ringLaws (.cons b (Variables.nil ring)) (.add (.neg e0) (.add e0 e0)) (.add e0
      (.add .zero .zero)) rfl))

/-- Bounds of the absolute value respect equality. -/
theorem Within.congr {b c : RealNumber} (e : Equal x y) (f : Equal b c) (h : Within x b) :
    Within y c :=
  And.intro (atMost_congr e f h.left) (atMost_congr (ringLaws.neg_congr e) f h.right)

/-- A bound of the absolute value may be enlarged. -/
theorem Within.weaken {b c : RealNumber} (h : Within x b) (l : AtMost b c) : Within x c :=
  And.intro (atMost_trans h.left l) (atMost_trans h.right l)

/-- A number and its negative have the same bounds of the absolute value. -/
theorem Within.neg {b : RealNumber} (h : Within x b) : Within (ring.neg x) b :=
  And.intro h.right (atMost_congr (prove ring ringLaws (.cons x (Variables.nil ring)) e0
      (.neg (.neg e0)) rfl) (ringLaws.refl b) h.left)

/-- The absolute value of a product is at most the product of the bounds. -/
theorem Within.mul {b c : RealNumber} (h : Within x b) (g : Within y c) :
    Within (ring.mul x y) (ring.mul b c) :=
  have p := atMost_iff_sub.mp h.left
  have m := atMost_iff_sub.mp h.right
  have q := atMost_iff_sub.mp g.left
  have n := atMost_iff_sub.mp g.right
  let w : Variables RealNumber := .cons x (.cons y (.cons b (.cons c (.nil ring))))
  let P := e2.sub e0
  let M := e2.sub e0.neg
  let Q := e3.sub e1
  let N := e3.sub e1.neg
  And.intro
    (atMost_of_twice (atMost_of_certificate (atMost_add (atMost_zero_mul p n) (atMost_zero_mul m q))
      (prove ring ringLaws w (((e0.mul e1).add (e0.mul e1)).add ((P.mul N).add (M.mul Q)))
        (((e2.mul e3).add (e2.mul e3)).add (.add .zero .zero)) rfl)))
    (atMost_of_twice (atMost_of_certificate (atMost_add (atMost_zero_mul p q) (atMost_zero_mul m n))
      (prove ring ringLaws w
        (((e0.mul e1).neg.add (e0.mul e1).neg).add ((P.mul Q).add (M.mul N)))
        (((e2.mul e3).add (e2.mul e3)).add (.add .zero .zero)) rfl)))

/-- A real number whose absolute value is at most the ratio `e` is within `e` of zero. -/
theorem Within.near {e : FiniteRatio} (h : Within x (ofRatio e)) : Near x zero e := fun k =>
  And.intro
    (FiniteRatio.le_congr (equivalent_refl _)
      (equivalent_symm (rationalRingLaws.zero_add e)) (h.left k))
    (FiniteRatio.le_congr (equivalent_symm (rationalRingLaws.zero_add _)) (equivalent_refl _)
      (FiniteRatio.le_congr (equivalent_refl _) (FiniteRatio.neg_neg _)
        (FiniteRatio.neg_le_neg (h.right k))))

/-- If the absolute value of `(n + 1) x` is at most `m + 1`, then `x (n + 1) d` is within
`(m + 1) d` of zero. -/
theorem near_of_multiple (n m : Nat) {d e r : FiniteRatio} (h : Within (ring.mul (numeral n) x)
    (numeral m)) (hd : Le zero d) (he : Equivalent ((ratioNumeral n).mul d) e)
    (hr : Equivalent ((ratioNumeral m).mul d) r) : Near (ring.mul x (ofRatio e)) zero r :=
  let N := numeral n
  have big : Near (ring.mul N x) zero (ratioNumeral m) :=
    (h.congr (ringLaws.refl _) (numeral_equal m)).near
  have factor : Equal (ring.mul N (ofRatio d)) (ofRatio e) :=
    ringLaws.trans (ringLaws.mul_congr (numeral_equal n) (ringLaws.refl (ofRatio d)))
      (ringLaws.trans (ringLaws.symm (ofRatio_isHom.map_mul (ratioNumeral n) d))
        (ofRatio_isHom.congr he))
  ((big.scale (d := d) (FiniteRatio.le_of_equivalent (FiniteRatio.abs_of_nonneg hd))).congr
    (ringLaws.trans (prove ring ringLaws (.cons N (.cons x (.cons (ofRatio d) (Variables.nil
        ring)))) (.mul (.mul e0 e1) e2) (.mul e1 (.mul e0 e2)) rfl)
      (ringLaws.mul_congr (ringLaws.refl x) factor))).same (FiniteRatio.zero_mul d) hr

/-- A real number within the distance `e` of zero has an absolute value of at most `e`. -/
theorem Within.of_near {e : FiniteRatio} (h : Near x zero e) : Within x (ofRatio e) :=
  And.intro
    (fun k => FiniteRatio.le_congr (equivalent_refl _) (rationalRingLaws.zero_add e) (h k).left)
    (fun k => FiniteRatio.le_trans (FiniteRatio.neg_le_neg (h k).right)
      (FiniteRatio.le_of_equivalent (prove rationalRing rationalRingLaws (.cons e (Variables.nil
          rationalRing)) (.neg (.sub .zero e0)) e0 rfl)))

end Omega.RatioInterval.Sequence.RealNumber
