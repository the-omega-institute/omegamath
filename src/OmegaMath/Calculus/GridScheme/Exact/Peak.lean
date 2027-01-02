/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.GridScheme.Flow.Curvature

/-!
Omega original.

The function `v(s) = 1 / (1 + s²)` and its Taylor polynomial of third order. The remainder is the
product of `η⁴` and a number of absolute value at most one, because it is the imaginary part of a
product of numbers `1 / (s - i)`, and these lie in the unit disk. The function satisfies
`v'' = 6 v² - 8 v³`.
-/

noncomputable section

@[expose] public section

namespace Omega.GridScheme

open Omega.Polynomial (Variables prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans add_congr mul_congr)
open FiniteRatio (le_refl le_trans le_congr add_le_add le_of_equivalent ge_of_equivalent)
open FiniteRatio (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)

/-! ### Products of numbers in the unit disk -/

/-- If `x² + y² ≤ 1`, the absolute value of `y` is at most one. -/
theorem abs_le_one_of_disk {x y : FiniteRatio} (h : Le ((x.mul x).add (y.mul y)) one) : Le y.abs one
    :=
  have half {z : FiniteRatio} (g : Le (one.add one) (((one.add one).add (one.sub z)).add (one.sub
      z))) : Le z one :=
    FiniteRatio.le_of_mul_le_mul_left (c := (one.add one)) (ofNat_succ_pos Nat.one)
      (le_of_certificate g (prove rationalRing rationalRingLaws (.cons z (Variables.nil
          rationalRing)) (.add (.mul (.add .one .one) e0) (.add (.add (.add .one .one) (.sub .one
          e0)) (.sub .one e0))) (.add (.mul (.add .one .one) .one) (.add .one .one)) rfl))
  abs_le
    (half (le_of_certificate (add_le_add h (add_le_add (square_nonneg x) (square_nonneg (y.sub
        one)))) (prove rationalRing rationalRingLaws (.cons x (.cons y (Variables.nil
        rationalRing))) (.add (.add .one .one) (.add .one (.add (.mul e0 e0) (.mul (.sub e1 .one)
        (.sub e1 .one))))) (.add (.add (.add (.add .one .one) (.sub .one e1)) (.sub .one e1))
        (.add (.add (.mul e0 e0) (.mul e1 e1)) (.add .zero .zero))) rfl)))
    (half (le_of_certificate (add_le_add h (add_le_add (square_nonneg x) (square_nonneg (y.add
        one)))) (prove rationalRing rationalRingLaws (.cons x (.cons y (Variables.nil
        rationalRing))) (.add (.add .one .one) (.add .one (.add (.mul e0 e0) (.mul (.add e1 .one)
        (.add e1 .one))))) (.add (.add (.add (.add .one .one) (.sub .one (.neg e1))) (.sub .one
        (.neg e1))) (.add (.add (.mul e0 e0) (.mul e1 e1)) (.add .zero .zero))) rfl)))

/-- The product of two complex numbers with absolute values of at most one has an absolute value of
at most one. -/
theorem disk_mul {x y z w : FiniteRatio} (h : Le ((x.mul x).add (y.mul y)) one)
    (g : Le ((z.mul z).add (w.mul w)) one) :
    Le ((((x.mul z).sub (y.mul w)).mul ((x.mul z).sub (y.mul w))).add (((x.mul w).add (y.mul z)).mul
        ((x.mul w).add (y.mul z)))) one :=
  le_of_certificate (add_le_add (mul_le_mul_of_nonneg_left (add_nonneg (square_nonneg x)
      (square_nonneg y)) g) h) (prove rationalRing rationalRingLaws (.cons x (.cons z (.cons y
      (.cons w (Variables.nil rationalRing))))) (.add (.add (.mul (.sub (.mul e0 e1) (.mul e2 e3))
      (.sub (.mul e0 e1) (.mul e2 e3))) (.mul (.add (.mul e0 e3) (.mul e2 e1)) (.add (.mul e0 e3)
      (.mul e2 e1)))) (.add (.mul (.add (.mul e0 e0) (.mul e2 e2)) .one) .one)) (.add .one
      (.add (.mul (.add (.mul e0 e0) (.mul e2 e2)) (.add (.mul e1 e1) (.mul e3 e3))) (.add (.mul e0
      e0) (.mul e2 e2)))) rfl)

/-! ### The function `1 / (1 + s²)` -/

/-- The function `1 / (1 + s²)`. -/
def peak (s : FiniteRatio) : FiniteRatio := (one.add (s.mul s)).inv

/-- The function `s / (1 + s²)`. Together with `peak s` it forms the number `1 / (s - i)`. -/
def peakTail (s : FiniteRatio) : FiniteRatio := (s.mul (peak s))

/-- The defining equation `v (1 + s²) = 1`. -/
theorem peak_mul (s : FiniteRatio) : Equivalent ((peak s).mul (one.add (s.mul s))) one :=
  equivalent_trans (FiniteRatio.mul_comm _ _)
    (FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos (one_add_square_pos s)))

/-- The values lie between zero and one. -/
theorem peak_bounds (s : FiniteRatio) : And (Le zero (peak s)) (Le (peak s) one) :=
  have hs : Le zero (s.mul s) := square_nonneg s
  have nonneg : Le zero (peak s) := FiniteRatio.inv_nonneg (one_add_square_pos s).left
  And.intro nonneg (le_of_certificate (add_le_add (le_of_equivalent (peak_mul s)) (mul_nonneg nonneg
      hs)) (prove rationalRing rationalRingLaws (.cons (peak s) (.cons s (Variables.nil
      rationalRing))) (.add e0 (.add .one (.mul e0 (.mul e1 e1)))) (.add .one (.add (.mul e0
      (.add .one (.mul e1 e1))) .zero)) rfl))

/-- The square of the absolute value of `1 / (s - i)` is `1 / (1 + s²)`. -/
theorem peak_square (s : FiniteRatio) :
    Equivalent (((peakTail s).mul (peakTail s)).add ((peak s).mul (peak s))) (peak s) :=
  eqv_of_certificate (mul_congr (equivalent_refl (peak s)) (peak_mul s)) (prove rationalRing
      rationalRingLaws (.cons s (.cons (peak s) (Variables.nil rationalRing)))
      (.add (.add (.mul (.mul e0 e1) (.mul e0 e1)) (.mul e1 e1)) (.mul e1 .one)) (.add e1 (.mul e1
      (.mul e1 (.add .one (.mul e0 e0))))) rfl)

/-- The number `1 / (s - i)` lies in the unit disk. -/
theorem peak_disk (s : FiniteRatio) :
    Le (((peakTail s).mul (peakTail s)).add ((peak s).mul (peak s))) one :=
  le_trans (le_of_equivalent (peak_square s)) (peak_bounds s).right

/-- The function depends only on the value of its argument. -/
theorem peak_congr {s t : FiniteRatio} (h : Equivalent s t) : Equivalent (peak s) (peak t) :=
  FiniteRatio.inv_congr (add_congr (equivalent_refl one) (mul_congr h h))

/-- The derivative of `1 / (1 + s²)`. -/
def peakFirst (s : FiniteRatio) : FiniteRatio :=
  let d := peak s
  let r := peakTail s
  ((r.mul d).add (d.mul r)).neg

/-- Half the second derivative of `1 / (1 + s²)`. -/
def peakSecond (s : FiniteRatio) : FiniteRatio :=
  let d := peak s
  let r := peakTail s
  ((((r.mul r).sub (d.mul d)).mul d).add (((r.mul d).add (d.mul r)).mul r))

/-- A sixth of the third derivative of `1 / (1 + s²)`. -/
def peakThird (s : FiniteRatio) : FiniteRatio :=
  let d := peak s
  let r := peakTail s
  ((((r.mul r).sub (d.mul d)).mul ((r.mul d).add (d.mul r))).add (((r.mul d).add (d.mul r)).mul
      ((r.mul r).sub (d.mul d)))).neg

/-- The second derivative satisfies `v'' = 6 v² - 8 v³`. -/
theorem peakSecond_eq (s : FiniteRatio) :
    Equivalent ((peakSecond s).add (peakSecond s))
      (((((((one.add one).add one).add one).add one).add one).mul ((peak s).mul (peak s))).sub
          ((((((((one.add one).add one).add one).add one).add one).add one).add one).mul
          (((peak s).mul (peak s)).mul (peak s)))) :=
  let d := peak s
  let r := peakTail s
  (eqv_of_certificate (mul_congr (equivalent_refl ((((((one.add one).add one).add one).add one).add
      one).mul d)) (peak_square s)) (prove rationalRing rationalRingLaws (.cons r (.cons d
      (Variables.nil rationalRing))) (.add (.add (.add (.mul (.sub (.mul e0 e0) (.mul e1 e1)) e1)
      (.mul (.add (.mul e0 e1) (.mul e1 e0)) e0)) (.add (.mul (.sub (.mul e0 e0) (.mul e1 e1)) e1)
      (.mul (.add (.mul e0 e1) (.mul e1 e0)) e0)))
      (.mul (.mul (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one) e1) e1))
      (.add (.sub (.mul (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one) (.mul e1
      e1)) (.mul (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one) .one)
      .one) (.mul (.mul e1 e1) e1))) (.mul (.mul (.add (.add (.add (.add (.add .one .one) .one)
      .one) .one) .one) e1) (.add (.mul e0 e0) (.mul e1 e1)))) rfl))

/-- The third coefficient has an absolute value of at most one. -/
theorem peakThird_le (s : FiniteRatio) : Le (peakThird s).abs one :=
  have square := disk_mul (peak_disk s) (peak_disk s)
  abs_neg_le (abs_le_one_of_disk (disk_mul square square))

/-- The expansion of `1 / (t - i)` in powers of `η = t - s`, with the remainder
`η⁴ / ((s - i)⁴ (t - i))`, in terms of real and imaginary parts. -/
private theorem reciprocal_expansion {d r d' r' η : FiniteRatio}
    (re : Equivalent ((r'.sub r).add (η.mul ((r.mul r').sub (d.mul d')))) zero)
    (im : Equivalent ((d'.sub d).add (η.mul ((r.mul d').add (d.mul r')))) zero) :
    Equivalent (d'.sub (((d.add (((r.mul d).add (d.mul r)).neg.mul η)).add
        (((((r.mul r).sub (d.mul d)).mul d).add (((r.mul d).add (d.mul r)).mul r)).mul (η.mul
        η))).add (((((r.mul r).sub (d.mul d)).mul ((r.mul d).add (d.mul r))).add (((r.mul d).add
        (d.mul r)).mul ((r.mul r).sub (d.mul d)))).neg.mul ((η.mul η).mul η))))
      ((((η.mul η).mul η).mul η).mul ((((((r.mul r).sub (d.mul d)).mul ((r.mul r).sub (d.mul
          d))).sub (((r.mul d).add (d.mul r)).mul ((r.mul d).add (d.mul r)))).mul d').add
          (((((r.mul r).sub (d.mul d)).mul ((r.mul d).add (d.mul r))).add (((r.mul d).add (d.mul
          r)).mul ((r.mul r).sub (d.mul d)))).mul r'))) :=
  eqv_of_certificate (add_congr (mul_congr (equivalent_refl (((one.sub (η.mul r)).add ((η.mul η).mul
      ((r.mul r).sub (d.mul d)))).sub (((η.mul η).mul η).mul ((((r.mul r).sub (d.mul d)).mul r).sub
      (((r.mul d).add (d.mul r)).mul d))))) im) (mul_congr (equivalent_refl (((η.mul d).neg.add
      ((η.mul η).mul ((r.mul d).add (d.mul r)))).sub (((η.mul η).mul η).mul
      ((((r.mul r).sub (d.mul d)).mul d).add (((r.mul d).add (d.mul r)).mul r))))) re)) (prove
      rationalRing rationalRingLaws (.cons d' (.cons d (.cons r (.cons η (.cons r' (Variables.nil
      rationalRing)))))) (.add (.sub e0 (.add (.add (.add e1 (.mul (.neg (.add (.mul e2 e1) (.mul e1
      e2))) e3)) (.mul (.add (.mul (.sub (.mul e2 e2) (.mul e1 e1)) e1) (.mul (.add (.mul e2 e1)
      (.mul e1 e2)) e2)) (.mul e3 e3))) (.mul (.neg (.add (.mul (.sub (.mul e2 e2) (.mul e1 e1))
      (.add (.mul e2 e1) (.mul e1 e2))) (.mul (.add (.mul e2 e1) (.mul e1 e2)) (.sub (.mul e2 e2)
      (.mul e1 e1))))) (.mul (.mul e3 e3) e3)))) (.add (.mul (.sub (.add (.sub .one (.mul e3 e2))
      (.mul (.mul e3 e3) (.sub (.mul e2 e2) (.mul e1 e1)))) (.mul (.mul (.mul e3 e3) e3)
      (.sub (.mul (.sub (.mul e2 e2) (.mul e1 e1)) e2) (.mul (.add (.mul e2 e1) (.mul e1 e2)) e1))))
      .zero) (.mul (.sub (.add (.neg (.mul e3 e1)) (.mul (.mul e3 e3) (.add (.mul e2 e1) (.mul e1
      e2)))) (.mul (.mul (.mul e3 e3) e3) (.add (.mul (.sub (.mul e2 e2) (.mul e1 e1)) e1)
      (.mul (.add (.mul e2 e1) (.mul e1 e2)) e2)))) .zero))) (.add (.mul (.mul (.mul (.mul e3 e3)
      e3) e3) (.add (.mul (.sub (.mul (.sub (.mul e2 e2) (.mul e1 e1)) (.sub (.mul e2 e2) (.mul e1
      e1))) (.mul (.add (.mul e2 e1) (.mul e1 e2)) (.add (.mul e2 e1) (.mul e1 e2)))) e0)
      (.mul (.add (.mul (.sub (.mul e2 e2) (.mul e1 e1)) (.add (.mul e2 e1) (.mul e1 e2)))
      (.mul (.add (.mul e2 e1) (.mul e1 e2)) (.sub (.mul e2 e2) (.mul e1 e1)))) e4)))
      (.add (.mul (.sub (.add (.sub .one (.mul e3 e2)) (.mul (.mul e3 e3) (.sub (.mul e2 e2)
      (.mul e1 e1)))) (.mul (.mul (.mul e3 e3) e3) (.sub (.mul (.sub (.mul e2 e2) (.mul e1 e1)) e2)
      (.mul (.add (.mul e2 e1) (.mul e1 e2)) e1)))) (.add (.sub e0 e1) (.mul e3 (.add (.mul e2 e0)
      (.mul e1 e4))))) (.mul (.sub (.add (.neg (.mul e3 e1)) (.mul (.mul e3 e3) (.add (.mul e2 e1)
      (.mul e1 e2)))) (.mul (.mul (.mul e3 e3) e3) (.add (.mul (.sub (.mul e2 e2) (.mul e1 e1)) e1)
      (.mul (.add (.mul e2 e1) (.mul e1 e2)) e2)))) (.add (.sub e4 e2) (.mul e3 (.sub (.mul e2 e4)
      (.mul e1 e0))))))) rfl)

/-- **Taylor bound.** For all rational `s` and `η` the value of `1 / (1 + t²)` at `t = s + c η`
differs from its Taylor polynomial of third order in `η` by at most `c⁴ η⁴`. -/
theorem peak_taylor {s t c η : FiniteRatio} (h : Equivalent t (s.add (c.mul η))) :
    TaylorAhead η ((((c.mul c).mul c).mul c).mul (((η.mul η).mul η).mul η)) (peak s)
        ((peakFirst s).mul c) ((peakSecond s).mul (c.mul c))
      ((peakThird s).mul ((c.mul c).mul c)) (peak t) :=
  let d := peak s
  let r := peakTail s
  let d' := peak t
  let r' := peakTail t
  let e := (c.mul η)
  have step : Equivalent e (t.sub s) := eqv_of_certificate (equivalent_symm h) (prove rationalRing
      rationalRingLaws (.cons c (.cons η (.cons t (.cons s (Variables.nil rationalRing)))))
      (.add (.mul e0 e1) e2) (.add (.sub e2 e3) (.add e3 (.mul e0 e1))) rfl)
  have re : Equivalent ((r'.sub r).add (e.mul ((r.mul r').sub (d.mul d')))) zero :=
    eqv_of_certificate (add_congr (mul_congr step (equivalent_refl ((d.mul d').mul ((s.mul t).sub
        one)))) (add_congr (mul_congr (equivalent_refl (t.mul d')) (equivalent_symm (peak_mul s)))
        (mul_congr (equivalent_refl (s.mul d)) (peak_mul t)))) (prove rationalRing rationalRingLaws
        (.cons t (.cons d' (.cons s (.cons d (.cons e (Variables.nil rationalRing))))))
        (.add (.add (.sub (.mul e0 e1) (.mul e2 e3)) (.mul e4 (.sub (.mul (.mul e2 e3) (.mul e0 e1))
        (.mul e3 e1)))) (.add (.mul (.sub e0 e2) (.mul (.mul e3 e1) (.sub (.mul e2 e0) .one)))
        (.add (.mul (.mul e0 e1) (.mul e3 (.add .one (.mul e2 e2)))) (.mul (.mul e2 e3) .one))))
        (.add .zero (.add (.mul e4 (.mul (.mul e3 e1) (.sub (.mul e2 e0) .one)))
        (.add (.mul (.mul e0 e1) .one) (.mul (.mul e2 e3) (.mul e1 (.add .one (.mul e0 e0)))))))
        rfl)
  have im : Equivalent ((d'.sub d).add (e.mul ((r.mul d').add (d.mul r')))) zero :=
    eqv_of_certificate (add_congr (mul_congr step (equivalent_refl ((d.mul d').mul (s.add t))))
        (add_congr (mul_congr (equivalent_refl d') (equivalent_symm (peak_mul s))) (mul_congr
        (equivalent_refl d) (peak_mul t)))) (prove rationalRing rationalRingLaws (.cons d' (.cons d
        (.cons e (.cons s (.cons t (Variables.nil rationalRing)))))) (.add (.add (.sub e0 e1)
        (.mul e2 (.add (.mul (.mul e3 e1) e0) (.mul e1 (.mul e4 e0))))) (.add (.mul (.sub e4 e3)
        (.mul (.mul e1 e0) (.add e3 e4))) (.add (.mul e0 (.mul e1 (.add .one (.mul e3 e3))))
        (.mul e1 .one)))) (.add .zero (.add (.mul e2 (.mul (.mul e1 e0) (.add e3 e4)))
        (.add (.mul e0 .one) (.mul e1 (.mul e0 (.add .one (.mul e4 e4))))))) rfl)
  have square := disk_mul (peak_disk s) (peak_disk s)
  have fourth : Le (((e.mul e).mul e).mul e).abs (((e.mul e).mul e).mul e) := le_of_equivalent
      (FiniteRatio.abs_of_nonneg
    (le_trans (square_nonneg (e.mul e)) (le_of_equivalent (prove rationalRing rationalRingLaws
        (.cons e (Variables.nil rationalRing)) (.mul (.mul e0 e0) (.mul e0 e0)) (.mul (.mul (.mul e0
        e0) e0) e0) rfl))))
  abs_le_congr (equivalent_trans (equivalent_symm (reciprocal_expansion re im))
      (prove rationalRing rationalRingLaws (.cons d' (.cons d (.cons (peakFirst s) (.cons c (.cons η
          (.cons (peakSecond s) (.cons (peakThird s) (Variables.nil rationalRing)))))))) (.sub e0
          (.add (.add (.add e1 (.mul e2 (.mul e3 e4))) (.mul e5 (.mul (.mul e3 e4) (.mul e3 e4))))
          (.mul e6 (.mul (.mul (.mul e3 e4) (.mul e3 e4)) (.mul e3 e4))))) (.sub e0
          (.add (.add (.add e1 (.mul (.mul e2 e3) e4)) (.mul (.mul e5 (.mul e3 e3)) (.mul e4 e4)))
          (.mul (.mul e6 (.mul (.mul e3 e3) e3)) (.mul (.mul e4 e4) e4)))) rfl))
    (le_trans (abs_mul_le_mul fourth
        (abs_le_one_of_disk (disk_mul (disk_mul square square) (peak_disk t))))
      (le_of_equivalent (prove rationalRing rationalRingLaws (.cons c (.cons η (Variables.nil
          rationalRing))) (.mul (.mul (.mul (.mul (.mul e0 e1) (.mul e0 e1)) (.mul e0 e1)) (.mul e0
          e1)) .one) (.mul (.mul (.mul (.mul e0 e0) e0) e0) (.mul (.mul (.mul e1 e1) e1) e1)) rfl)))

end Omega.GridScheme
