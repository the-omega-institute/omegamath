/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.GridScheme.Exact.Peak
public import OmegaMath.Calculus.GridScheme.Exact.Rational

/-!
Omega original.

A moving solution of a semilinear wave equation. For all rational `a` and `b` the function
`v(t, x) = 1 / (1 + (a x - b t)²)` solves `v_tt = v_xx + (a² - b²) (8 v³ - 6 v²)` and moves with the
speed `b / a`. For `a = 5/4` and `b = 3/4` the equation is `v_tt = v_xx + 8 v³ - 6 v²` and the speed
is `3/5`. The scheme stays within an explicit multiple of `h²` of this solution on the whole line:
for all steps if the nonlinear term is computed from the value cut off at zero and one, and for all
steps with a bound below a chosen number if it is computed from the value itself.
-/

noncomputable section

@[expose] public section

namespace Omega.GridScheme

open Omega.Polynomial (Variables prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one ofNat ofInt)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans add_congr mul_congr)
open FiniteRatio (le_refl le_trans le_congr add_le_add le_of_equivalent ge_of_equivalent)
open FiniteRatio (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)
open RatioInterval.Sequence (RealNumber)
open RatioInterval.Sequence.RealNumber (Near near_ofRatio near_ofRatio_iff)

/-! ### The samples -/

/-- The argument `a x - b t` at the grid point with `x = i h` and `t = n h`. -/
def phase (a b h : FiniteRatio) (n : Nat) (i : Int) : FiniteRatio :=
  ((a.mul ((ofInt i).mul h)).sub (b.mul ((ofNat n).mul h)))

/-- The value `1 / (1 + (a x - b t)²)` at the grid point with `x = i h` and `t = n h`. -/
def movingPeak (a b h : FiniteRatio) (n : Nat) (i : Int) : FiniteRatio := peak (phase a b h n i)

/-- The nonlinear term `l (8 u³ - 6 u²)`. -/
def peakForce (l u : FiniteRatio) : FiniteRatio := (l.mul
    (((((((((one.add one).add one).add one).add one).add one).add one).add one).mul ((u.mul u).mul
    u)).sub ((((((one.add one).add one).add one).add one).add one).mul (u.mul u))))

/-- The Taylor coefficients of `1 / (1 + s²)` in a variable on which `s` depends with the factor
`c`. -/
def peakCoefficient (c s : FiniteRatio) (k : Nat) : FiniteRatio :=
  Nat.casesOn (motive := fun _ => FiniteRatio) k (peak s) (fun k =>
    Nat.casesOn (motive := fun _ => FiniteRatio) k ((peakFirst s).mul c) (fun k =>
      Nat.casesOn (motive := fun _ => FiniteRatio) k ((peakSecond s).mul (c.mul c))
        (fun _ => ((peakThird s).mul ((c.mul c).mul c)))))

/-- **Samples of the moving solution.** On every grid the values of `1 / (1 + (a x - b t)²)` are
samples of a solution of `v_tt = v_xx + (a² - b²) (8 v³ - 6 v²)` with the Taylor constants `b⁴` in
time and `a⁴` in place, and they satisfy the equation exactly. -/
theorem movingPeak_samples (a b h T : FiniteRatio) :
    WaveSamples h T (((b.mul b).mul b).mul b) (((a.mul a).mul a).mul a) zero (fun _ _ => peakForce
        ((a.mul a).sub (b.mul b))) (movingPeak a b h)
      (fun n i => peakCoefficient b.neg (phase a b h n i))
      (fun n i => peakCoefficient a (phase a b h n i)) :=
  have next (n : Nat) (i : Int) :
      Equivalent (phase a b h n.succ i) ((phase a b h n i).add (b.neg.mul h)) :=
    let x := ofInt i
    (eqv_of_certificate (equivalent_symm (mul_congr (ofNat_succ n) (equivalent_refl (b.mul h))))
        (prove rationalRing rationalRingLaws (.cons a (.cons x (.cons h (.cons b (.cons (ofNat
        n.succ) (.cons (ofNat n) (Variables.nil rationalRing))))))) (.add (.sub (.mul e0 (.mul e1
        e2)) (.mul e3 (.mul e4 e2))) (.mul e4 (.mul e3 e2))) (.add (.add (.sub (.mul e0 (.mul e1
        e2)) (.mul e3 (.mul e5 e2))) (.mul (.neg e3) e2)) (.mul (.add e5 .one) (.mul e3 e2))) rfl))
  have previous (n : Nat) (i : Int) :
      Equivalent (phase a b h n i) ((phase a b h n.succ i).add (b.neg.mul h.neg)) :=
    eqv_of_certificate (equivalent_symm (next n i)) (prove rationalRing rationalRingLaws (.cons
        (phase a b h n i) (.cons (phase a b h n.succ i) (.cons b (.cons h (Variables.nil
        rationalRing))))) (.add e0 e1) (.add (.add e1 (.mul (.neg e2) (.neg e3))) (.add e0
        (.mul (.neg e2) e3))) rfl)
  have right (n : Nat) (i : Int) :
      Equivalent (phase a b h n (i.add Int.one)) ((phase a b h n i).add (a.mul h)) :=
    let x := ofInt i
    let y := ofInt (i.add Int.one)
    let t := ofNat n
    (eqv_of_certificate (mul_congr (ofInt_succ i) (equivalent_refl (a.mul h))) (prove rationalRing
        rationalRingLaws (.cons a (.cons y (.cons h (.cons b (.cons t (.cons x (Variables.nil
        rationalRing))))))) (.add (.sub (.mul e0 (.mul e1 e2)) (.mul e3 (.mul e4 e2)))
        (.mul (.add e5 .one) (.mul e0 e2))) (.add (.add (.sub (.mul e0 (.mul e5 e2)) (.mul e3
        (.mul e4 e2))) (.mul e0 e2)) (.mul e1 (.mul e0 e2))) rfl))
  have left (n : Nat) (i : Int) :
      Equivalent (phase a b h n (i.sub Int.one)) ((phase a b h n i).add (a.mul h.neg)) :=
    let x := ofInt i
    let y := ofInt (i.sub Int.one)
    let t := ofNat n
    (eqv_of_certificate (mul_congr (ofInt_pred i) (equivalent_refl (a.mul h))) (prove rationalRing
        rationalRingLaws (.cons a (.cons y (.cons h (.cons b (.cons t (.cons x (Variables.nil
        rationalRing))))))) (.add (.sub (.mul e0 (.mul e1 e2)) (.mul e3 (.mul e4 e2)))
        (.mul (.sub e5 .one) (.mul e0 e2))) (.add (.add (.sub (.mul e0 (.mul e5 e2)) (.mul e3
        (.mul e4 e2))) (.mul e0 (.neg e2))) (.mul e1 (.mul e0 e2))) rfl))
  { later := fun n _ i => le_trans (peak_taylor (next n i))
      (le_of_equivalent (prove rationalRing rationalRingLaws (.cons b (.cons h (Variables.nil
          rationalRing))) (.mul (.mul (.mul (.mul (.neg e0) (.neg e0)) (.neg e0)) (.neg e0))
          (.mul (.mul (.mul e1 e1) e1) e1)) (.mul (.mul (.mul (.mul e0 e0) e0) e0)
          (.mul (.mul (.mul e1 e1) e1) e1)) rfl))
    earlier := fun n _ i => le_trans (peak_taylor (previous n i))
      (le_of_equivalent (prove rationalRing rationalRingLaws (.cons b (.cons h (Variables.nil
          rationalRing))) (.mul (.mul (.mul (.mul (.neg e0) (.neg e0)) (.neg e0)) (.neg e0))
          (.mul (.mul (.mul (.neg e1) (.neg e1)) (.neg e1)) (.neg e1)))
          (.mul (.mul (.mul (.mul e0 e0) e0) e0) (.mul (.mul (.mul e1 e1) e1) e1)) rfl))
    place := fun n _ i => And.intro (peak_taylor (right n i))
      (le_trans (peak_taylor (left n i)) (le_of_equivalent (prove rationalRing rationalRingLaws
          (.cons a (.cons h (Variables.nil rationalRing))) (.mul (.mul (.mul (.mul e0 e0) e0) e0)
          (.mul (.mul (.mul (.neg e1) (.neg e1)) (.neg e1)) (.neg e1)))
          (.mul (.mul (.mul (.mul e0 e0) e0) e0) (.mul (.mul (.mul e1 e1) e1) e1)) rfl)))
    equation := fun n _ i =>
      let s := phase a b h n i
      let d := peak s
      let c := peakSecond s
      abs_le_congr
        ((eqv_of_certificate (mul_congr (equivalent_refl ((a.mul a).sub (b.mul b))) (peakSecond_eq
            s)) (prove rationalRing rationalRingLaws (.cons a (.cons b (.cons d (.cons c
            (Variables.nil rationalRing))))) (.add .zero (.mul (.sub (.mul e0 e0) (.mul e1 e1))
            (.sub (.mul (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one) (.mul e2
            e2)) (.mul (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one)
            .one) .one) (.mul (.mul e2 e2) e2))))) (.add (.sub (.add (.mul e3 (.mul (.neg e1)
            (.neg e1))) (.mul e3 (.mul (.neg e1) (.neg e1)))) (.add (.add (.mul e3 (.mul e0 e0))
            (.mul e3 (.mul e0 e0))) (.mul (.sub (.mul e0 e0) (.mul e1 e1))
            (.sub (.mul (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one)
            .one) .one) (.mul (.mul e2 e2) e2)) (.mul (.add (.add (.add (.add (.add .one .one) .one)
            .one) .one) .one) (.mul e2 e2)))))) (.mul (.sub (.mul e0 e0) (.mul e1 e1)) (.add e3
            e3))) rfl)))
        (le_of_equivalent (equivalent_trans (FiniteRatio.abs_of_nonneg (le_refl zero))
          (prove rationalRing rationalRingLaws (.cons h (Variables.nil rationalRing)) .zero
              (.mul .zero (.mul e0 e0)) rfl))) }

/-- The third coefficient in time is at most `|b|³`. -/
theorem movingPeak_third (b s : FiniteRatio) :
    Le (peakCoefficient b.neg s Nat.one.succ.succ).abs ((b.abs.mul b.abs).mul b.abs) :=
  have hb : Le b.neg.abs b.abs := abs_neg_le (le_refl b.abs)
  le_trans (abs_mul_le_mul (peakThird_le s) (abs_mul_le_mul (abs_mul_le_mul hb hb) hb))
    (le_of_equivalent (prove rationalRing rationalRingLaws (.cons b.abs (Variables.nil
        rationalRing)) (.mul .one (.mul (.mul e0 e0) e0)) (.mul (.mul e0 e0) e0) rfl))

/-! ### The Lipschitz constant of the nonlinear term -/

/-- **The nonlinear term near the unit interval.** If `0 ≤ v ≤ 1` and `|x - v| ≤ r`, the terms at
`x` and `v` differ by at most `|l| (12 + 18 r + 8 r²) |x - v|`. -/
theorem peakForce_near {l x v r : FiniteRatio} (h₀ : Le zero v) (h₁ : Le v one)
    (near : Le (x.sub v).abs r) :
    Le ((peakForce l x).sub (peakForce l v)).abs
      ((l.abs.mul (((((((((((((one.add one).add one).add one).add one).add one).add one).add
          one).add one).add one).add one).add one).add
          ((((((((((((((((((one.add one).add one).add one).add one).add one).add one).add one).add
          one).add one).add one).add one).add one).add one).add one).add one).add one).add one).mul
          r)).add ((((((((one.add one).add one).add one).add one).add one).add one).add one).mul
          (r.mul r)))).mul (x.sub v).abs) :=
  let d := (x.sub v)
  have room : Le zero (one.sub v) := FiniteRatio.sub_nonneg_iff.mpr h₁
  have zeroFour : Le zero (((one.add one).add one).add one) := ofNat_nonneg Nat.one.succ.succ.succ
  have zeroSix : Le zero (((((one.add one).add one).add one).add one).add one) := ofNat_nonneg
      Nat.one.succ.succ.succ.succ.succ
  have zeroEight : Le zero (((((((one.add one).add one).add one).add one).add one).add one).add one)
      := ofNat_nonneg Nat.one.succ.succ.succ.succ.succ.succ.succ
  have size : Le (((((((((((((((((((((((((((one.add one).add one).add one).add one).add one).add
      one).add one).add one).add one).add one).add one).add one).add one).add one).add one).add
      one).add one).add one).add one).add one).add one).add one).add one).mul (v.mul v)).sub
      ((((((((((((one.add one).add one).add one).add one).add one).add one).add one).add one).add
      one).add one).add one).mul v)).add (((((((one.add one).add one).add one).add one).add one).mul
      (((((one.add one).add one).add one).mul v).sub one)).mul d)).add
      ((((((((one.add one).add one).add one).add one).add one).add one).add one).mul (d.mul d))).abs
      (((((((((((((one.add one).add one).add one).add one).add one).add one).add one).add one).add
          one).add one).add one).add
          ((((((((((((((((((one.add one).add one).add one).add one).add one).add one).add one).add
          one).add one).add one).add one).add one).add one).add one).add one).add one).add one).mul
          r)).add ((((((((one.add one).add one).add one).add one).add one).add one).add one).mul
          (r.mul r))) :=
    have product : Le ((((((one.add one).add one).add one).mul v).sub one).mul d).abs
        (((one.add one).add one).mul r) := abs_mul_le_mul
      (abs_le (le_of_certificate (mul_le_mul_of_nonneg_left zeroFour h₁) (prove rationalRing
          rationalRingLaws (.cons v (Variables.nil rationalRing))
          (.add (.sub (.mul (.add (.add (.add .one .one) .one) .one) e0) .one)
          (.mul (.add (.add (.add .one .one) .one) .one) .one)) (.add (.add (.add .one .one) .one)
          (.mul (.add (.add (.add .one .one) .one) .one) e0)) rfl))
        (le_of_certificate (add_le_add (mul_nonneg zeroFour h₀) (ofNat_nonneg Nat.one.succ)) (prove
            rationalRing rationalRingLaws (.cons v (Variables.nil rationalRing))
            (.add (.neg (.sub (.mul (.add (.add (.add .one .one) .one) .one) e0) .one))
            (.add (.mul (.add (.add (.add .one .one) .one) .one) e0) (.add .one .one)))
            (.add (.add (.add .one .one) .one) (.add .zero .zero)) rfl))) near
    have slope : Le (((one.add one).mul (v.mul v)).sub v).abs one := abs_le
      (le_of_certificate (add_le_add (mul_nonneg h₀ room) (add_le_add (mul_nonneg h₀ room) h₁))
          (prove rationalRing rationalRingLaws (.cons v (Variables.nil rationalRing))
          (.add (.sub (.mul (.add .one .one) (.mul e0 e0)) e0) (.add (.mul e0 (.sub .one e0))
          (.add (.mul e0 (.sub .one e0)) .one))) (.add .one (.add .zero (.add .zero e0))) rfl))
      (le_of_certificate (add_le_add (square_nonneg v) (add_le_add (square_nonneg v) h₁)) (prove
          rationalRing rationalRingLaws (.cons v (Variables.nil rationalRing))
          (.add (.neg (.sub (.mul (.add .one .one) (.mul e0 e0)) e0)) (.add (.mul e0 e0)
          (.add (.mul e0 e0) .one))) (.add .one (.add .zero (.add .zero e0))) rfl))
    have twelve : Le zero (((((((((((one.add one).add one).add one).add one).add one).add one).add
        one).add one).add one).add one).add one) :=
      ofNat_nonneg Nat.one.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
    have last : Le (d.mul d).abs (r.mul r) := abs_mul_le_mul near near
    abs_le_congr
      (prove rationalRing rationalRingLaws (.cons v (.cons d (Variables.nil rationalRing)))
          (.add (.add (.mul (.add (.add
          (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one)
          .one) .one) .one) .one) .one) .one) (.sub (.mul (.add .one .one) (.mul e0 e0)) e0))
          (.mul (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one)
          (.mul (.sub (.mul (.add (.add (.add .one .one) .one) .one) e0) .one) e1)))
          (.mul (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one) .one)
          .one) (.mul e1 e1))) (.add
          (.add (.sub (.mul (.add (.add
          (.add (.add (.add (.add (.add
          (.add (.add (.add (.add (.add
          (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one)
          .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one)
          .one) .one) .one) .one) .one) (.mul e0 e0))
          (.mul (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one)
          .one) .one) .one) .one) .one) .one) .one) .one) .one) e0))
          (.mul (.mul (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one)
          (.sub (.mul (.add (.add (.add .one .one) .one) .one) e0) .one)) e1))
          (.mul (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one) .one)
          .one) (.mul e1 e1))) rfl)
      (le_trans (abs_add_le (abs_add_le (abs_mul_le twelve slope) (abs_mul_le zeroSix product))
          (abs_mul_le zeroEight last))
        (le_of_equivalent (prove rationalRing rationalRingLaws (.cons r (Variables.nil
            rationalRing)) (.add (.add
            (.mul (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one)
            .one) .one) .one) .one) .one) .one) .one) .one) .one) .one)
            (.mul (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one)
            (.mul (.add (.add .one .one) .one) e0)))
            (.mul (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one) .one)
            .one) (.mul e0 e0))) (.add
            (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one)
            .one) .one) .one) .one) .one) .one) .one) .one) .one)
            (.mul (.add (.add (.add (.add
            (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one)
            .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one)
            .one) .one) e0)) (.mul (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one)
            .one) .one) .one) .one) (.mul e0 e0))) rfl)))
  abs_le_congr
    (prove rationalRing rationalRingLaws (.cons l (.cons v (.cons x (Variables.nil rationalRing))))
        (.mul (.mul e0 (.add (.add
        (.sub (.mul (.add (.add (.add
        (.add (.add (.add (.add (.add
        (.add (.add (.add (.add (.add
        (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one)
        .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one)
        .one) .one) .one) .one) (.mul e1 e1))
        (.mul (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one)
        .one) .one) .one) .one) .one) .one) .one) .one) .one) e1))
        (.mul (.mul (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one)
        (.sub (.mul (.add (.add (.add .one .one) .one) .one) e1) .one)) (.sub e2 e1)))
        (.mul (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one) .one)
        .one) (.mul (.sub e2 e1) (.sub e2 e1))))) (.sub e2 e1)) (.sub (.mul e0
        (.sub (.mul (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one)
        .one) .one) (.mul (.mul e2 e2) e2)) (.mul (.add (.add (.add (.add (.add .one .one) .one)
        .one) .one) .one) (.mul e2 e2)))) (.mul e0
        (.sub (.mul (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one)
        .one) .one) (.mul (.mul e1 e1) e1)) (.mul (.add (.add (.add (.add (.add .one .one) .one)
        .one) .one) .one) (.mul e1 e1))))) rfl)
    (abs_mul_le_mul (abs_mul_le_mul (le_refl l.abs) size) (le_refl d.abs))

/-- The value cut off at zero and one. -/
def unitClamp (x : FiniteRatio) : FiniteRatio := FiniteRatio.min (FiniteRatio.max x zero) one

/-- The cut off value lies between zero and one. -/
theorem unitClamp_bounds (x : FiniteRatio) : And (Le zero (unitClamp x)) (Le (unitClamp x) one) :=
  And.intro (FiniteRatio.le_min (FiniteRatio.le_max_right x zero) FiniteRatio.zero_le_one)
    (FiniteRatio.min_le_right _ one)

/-- The cut off value is not farther from a number in the unit interval than the value itself. -/
theorem unitClamp_near {v : FiniteRatio} (h₀ : Le zero v) (h₁ : Le v one) (x : FiniteRatio) :
    Le ((unitClamp x).sub v).abs (x.sub v).abs :=
  let y := unitClamp x
  let c := (x.sub v).abs
  have hc : Le zero c := FiniteRatio.abs_nonneg _
  have up : Le (x.sub v) c := FiniteRatio.le_abs_self _
  have down : Le (x.sub v).neg c := FiniteRatio.neg_le_abs _
  have above : Le y (v.add c) := le_trans (FiniteRatio.min_le_left _ one) (FiniteRatio.max_le
    (le_of_certificate up (prove rationalRing rationalRingLaws (.cons x (.cons c (.cons v
        (Variables.nil rationalRing)))) (.add e0 e1) (.add (.add e2 e1) (.sub e0 e2)) rfl))
        (add_nonneg h₀ hc))
  have below : Le (v.sub c) y := FiniteRatio.le_min
    (le_trans (le_of_certificate down (prove rationalRing rationalRingLaws (.cons v (.cons c (.cons
        x (Variables.nil rationalRing)))) (.add (.sub e0 e1) e1) (.add e2 (.neg (.sub e2 e0))) rfl))
        (FiniteRatio.le_max_left x zero))
    (le_of_certificate (add_le_add h₁ hc) (prove rationalRing rationalRingLaws (.cons v (.cons c
        (Variables.nil rationalRing))) (.add (.sub e0 e1) (.add .one e1)) (.add .one (.add e0
        .zero)) rfl))
  abs_le (le_of_certificate above (prove rationalRing rationalRingLaws (.cons y (.cons v (.cons c
      (Variables.nil rationalRing)))) (.add (.sub e0 e1) (.add e1 e2)) (.add e2 e0) rfl))
      (le_of_certificate below (prove rationalRing rationalRingLaws (.cons y (.cons v (.cons c
      (Variables.nil rationalRing)))) (.add (.neg (.sub e0 e1)) e0) (.add e2 (.sub e1 e2)) rfl))

/-- **The nonlinear term of the cut off value.** The function `l (8 x³ - 6 x²)` of the cut off value
has the Lipschitz constant `12 |l|` with respect to the numbers of the unit interval. -/
theorem peakForce_clamp {l v : FiniteRatio} (h₀ : Le zero v) (h₁ : Le v one) (x : FiniteRatio) :
    Le ((peakForce l (unitClamp x)).sub (peakForce l v)).abs
        ((l.abs.mul (((((((((((one.add one).add one).add one).add one).add one).add one).add
        one).add one).add one).add one).add one)).mul (x.sub v).abs) :=
  let y := unitClamp x
  have hy := unitClamp_bounds x
  have square {z : FiniteRatio} (hz : And (Le zero z) (Le z one)) : Le zero (z.mul (one.sub z)) :=
    mul_nonneg hz.left (FiniteRatio.sub_nonneg_iff.mpr hz.right)
  have twelve {c : FiniteRatio} (hc : Le zero c) : Le zero
      ((((((((((((one.add one).add one).add one).add one).add one).add one).add one).add one).add
      one).add one).add one).mul c) :=
    mul_nonneg (ofNat_nonneg Nat.one.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ) hc
  have four {c : FiniteRatio} (hc : Le zero c) : Le zero ((((one.add one).add one).add one).mul c)
      :=
    mul_nonneg (ofNat_nonneg Nat.one.succ.succ.succ) hc
  have six {a b : FiniteRatio} (g : Le a b) : Le ((((((one.add one).add one).add one).add one).add
      one).mul a) ((((((one.add one).add one).add one).add one).add one).mul b) :=
    mul_le_mul_of_nonneg_left (ofNat_nonneg Nat.one.succ.succ.succ.succ.succ) g
  have size : Le (((((((((one.add one).add one).add one).add one).add one).add one).add one).mul
      (((y.mul y).add (y.mul v)).add (v.mul v))).sub ((((((one.add one).add one).add one).add
      one).add one).mul (y.add v))).abs (((((((((((one.add one).add one).add one).add one).add
      one).add one).add one).add one).add one).add one).add one) := abs_le
    (le_of_certificate (add_le_add (twelve (square hy)) (add_le_add (twelve (square (And.intro h₀
        h₁))) (add_le_add (four (square_nonneg (y.sub v))) (add_le_add (six hy.right) (six h₁)))))
        (prove rationalRing rationalRingLaws (.cons y (.cons v (Variables.nil rationalRing)))
        (.add (.sub (.mul (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one)
        .one) .one) .one) (.add (.add (.mul e0 e0) (.mul e0 e1)) (.mul e1 e1)))
        (.mul (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one) (.add e0 e1)))
        (.add (.mul (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one)
        .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) (.mul e0 (.sub .one e0)))
        (.add (.mul (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one)
        .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) (.mul e1 (.sub .one e1)))
        (.add (.mul (.add (.add (.add .one .one) .one) .one) (.mul (.sub e0 e1) (.sub e0 e1)))
        (.add (.mul (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one) .one)
        (.mul (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one) .one))))))
        (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one)
        .one) .one) .one) .one) .one) .one) .one) .one) .one) (.add .zero (.add .zero (.add .zero
        (.add (.mul (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one) e0)
        (.mul (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one) e1)))))) rfl))
    (le_of_certificate (add_le_add (four (square_nonneg (y.add v))) (add_le_add (four (square_nonneg
        y)) (add_le_add (four (square_nonneg v)) (add_le_add (six hy.right) (six h₁))))) (prove
        rationalRing rationalRingLaws (.cons y (.cons v (Variables.nil rationalRing)))
        (.add (.neg (.sub (.mul (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one)
        .one) .one) .one) .one) (.add (.add (.mul e0 e0) (.mul e0 e1)) (.mul e1 e1)))
        (.mul (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one) (.add e0 e1))))
        (.add (.mul (.add (.add (.add .one .one) .one) .one) (.mul (.add e0 e1) (.add e0 e1)))
        (.add (.mul (.add (.add (.add .one .one) .one) .one) (.mul e0 e0))
        (.add (.mul (.add (.add (.add .one .one) .one) .one) (.mul e1 e1))
        (.add (.mul (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one) .one)
        (.mul (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one) .one))))))
        (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one)
        .one) .one) .one) .one) .one) .one) .one) .one) .one) (.add .zero (.add .zero (.add .zero
        (.add (.mul (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one) e0)
        (.mul (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one) e1)))))) rfl))
  abs_le_congr
    (prove rationalRing rationalRingLaws (.cons l (.cons y (.cons v (Variables.nil rationalRing))))
        (.mul (.mul e0 (.sub (.mul (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one)
        .one) .one) .one) .one) (.add (.add (.mul e1 e1) (.mul e1 e2)) (.mul e2 e2)))
        (.mul (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one) (.add e1 e2))))
        (.sub e1 e2)) (.sub (.mul e0
        (.sub (.mul (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one)
        .one) .one) (.mul (.mul e1 e1) e1)) (.mul (.add (.add (.add (.add (.add .one .one) .one)
        .one) .one) .one) (.mul e1 e1)))) (.mul e0
        (.sub (.mul (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one)
        .one) .one) (.mul (.mul e2 e2) e2)) (.mul (.add (.add (.add (.add (.add .one .one) .one)
        .one) .one) .one) (.mul e2 e2))))) rfl)
    (abs_mul_le_mul (abs_mul_le_mul (le_refl l.abs) size) (unitClamp_near h₀ h₁ x))

end Omega.GridScheme
