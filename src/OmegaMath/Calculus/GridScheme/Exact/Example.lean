/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.GridScheme.Exact.MovingPeakError

/-!
Omega original.

A worked example for the semilinear wave equation. The function
`v(t, x) = 1 / (1 + ((5 x - 3 t) / 4)²)` solves `v_tt = v_xx + 8 v³ - 6 v²` and moves with the speed
`3/5`. The scheme in exact rational arithmetic stays within `6 C(T, 12) h²` of it on the whole line,
for all steps if the nonlinear term is computed from the value cut off at zero and one, and within
`6 C(T, 17) h²` for all steps for which this is below `1/4` if it is computed from the value itself.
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

variable {a b h T L W r : FiniteRatio}

/-- The number `1/4`. -/
def oneQuarter : FiniteRatio := ⟨Int.one, Nat.one.succ.succ⟩

/-! ### Equations with the nonlinear term `8 v³ - 6 v²` -/

/-- The computed numbers for the equation `v_tt = v_xx + 8 v³ - 6 v²` with the initial values and
velocities of `1 / (1 + (a x - b t)²)`. The function `c` is applied to the value before the
nonlinear term is computed. -/
def movingPeakScheme (a b : FiniteRatio) (c : FiniteRatio → FiniteRatio) (h : FiniteRatio) :
    Nat → Int → FiniteRatio :=
  schemeValues h (fun x => peakForce one (c x)) (movingPeak a b h Nat.zero)
    (fun i => ((peakFirst (phase a b h Nat.zero i)).mul b.neg))

/-- The error in exact arithmetic with exact initial data, for rational `a` and `b` with
`a² - b² = 1`. -/
theorem unit_error {c : FiniteRatio → FiniteRatio}
    (unit : Equivalent ((a.mul a).sub (b.mul b)) one) (weight : Le (movingPeakWeight a b) W)
    (hL : Le zero L) (hh : Lt zero h)
    (lipschitz : ∀ x v, Le zero v → Le v one → Le (x.sub v).abs r →
      Le ((peakForce one (c x)).sub (peakForce one v)).abs (L.mul (x.sub v).abs))
    (room : Lt ((semilinearConstant T L).mul (W.mul (h.mul h))) r) (n : Nat) (hn : Le ((ofNat n).mul
        h) T)
    (j : Int) :
    Le ((movingPeak a b h n j).sub (movingPeakScheme a b c h n j)).abs
      ((semilinearConstant T L).mul (W.mul (h.mul h))) :=
  have exact (x : FiniteRatio) : Le (x.sub x).abs zero :=
    abs_le (le_of_equivalent (prove rationalRing rationalRingLaws (.cons x (Variables.nil
        rationalRing)) (.sub e0 e0) .zero rfl)) (le_of_equivalent (prove rationalRing
        rationalRingLaws (.cons x (Variables.nil rationalRing)) (.neg (.sub e0 e0)) .zero rfl))
  have hT : Le zero T := le_trans (mul_nonneg (ofNat_nonneg n) hh.left) hn
  have bound : Le (semilinearBound T L h zero zero zero zero (movingPeakWeight a b))
      ((semilinearConstant T L).mul (W.mul (h.mul h))) :=
    let C := semilinearConstant T L
    let H := h.inv
    let A := movingPeakWeight a b
    (le_of_certificate (mul_le_mul_of_nonneg_left (semilinearConstant_nonneg hT hL)
        (mul_le_mul_of_nonneg_right (square_nonneg h) weight)) (prove rationalRing rationalRingLaws
        (.cons C (.cons H (.cons h (.cons L (.cons oneHalf (.cons A (.cons W (Variables.nil
        rationalRing)))))))) (.add (.mul e0 (.add (.add (.add (.add (.add .zero .zero) (.mul .zero
        e1)) (.mul (.mul e2 (.mul e3 .zero)) e4)) (.mul e5 (.mul e2 e2))) (.mul .zero (.mul e1
        e1)))) (.mul e0 (.mul e6 (.mul e2 e2)))) (.add (.mul e0 (.mul e6 (.mul e2 e2))) (.mul e0
        (.mul e5 (.mul e2 e2)))) rfl))
  have same (v : FiniteRatio) : Equivalent (peakForce one v) (peakForce ((a.mul a).sub (b.mul b)) v)
      :=
    mul_congr (equivalent_symm unit) (equivalent_refl _)
  le_trans (movingPeak_error (f := fun x => peakForce one (c x))
    (u := movingPeakScheme a b c h) hL hh
    (fun x v h₀ h₁ near => abs_le_congr (add_congr (equivalent_refl _)
      (FiniteRatio.neg_congr (same v))) (lipschitz x v h₀ h₁ near))
    (fun _ => exact _) (fun _ => exact _) (fun _ => exact _) (fun _ _ _ => exact _) (le_refl zero)
    (FiniteRatio.lt_of_le_of_lt bound room) n hn j) bound

/-- **All steps, with the value cut off.** Let `a² - b² = 1` and let the nonlinear term be computed
from the value cut off at zero and one. For all steps `h > 0` and all grid points with
`t = n h ≤ T` the computed number differs from `1 / (1 + (a x - b t)²)` by at most
`C(T, 12) (|b|³ + 2 b⁴ + 2 a⁴) h²`, and by at most `C(T, 12) W h²` for every larger number `W`. -/
theorem unit_error_clamped (unit : Equivalent ((a.mul a).sub (b.mul b)) one)
    (weight : Le (movingPeakWeight a b) W) (hh : Lt zero h) (n : Nat) (hn : Le ((ofNat n).mul h) T)
    (j : Int) : Le ((movingPeak a b h n j).sub (movingPeakScheme a b unitClamp h n j)).abs
      ((semilinearConstant T (((((((((((one.add one).add one).add one).add one).add one).add
          one).add one).add one).add one).add one).add one)).mul (W.mul (h.mul h))) :=
  have slope : Equivalent (one.abs.mul (((((((((((one.add one).add one).add one).add one).add
      one).add one).add one).add one).add one).add one).add one))
      (((((((((((one.add one).add one).add one).add one).add one).add one).add one).add one).add
      one).add one).add one) :=
    equivalent_trans (mul_congr (FiniteRatio.abs_of_nonneg FiniteRatio.zero_le_one)
      (equivalent_refl (((((((((((one.add one).add one).add one).add one).add one).add one).add
          one).add one).add one).add one).add one))) (prove rationalRing rationalRingLaws
          (Variables.nil rationalRing) (.mul .one
          (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one)
          .one) .one) .one) .one) .one) .one) .one) .one))
          (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one)
          .one) .one) .one) .one) .one) .one) .one) .one) rfl)
  have hL : Le zero (((((((((((one.add one).add one).add one).add one).add one).add one).add
      one).add one).add one).add one).add one) :=
    ofNat_nonneg Nat.one.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  unit_error unit weight hL hh
    (fun x v h₀ h₁ _ => le_trans (peakForce_clamp h₀ h₁ x)
      (le_of_equivalent (mul_congr slope (equivalent_refl (x.sub v).abs))))
    (FiniteRatio.lt_add_of_pos FiniteRatio.zero_lt_one _) n hn j

/-- The Lipschitz constant `12 + 18 r + 8 r²` at `r = 1/4` is `17`. -/
private theorem slope_at_quarter {q : FiniteRatio} (unit : Equivalent ((((one.add one).add one).add
    one).mul q) one) :
    Equivalent (((((((((((((one.add one).add one).add one).add one).add one).add one).add one).add
        one).add one).add one).add one).add
        ((((((((((((((((((one.add one).add one).add one).add one).add one).add one).add one).add
        one).add one).add one).add one).add one).add one).add one).add one).add one).add one).mul
        q)).add ((((((((one.add one).add one).add one).add one).add one).add one).add one).mul
        (q.mul q))) ((((((((((((((((one.add one).add one).add one).add one).add one).add one).add
        one).add one).add one).add one).add one).add one).add one).add one).add one).add one) :=
  eqv_of_certificate (add_congr (mul_congr (equivalent_refl ((one.add one).mul q)) unit) (mul_congr
      (equivalent_refl ((((one.add one).add one).add one).add one)) unit)) (prove rationalRing
      rationalRingLaws (.cons q (Variables.nil rationalRing))
      (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one)
      .one) .one) .one) .one) .one) .one) .one) .one) .one) .one)
      (.mul (.add (.add (.add (.add
      (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one)
      .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) e0))
      (.mul (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one) .one) .one)
      (.mul e0 e0))) (.add (.mul (.mul (.add .one .one) e0) .one) (.mul (.add (.add (.add (.add .one
      .one) .one) .one) .one) .one)))
      (.add (.add (.add (.add (.add
      (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one)
      .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one)
      (.add (.mul (.mul (.add .one .one) e0) (.mul (.add (.add (.add .one .one) .one) .one) e0))
      (.mul (.add (.add (.add (.add .one .one) .one) .one) .one) (.mul (.add (.add (.add .one .one)
      .one) .one) e0)))) rfl)

/-- **The nonlinear term of the value itself.** Let `a² - b² = 1` and let the nonlinear term
`8 u³ - 6 u²` be computed from the value `u` itself. For all steps `h > 0` with
`C(T, 17) W h² < 1/4` and all grid points with `t = n h ≤ T` the computed number differs from
`1 / (1 + (a x - b t)²)` by at most `C(T, 17) W h²`. -/
theorem unit_error_plain (unit : Equivalent ((a.mul a).sub (b.mul b)) one)
    (weight : Le (movingPeakWeight a b) W) (hh : Lt zero h)
    (room : Lt ((semilinearConstant T
        ((((((((((((((((one.add one).add one).add one).add one).add one).add one).add one).add
        one).add one).add one).add one).add one).add one).add one).add one).add one)).mul (W.mul
        (h.mul h))) oneQuarter) (n : Nat)
    (hn : Le ((ofNat n).mul h) T) (j : Int) :
    Le ((movingPeak a b h n j).sub (movingPeakScheme a b (fun x => x) h n j)).abs
      ((semilinearConstant T ((((((((((((((((one.add one).add one).add one).add one).add one).add
          one).add one).add one).add one).add one).add one).add one).add one).add one).add one).add
          one)).mul (W.mul (h.mul h))) :=
  have size : Equivalent (one).abs one := FiniteRatio.abs_of_nonneg FiniteRatio.zero_le_one
  have slope : Equivalent (one.abs.mul
      (((((((((((((one.add one).add one).add one).add one).add one).add one).add one).add one).add
      one).add one).add one).add
      ((((((((((((((((((one.add one).add one).add one).add one).add one).add one).add one).add
      one).add one).add one).add one).add one).add one).add one).add one).add one).add one).mul
      oneQuarter)).add ((((((((one.add one).add one).add one).add one).add one).add one).add
      one).mul (oneQuarter.mul oneQuarter))))
      ((((((((((((((((one.add one).add one).add one).add one).add one).add one).add one).add
          one).add one).add one).add one).add one).add one).add one).add one).add one) :=
          equivalent_trans (mul_congr size (slope_at_quarter Omega.rfl)) (prove rationalRing
          rationalRingLaws (Variables.nil rationalRing) (.mul .one
          (.add (.add (.add (.add (.add
          (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one)
          .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one))
          (.add (.add (.add (.add (.add
          (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one)
          .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) rfl)
  unit_error unit weight (ofNat_nonneg (Nat.succ (Nat.one.succ.succ.succ.add
      Nat.one.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ))) hh
    (fun x v h₀ h₁ near => le_trans (peakForce_near h₀ h₁ near) (le_of_equivalent
      (mul_congr slope (equivalent_refl (x.sub v).abs)))) room n hn j

/-! ### The worked example -/

/-- The factor `5/4` of the place in the argument of the worked example. -/
def placeFactor : FiniteRatio := (((((one.add one).add one).add one).add one).mul oneQuarter)

/-- The factor `3/4` of the time in the argument of the worked example. -/
def timeFactor : FiniteRatio := (((one.add one).add one).mul oneQuarter)

/-- The factors satisfy `(5/4)² - (3/4)² = 1`. -/
theorem factors_square :
    Equivalent ((placeFactor.mul placeFactor).sub (timeFactor.mul timeFactor)) one := Omega.rfl

/-- The bound of `b³ + 2 b⁴ + 2 a⁴` for `a² = b² + 1` and `b = 3 q` with `4 q = 1`. -/
private theorem weight_le {a b q : FiniteRatio} (unit : Equivalent ((((one.add one).add one).add
    one).mul q) one)
    (three : Equivalent b (((one.add one).add one).mul q)) (squares : Equivalent ((a.mul a).sub
        (b.mul b)) one) :
    Le (((b.mul b).mul b).add ((((((b.mul b).mul b).mul b).add (((b.mul b).mul b).mul b)).add
        ((((a.mul a).mul a).mul a).add (((a.mul a).mul a).mul a))).add zero))
        (((((one.add one).add one).add one).add one).add one) :=
  have third : Equivalent ((((one.add one).add one).add one).mul b) ((one.add one).add one) :=
    eqv_of_certificate (add_congr (mul_congr (equivalent_refl (((one.add one).add one).add one))
        three) (mul_congr (equivalent_refl ((one.add one).add one)) unit)) (prove rationalRing
        rationalRingLaws (.cons b (.cons q (Variables.nil rationalRing)))
        (.add (.mul (.add (.add (.add .one .one) .one) .one) e0) (.add (.mul (.add (.add (.add .one
        .one) .one) .one) (.mul (.add (.add .one .one) .one) e1)) (.mul (.add (.add .one .one) .one)
        .one))) (.add (.add (.add .one .one) .one) (.add (.mul (.add (.add (.add .one .one) .one)
        .one) e0) (.mul (.add (.add .one .one) .one) (.mul (.add (.add (.add .one .one) .one) .one)
        e1)))) rfl)
  have sum : Equivalent (a.mul a) ((b.mul b).add one) :=
    eqv_of_certificate squares (prove rationalRing rationalRingLaws (.cons a (.cons b (Variables.nil
        rationalRing))) (.add (.mul e0 e0) .one) (.add (.add (.mul e1 e1) .one) (.sub (.mul e0 e0)
        (.mul e1 e1))) rfl)
  have product : Le (((((one.add one).add one).add one).mul q).mul ((((one.add one).add one).add
      one).mul q)) (one.mul one) := le_of_equivalent (mul_congr unit unit)
  have last : Le ((((((((one.add one).add one).add one).add one).add one).add one).mul (b.mul
      b)).add (one.add one)) (((((one.add one).add one).add one).add one).add one) :=
    le_trans (le_of_equivalent (add_congr (mul_congr (equivalent_refl
        ((((((one.add one).add one).add one).add one).add one).add one)) (mul_congr three three))
      (equivalent_refl (one.add one))))
      (le_of_certificate (add_le_add product (add_le_add product (add_le_add product (add_le_add
          product (square_nonneg q))))) (prove rationalRing rationalRingLaws (.cons q (Variables.nil
          rationalRing)) (.add (.add (.mul (.add (.add (.add (.add (.add (.add .one .one) .one)
          .one) .one) .one) .one) (.mul (.mul (.add (.add .one .one) .one) e0)
          (.mul (.add (.add .one .one) .one) e0))) (.add .one .one)) (.add (.mul .one .one)
          (.add (.mul .one .one) (.add (.mul .one .one) (.add (.mul .one .one) (.mul e0 e0))))))
          (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one)
          (.add (.mul (.mul (.add (.add (.add .one .one) .one) .one) e0)
          (.mul (.add (.add (.add .one .one) .one) .one) e0))
          (.add (.mul (.mul (.add (.add (.add .one .one) .one) .one) e0)
          (.mul (.add (.add (.add .one .one) .one) .one) e0))
          (.add (.mul (.mul (.add (.add (.add .one .one) .one) .one) e0)
          (.mul (.add (.add (.add .one .one) .one) .one) e0))
          (.add (.mul (.mul (.add (.add (.add .one .one) .one) .one) e0)
          (.mul (.add (.add (.add .one .one) .one) .one) e0)) .zero))))) rfl))
  le_trans (le_of_equivalent (eqv_of_certificate (add_congr (mul_congr sum sum) (add_congr
      (mul_congr sum sum) (add_congr (mul_congr third (equivalent_refl ((b.mul b).mul b)))
      (mul_congr third (equivalent_refl (b.mul b)))))) (prove rationalRing rationalRingLaws (.cons b
      (.cons a (Variables.nil rationalRing))) (.add (.add (.mul (.mul e0 e0) e0)
      (.add (.add (.add (.mul (.mul (.mul e0 e0) e0) e0) (.mul (.mul (.mul e0 e0) e0) e0))
      (.add (.mul (.mul (.mul e1 e1) e1) e1) (.mul (.mul (.mul e1 e1) e1) e1))) .zero))
      (.add (.mul (.add (.mul e0 e0) .one) (.add (.mul e0 e0) .one)) (.add (.mul (.add (.mul e0 e0)
      .one) (.add (.mul e0 e0) .one)) (.add (.mul (.add (.add .one .one) .one) (.mul (.mul e0 e0)
      e0)) (.mul (.add (.add .one .one) .one) (.mul e0 e0))))))
      (.add (.add (.mul (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one) .one)
      (.mul e0 e0)) (.add .one .one)) (.add (.mul (.mul e1 e1) (.mul e1 e1)) (.add (.mul (.mul e1
      e1) (.mul e1 e1)) (.add (.mul (.mul (.add (.add (.add .one .one) .one) .one) e0)
      (.mul (.mul e0 e0) e0)) (.mul (.mul (.add (.add (.add .one .one) .one) .one) e0) (.mul e0
      e0)))))) rfl))) last

/-- The Taylor constants of the worked example: `(3/4)³ + 2 (3/4)⁴ + 2 (5/4)⁴ = 95/16 ≤ 6`. -/
theorem example_weight : Le (movingPeakWeight placeFactor timeFactor) (((((one.add one).add one).add
    one).add one).add one) :=
  have size : Equivalent (timeFactor).abs timeFactor := FiniteRatio.abs_of_nonneg
    (mul_nonneg (ofNat_nonneg Nat.one.succ.succ) (ofNat_nonneg Nat.one))
  le_trans (le_of_equivalent (add_congr (mul_congr (mul_congr size size) size)
    (equivalent_refl _))) (weight_le (q := oneQuarter) Omega.rfl (equivalent_refl _) factors_square)

/-- **The worked example for all steps, with the value cut off.** For all steps `h > 0` and all grid
points with `t = n h ≤ T` the numbers computed by the scheme for `v_tt = v_xx + 8 v³ - 6 v²` with
the nonlinear term of the value cut off at zero and one differ from `1 / (1 + ((5 x - 3 t) / 4)²)`
by at most `6 C(T, 12) h²`. -/
theorem example_error_clamped (hh : Lt zero h) (n : Nat) (hn : Le ((ofNat n).mul h) T) (j : Int) :
    Le ((movingPeak placeFactor timeFactor h n j).sub (movingPeakScheme placeFactor timeFactor
        unitClamp h n j)).abs
      ((semilinearConstant T (((((((((((one.add one).add one).add one).add one).add one).add
          one).add one).add one).add one).add one).add one)).mul ((((((one.add one).add one).add
          one).add one).add one).mul (h.mul h))) :=
  unit_error_clamped factors_square example_weight hh n hn j

/-- **The worked example with the nonlinear term of the value itself.** For all steps `h > 0` with
`6 C(T, 17) h² < 1/4` and all grid points with `t = n h ≤ T` the numbers computed by the scheme for
`v_tt = v_xx + 8 v³ - 6 v²` differ from `1 / (1 + ((5 x - 3 t) / 4)²)` by at most `6 C(T, 17) h²`.
-/
theorem example_error_plain (hh : Lt zero h)
    (room : Lt ((semilinearConstant T
        ((((((((((((((((one.add one).add one).add one).add one).add one).add one).add one).add
        one).add one).add one).add one).add one).add one).add one).add one).add one)).mul
        ((((((one.add one).add one).add one).add one).add one).mul (h.mul h))) oneQuarter) (n : Nat)
    (hn : Le ((ofNat n).mul h) T) (j : Int) :
    Le ((movingPeak placeFactor timeFactor h n j).sub (movingPeakScheme placeFactor timeFactor
        (fun x => x) h n j)).abs
      ((semilinearConstant T ((((((((((((((((one.add one).add one).add one).add one).add one).add
          one).add one).add one).add one).add one).add one).add one).add one).add one).add one).add
          one)).mul ((((((one.add one).add one).add one).add one).add one).mul (h.mul h))) :=
  unit_error_plain factors_square example_weight hh room n hn j

end Omega.GridScheme
