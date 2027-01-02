/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.ContinuedFraction.Expansion
public import OmegaMath.Calculus.GridScheme.Exact.CosineFlowProfile
public import OmegaMath.Calculus.GridScheme.Exact.Flow
public import OmegaMath.Data.FiniteRatio.Comparison

/-!
Omega original.

The explicit scheme for the curvature flow `v_t (1 + v_x²) = v_xx` and its solution
`v(t, x) = arsinh (e⁻ᵗ cos x)`. The scheme computes with dyadic numbers, rounded in every step. For
`0 < h ≤ 1`, `k > 0` and `2 k ≤ h²` its error at every grid point of the line with `n k ≤ T` is at
most `m + n ρ + 7 T h²`, where `m` is the error of the initial row and `ρ` the rounding error. With
the initial row and the rounding chosen from `h` and `k` it is at most `(1 + 8 T) h²`.
-/

noncomputable section

@[expose] public section

namespace Omega.GridScheme

open Omega.Polynomial (Variables prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one natDiv ofNat ofInt dyadic twoPow dyadicLevel)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans add_congr mul_congr)
open FiniteRatio (add_le_add le_refl le_trans le_of_equivalent mul_nonneg mul_le_mul_of_nonneg_left)
open FiniteRatio (mul_le_mul_of_nonneg_right)
open RatioInterval.Sequence (RealNumber)
open RatioInterval.Sequence.RealNumber

/-! ### The scheme -/

/-- The largest multiple of `2⁻ʳ` that is at most `x`. -/
def roundDyadic (r : Nat) (x : FiniteRatio) : FiniteRatio :=
  ((ofInt (Arithmetic.ContinuedFraction.floor (x.mul (twoPow r)))).mul (dyadic r))

/-- Rounding to a multiple of `2⁻ʳ` changes a number by at most `2⁻ʳ`. -/
theorem roundDyadic_error (r : Nat) (x : FiniteRatio) :
    Le ((roundDyadic r x).sub x).abs (dyadic r) :=
  let d := dyadic r
  let p := twoPow r
  let y := (x.mul p)
  let f := ofInt (Arithmetic.ContinuedFraction.floor y)
  let z := Arithmetic.ContinuedFraction.fract y
  have bounds := Arithmetic.ContinuedFraction.fract_bounds y
  have hd : Le zero d := (FiniteRatio.dyadic_pos r).left
  have unit : Equivalent (d.mul p) one :=
    equivalent_trans (mul_congr (equivalent_refl d)
      (equivalent_symm (FiniteRatio.dyadic_inv r)))
      (FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos (FiniteRatio.dyadic_pos r)))
  have value : Equivalent ((f.mul d).sub x) (z.mul d).neg :=
    eqv_of_certificate (add_congr (mul_congr (Arithmetic.ContinuedFraction.floor_add_fract y)
        (equivalent_refl d)) (mul_congr (equivalent_refl x) unit)) (prove rationalRing
        rationalRingLaws (.cons f (.cons d (.cons x (.cons p (.cons z (Variables.nil
        rationalRing)))))) (.add (.sub (.mul e0 e1) e2) (.add (.mul (.mul e2 e3) e1) (.mul e2
        .one))) (.add (.neg (.mul e4 e1)) (.add (.mul (.add e0 e4) e1) (.mul e2 (.mul e1 e3)))) rfl)
  have low : Le zero (z.mul d) := mul_nonneg bounds.left hd
  have high : Le (z.mul d) (one.mul d) := mul_le_mul_of_nonneg_right hd bounds.right.left
  abs_le (le_trans (le_of_equivalent value)
      (le_of_certificate (add_le_add low hd) (prove rationalRing rationalRingLaws (.cons z (.cons d
          (Variables.nil rationalRing))) (.add (.neg (.mul e0 e1)) (.add (.mul e0 e1) e1)) (.add e1
          (.add .zero .zero)) rfl)))
    (le_trans (le_of_equivalent (FiniteRatio.neg_congr value))
      (le_of_certificate high (prove rationalRing rationalRingLaws (.cons z (.cons d (Variables.nil
          rationalRing))) (.add (.neg (.neg (.mul e0 e1))) (.mul .one e1)) (.add e1 (.mul e0 e1))
          rfl)))

/-- The values of the explicit scheme with the flux `A`, the initial row `a` and the rounding `c` of
every new value. -/
def flowValues (h k : FiniteRatio) (A c : FiniteRatio → FiniteRatio) (a : Int → FiniteRatio) :
    Nat → Int → FiniteRatio :=
  Nat.rec (motive := fun _ => Int → FiniteRatio) a (fun _ u i =>
    let d (j : Int) := A (((u (j.add Int.one)).sub (u j)).mul h.inv)
    c ((u i).add ((k.mul h.inv).mul ((d i).sub (d (i.sub Int.one))))))

/-- These values satisfy the equation of the scheme up to the error of the rounding. -/
theorem flowValues_step {h k ρ : FiniteRatio} {A c : FiniteRatio → FiniteRatio}
    (hc : ∀ x, Le ((c x).sub x).abs ρ) (a : Int → FiniteRatio) (n : Nat) (i : Int) :
    RoundedFlowStep h k ρ (fun _ _ => A) (flowValues h k A c a) n i := hc _

/-! ### Samples of the solution -/

variable {h k T m ρ : FiniteRatio} {u : Nat → Int → FiniteRatio}

/-- The solution `arsinh (e⁻ᵗ cos x)` at the grid point `t = n k`, `x = i h`. -/
def cosineFlowGrid (h k : FiniteRatio) (n : Nat) (i : Int) : RealNumber :=
  cosineFlow ((ofNat n).mul k) ((ofInt i).mul h)

/-- The Taylor coefficients of the solution in `x` at a grid point. -/
def cosineFlowCoefficient (h k : FiniteRatio) (n : Nat) (i : Int) (l : Nat) : RealNumber :=
  let t := ((ofNat n).mul k)
  let x := ((ofInt i).mul h)
  Nat.casesOn (motive := fun _ => RealNumber) l (cosineFlow t x) (fun l =>
    Nat.casesOn (motive := fun _ => RealNumber) l (cosineFlowSlope t x) (fun l =>
      Nat.casesOn (motive := fun _ => RealNumber) l
        (ring.mul (cosineFlowSecond t x) (ofRatio (natDiv 1 2)))
        (fun _ => ring.mul (profileThird (cosineTangent t.neg x) (cosineSlope t.neg x))
          (ofRatio (natDiv 1 6)))))

private theorem near_of_equal {x : RealNumber} (e : Equal x ring.zero) : Near x zero zero :=
  (near_ofRatio zero).congr (ringLaws.symm e)

/-- **Samples of the solution.** On every grid with `k > 0` the values of `arsinh (e⁻ᵗ cos x)` are
samples of a solution of the curvature flow with the Taylor constants `1/5` in time and `25/144` in
place, and they satisfy the equation exactly. The second and third Taylor coefficients are at most
`2/5` and `1/3`. -/
theorem cosineFlow_samples (h T : FiniteRatio) (hk : Le zero k) :
    RealCurvatureSamples h k T (natDiv 1 5) (natDiv 25 144) zero (natDiv 2 5) (natDiv 1 3)
      (cosineFlowGrid h k) (fun n i => cosineFlowSpeed ((ofNat n).mul k) ((ofInt i).mul h))
      (cosineFlowCoefficient h k) :=
  have past (n : Nat) : Le ((ofNat n).mul k).neg zero :=
    FiniteRatio.neg_nonpos (mul_nonneg (ofNat_nonneg n) hk)
  have right (i : Int) : Equivalent (((ofInt i).mul h).add h) ((ofInt (i.add Int.one)).mul h) :=
    let x := ofInt i
    let y := ofInt (i.add Int.one)
    (eqv_of_certificate (equivalent_symm (mul_congr (ofInt_succ i) (equivalent_refl h))) (prove
        rationalRing rationalRingLaws (.cons x (.cons h (.cons y (Variables.nil rationalRing))))
        (.add (.add (.mul e0 e1) e1) (.mul e2 e1)) (.add (.mul e2 e1) (.mul (.add e0 .one) e1))
        rfl))
  have left (i : Int) : Equivalent (((ofInt i).mul h).add h.neg) ((ofInt (i.sub Int.one)).mul h) :=
    let x := ofInt i
    let y := ofInt (i.sub Int.one)
    (eqv_of_certificate (equivalent_symm (mul_congr (ofInt_pred i) (equivalent_refl h))) (prove
        rationalRing rationalRingLaws (.cons x (.cons h (.cons y (Variables.nil rationalRing))))
        (.add (.add (.mul e0 e1) (.neg e1)) (.mul e2 e1)) (.add (.mul e2 e1) (.mul (.sub e0 .one)
        e1)) rfl))
  have fourth : Equivalent ((natDiv 25 144).mul (((h.neg.mul h.neg).mul h.neg).mul h.neg))
      ((natDiv 25 144).mul (((h.mul h).mul h).mul h)) :=
    mul_congr (equivalent_refl _) (prove rationalRing rationalRingLaws (.cons h (Variables.nil
        rationalRing)) (.mul (.mul (.mul (.neg e0) (.neg e0)) (.neg e0)) (.neg e0))
        (.mul (.mul (.mul e0 e0) e0) e0) rfl)
  { later := fun n _ i =>
      let s := ofNat n
      have next : Equivalent ((s.mul k).neg.add k.neg) ((ofNat n.succ).mul k).neg :=
        eqv_of_certificate (mul_congr (ofNat_succ n) (equivalent_refl k)) (prove rationalRing
            rationalRingLaws (.cons s (.cons k (.cons (ofNat n.succ) (Variables.nil rationalRing))))
            (.add (.add (.neg (.mul e0 e1)) (.neg e1)) (.mul (.add e0 .one) e1))
            (.add (.neg (.mul e2 e1)) (.mul e2 e1)) rfl)
      timeProfile_taylor (past n) ((ofInt i).mul h) next (past n.succ)
    right := fun n _ i => placeProfile_taylor (past n) ((ofInt i).mul h) h (right i)
    left := fun n _ i => TaylorNear.congr
      (placeProfile_taylor (past n) ((ofInt i).mul h) h.neg (left i)) (ringLaws.refl _)
      (ringLaws.refl _) (ringLaws.refl _) (ringLaws.refl _) (ringLaws.refl _) fourth
    equation := fun n _ i =>
      let s := cosineFlowSecond ((ofNat n).mul k) ((ofInt i).mul h)
      let c := natDiv 1 2
      have two : Equal (ring.add (ring.mul s (ofRatio c)) (ring.mul s (ofRatio c))) s :=
        ringLaws.trans (prove ring ringLaws (.cons s (.cons (ofRatio c) (Variables.nil ring)))
            (.add (.mul e0 e1) (.mul e0 e1)) (.mul e0 (.add e1 e1)) rfl)
          (ringLaws.trans (ringLaws.mul_congr (ringLaws.refl s)
            (ringLaws.trans (ringLaws.symm (ofRatio_isHom.map_add c c))
              (ofRatio_isHom.congr (rfl : Equivalent (c.add c) one)))) (ringLaws.mul_one s))
      (near_of_equal (ringLaws.trans (ringLaws.add_congr
        (cosineFlow_equation ((ofNat n).mul k) ((ofInt i).mul h)) (ringLaws.neg_congr two))
        (ringLaws.add_neg s))).same (equivalent_refl zero) (prove rationalRing rationalRingLaws
            (.cons h (Variables.nil rationalRing)) .zero (.mul .zero (.mul e0 e0)) rfl)
    second := fun n _ i => near_of_multiple 4 3 (d := natDiv 1 10)
      (profileSecond_bound (cosineWave_admissible (past n) ((ofInt i).mul h)))
      (FiniteRatio.natDiv_nonneg _ _) rfl rfl
    third := fun n _ i => near_of_multiple 0 1 (d := natDiv 1 6)
      ((profileThird_bound (cosineWave_admissible (past n) ((ofInt i).mul h))).congr
        (ringLaws.symm (ringLaws.one_mul _)) (ringLaws.refl _))
      (FiniteRatio.natDiv_nonneg _ _) rfl rfl }

/-! ### The error -/

private theorem constant_le : Le ((curvatureConstant (natDiv 1 5) (natDiv 25 144) zero (natDiv 2 5)
    (natDiv 1 3)).add (oneHalf.mul oneHalf)) ((((((one.add one).add one).add one).add one).add
    one).add one) := FiniteRatio.ble_iff.mp rfl

/-- **Error of the scheme for the solution `arsinh (e⁻ᵗ cos x)`.** For all steps with `0 < h ≤ 1`,
`k > 0` and `2 k ≤ h²` let `u` be computed with the flux `rationalArctan h`, from an initial row
with an error of at most `m` and with rounding errors of at most `ρ`. Then `u(n, j)` is within
`m + n ρ + 7 T h²` of the solution at every grid point with `n k ≤ T`. -/
theorem cosineFlow_error (hh : Lt zero h) (h₁ : Le h one) (hk : Lt zero k)
    (steps : Le ((one.add one).mul k) (h.mul h))
    (hu : ∀ l : Nat, Le ((ofNat l.succ).mul k) T → ∀ i,
      RoundedFlowStep h k ρ (fun _ _ => rationalArctan h) u l i)
    (start : ∀ i, Near (cosineFlowGrid h k Nat.zero i) (u Nat.zero i) m) (n : Nat)
    (hn : Le ((ofNat n).mul k) T) (j : Int) :
    Near (cosineFlowGrid h k n j) (u n j) ((m.add ((ofNat n).mul ρ)).add
        ((((((((one.add one).add one).add one).add one).add one).add one).mul T).mul (h.mul h))) :=
  have hT : Le zero T := le_trans (mul_nonneg (ofNat_nonneg n) hk.left) hn
  have bound := real_curvature_convergence (cosineFlow_samples h T hk.left) hh h₁ hk
    (le_trans (le_of_equivalent (prove rationalRing rationalRingLaws (.cons k (Variables.nil
        rationalRing)) (.mul (.mul (.add .one .one) .one) e0) (.mul (.add .one .one) e0) rfl))
        steps) (FiniteRatio.natDiv_nonneg _ _)
    (FiniteRatio.natDiv_nonneg _ _) (le_refl zero) (FiniteRatio.natDiv_nonneg _ _)
    (FiniteRatio.natDiv_nonneg _ _) hu start n hn j
  have weight := mul_le_mul_of_nonneg_left hT (mul_le_mul_of_nonneg_right
    (mul_nonneg hh.left hh.left) constant_le)
  have total {C : FiniteRatio} (w : Le (T.mul (C.mul (h.mul h))) (T.mul
      (((((((one.add one).add one).add one).add one).add one).add one).mul (h.mul h)))) :
      Le ((m.add ((ofNat n).mul ρ)).add (T.mul (C.mul (h.mul h)))) ((m.add ((ofNat n).mul ρ)).add
          ((((((((one.add one).add one).add one).add one).add one).add one).mul T).mul (h.mul h)))
          :=
    le_of_certificate w (prove rationalRing rationalRingLaws (.cons m (.cons (ofNat n) (.cons ρ
        (.cons T (.cons C (.cons h (Variables.nil rationalRing))))))) (.add (.add (.add e0 (.mul e1
        e2)) (.mul e3 (.mul e4 (.mul e5 e5)))) (.mul e3
        (.mul (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one) .one) (.mul e5
        e5)))) (.add (.add (.add e0 (.mul e1 e2))
        (.mul (.mul (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one) .one) e3)
        (.mul e5 e5))) (.mul e3 (.mul e4 (.mul e5 e5)))) rfl)
  bound.weaken (total weight)

/-- The computed values: the initial row is the lower end of the interval for `arsinh (cos x)` at
the level `s`, and every new value is rounded to a multiple of `2⁻ʳ`. -/
def cosineFlowScheme (h k : FiniteRatio) (s r : Nat) : Nat → Int → FiniteRatio :=
  flowValues h k (rationalArctan h) (roundDyadic r)
    (fun i => (cosineFlowGrid h k Nat.zero i).approximation s)

/-- **The computed values for all steps.** For `0 < h ≤ 1`, `k > 0`, `2 k ≤ h²` and all levels `s`
and `r` the computed number at a grid point with `n k ≤ T` is within `2⁻ˢ + n 2⁻ʳ + 7 T h²` of
`arsinh (e⁻ᵗ cos x)`. -/
theorem cosineFlowScheme_error (hh : Lt zero h) (h₁ : Le h one) (hk : Lt zero k)
    (steps : Le ((one.add one).mul k) (h.mul h)) (s r n : Nat) (hn : Le ((ofNat n).mul k) T)
        (j : Int) :
    Near (cosineFlowGrid h k n j) (cosineFlowScheme h k s r n j)
      (((dyadic s).add ((ofNat n).mul (dyadic r))).add ((((((((one.add one).add one).add one).add
          one).add one).add one).mul T).mul (h.mul h))) :=
  cosineFlow_error (u := cosineFlowScheme h k s r) hh h₁ hk steps
    (fun l _ i => flowValues_step (roundDyadic_error r) _ l i)
    (fun _ => near_approximation _ s) n hn j

/-- The computed values with the levels `s` and `r` chosen from the steps: `2⁻ˢ ≤ h²` and
`2⁻ʳ ≤ k h²`. -/
def cosineFlowValues (h k : FiniteRatio) : Nat → Int → FiniteRatio :=
  cosineFlowScheme h k (dyadicLevel (h.mul h)) (dyadicLevel (k.mul (h.mul h)))

/-- **The worked example.** For all steps with `0 < h ≤ 1`, `k > 0` and `2 k ≤ h²` and for every
grid point of the line with `t = n k ≤ T` the computed rational number differs from
`arsinh (e⁻ᵗ cos x)` by at most `(1 + 8 T) h²`. -/
theorem cosineFlow_error_explicit (hh : Lt zero h) (h₁ : Le h one) (hk : Lt zero k)
    (steps : Le ((one.add one).mul k) (h.mul h)) (n : Nat) (hn : Le ((ofNat n).mul k) T) (j : Int) :
    Near (cosineFlow ((ofNat n).mul k) ((ofInt j).mul h)) (cosineFlowValues h k n j)
      ((one.add ((((((((one.add one).add one).add one).add one).add one).add one).add one).mul
          T)).mul (h.mul h)) :=
  let H := (h.mul h)
  let s := dyadicLevel H
  let r := dyadicLevel (k.mul H)
  let c := ofNat n
  have hH : Lt zero H := FiniteRatio.mul_pos hh hh
  have first : Le (dyadic s) H := FiniteRatio.dyadic_dyadicLevel_le hH
  have rounding : Le (c.mul (dyadic r)) (c.mul (k.mul H)) :=
    mul_le_mul_of_nonneg_left (ofNat_nonneg n)
      (FiniteRatio.dyadic_dyadicLevel_le (FiniteRatio.mul_pos hk hH))
  have time : Le ((c.mul k).mul H) (T.mul H) := mul_le_mul_of_nonneg_right hH.left hn
  (cosineFlowScheme_error hh h₁ hk steps s r n hn j).weaken
    (le_of_certificate (add_le_add first (add_le_add rounding time)) (prove rationalRing
        rationalRingLaws (.cons (dyadic s) (.cons c (.cons (dyadic r) (.cons T (.cons H (.cons k
        (Variables.nil rationalRing))))))) (.add (.add (.add e0 (.mul e1 e2))
        (.mul (.mul (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one) .one) e3)
        e4)) (.add e4 (.add (.mul e1 (.mul e5 e4)) (.mul e3 e4)))) (.add (.mul (.add .one
        (.mul (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one) .one)
        .one) e3)) e4) (.add e0 (.add (.mul e1 e2) (.mul (.mul e1 e5) e4)))) rfl))

end Omega.GridScheme
