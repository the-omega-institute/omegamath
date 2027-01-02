/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.GridScheme.Exact.StandingWave

/-!
Omega original.

The error of the explicit scheme for `v_tt = v_xx + (a² - b²) v` and the standing wave
`cos (b t) sin (a x)`. The Taylor constants of the samples are `(|b|⁴ + 1) / 24` in time and
`(|a|⁴ + 1) / 24` in place. They come from computed enclosures of the symbolic derivatives of order
four near every grid point of the line.
-/

noncomputable section

@[expose] public section

namespace Omega.Elementary

open Omega.Polynomial (Variables prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one natDiv ofNat ofInt dyadic dyadicLevel)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans add_congr mul_congr)
open FiniteRatio (le_refl le_trans le_of_equivalent add_le_add mul_nonneg)
open FiniteRatio (mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)
open RatioInterval (Inside Ordered point)
open RatioInterval.Sequence (RealNumber)
open RatioInterval.Sequence.RealNumber
open Library (ComputedPlace ComputedTime GridValues taylorCoefficients)
open GridScheme (cosReal sinReal cosReal_within sinReal_within sinReal_zero RealWaveSamples)
open GridScheme (le_of_certificate eqv_of_certificate abs_le oneHalf oneHalf_pos semilinearConstant)
open GridScheme (semilinearBound semilinearConstant_nonneg real_semilinear_constant schemeValues)
open GridScheme (square_nonneg)

variable {a b t x h T : FiniteRatio} {r : RealNumber} {e : FiniteRatio}

/-! ### Bounds of the derivatives -/

private theorem near_scale (n : Near r zero e) : Near (ring.mul (ofRatio a) r) zero (a.abs.mul e) :=
  ((n.scale (le_refl (a).abs)).congr (ringLaws.mul_comm r (ofRatio a))).same
    (FiniteRatio.zero_mul a) (prove rationalRing rationalRingLaws (.cons e (.cons a.abs
        (Variables.nil rationalRing))) (.mul e0 e1) (.mul e1 e0) rfl)

private theorem near_neg (n : Near r zero e) : Near (ring.neg r) zero e :=
  n.neg.same (prove rationalRing rationalRingLaws (Variables.nil rationalRing) (.neg .zero) .zero
      rfl) (equivalent_refl e)

private theorem near_product {u v : RealNumber} (hu : Within u ring.one) (hv : Within v ring.one) :
    Near (ring.mul u v) zero one :=
  Within.near (e := one) ((hu.mul hv).congr (ringLaws.refl _) (ringLaws.mul_one ring.one))

private theorem near_fourth {V U : RealNumber} (n : Near V zero one) :
    Near (oscillationValue a V U 4) zero (((a.abs.mul a.abs).mul a.abs).mul a.abs) :=
  (near_scale (near_neg (near_scale (near_scale (near_neg (near_scale n)))))).same
    (equivalent_refl zero)
    (prove rationalRing rationalRingLaws (.cons a.abs (Variables.nil rationalRing)) (.mul e0
        (.mul e0 (.mul e0 (.mul e0 .one)))) (.mul (.mul (.mul e0 e0) e0) e0) rfl)

private theorem near_value (a b t x : FiniteRatio) : Near (standingWaveValue a b t x) zero one :=
  near_product (cosReal_within (b.mul t)) (sinReal_within (a.mul x))

/-! ### Computed bounds near a grid point -/

private theorem computed_place (hh : Le zero h) (n : Nat) (i : Int) :
    standard.ComputedPlace (standingWave a b) h h n i 4 ((((a.abs.mul a.abs).mul a.abs).mul
        a.abs).add one) :=
  let x := ((ofInt i).mul h)
  have p := gridNeighbourhood_positive x hh
  (Library.exists_computed (L := standard) (k := 0) (n := 4) p.left (rfl : Eq
    (standard.check 0 (gridNeighbourhood x h) ((standingWave a b).atTime ((ofNat n).mul h)))
        Bool.true)
    (fun y _ hy v => (near_fourth (near_value a b ((ofNat n).mul h) y)).congr
      (ringLaws.trans (ringLaws.symm (standingWave_place (k := 0) p.left p hy 4 (Nat.le_refl 4)))
        (v 0 _ hy p.left (Library.check_iterated rfl 4)))) FiniteRatio.zero_lt_one).elim
    (fun m c => Exists.intro m (Exists.intro _ (And.intro c (inside_gridNeighbourhood x hh))))

private theorem computed_time (hh : Le zero h) (n : Nat) (i : Int) :
    standard.ComputedTime (standingWave a b) h h n i 4 ((((b.abs.mul b.abs).mul b.abs).mul
        b.abs).add one) :=
  let t := ((ofNat n).mul h)
  have p := gridNeighbourhood_positive t hh
  (Library.exists_computed (L := standard) (k := 0) (n := 4) p.left (rfl : Eq
    (standard.check 0 (gridNeighbourhood t h) ((standingWave a b).atPlace ((ofInt i).mul h)))
        Bool.true)
    (fun y _ hy v => (near_fourth (near_value a b y ((ofInt i).mul h))).congr
      (ringLaws.trans (ringLaws.symm (standingWave_time (k := 0) p.left p hy 4 (Nat.le_refl 4)))
        (v 0 _ hy p.left (Library.check_iterated rfl 4)))) FiniteRatio.zero_lt_one).elim
    (fun m c => Exists.intro m (Exists.intro _ (And.intro c
      (And.intro (inside_gridNeighbourhood t hh).left (inside_gridNeighbourhood t hh).right.left))))

private theorem gridValues (a b : FiniteRatio) (hh : Le zero h) :
    standard.GridValues (standingWave a b) h h
      (fun n i => standingWavePlace a b ((ofNat n).mul h) ((ofInt i).mul h))
      (fun n i => standingWaveTime a b ((ofNat n).mul h) ((ofInt i).mul h)) :=
  { place := fun _ i j hj =>
      have p := gridNeighbourhood_positive ((ofInt i).mul h) hh
      have inside := (inside_gridNeighbourhood ((ofInt i).mul h) hh).left
      (Library.isValue_real (L := standard) (k := 0) p.left (Library.check_iterated rfl j)
        inside).congr (equivalent_refl _)
        (standingWave_place p.left p inside j (Nat.le_succ_of_le hj))
    time := fun n _ j hj =>
      have p := gridNeighbourhood_positive ((ofNat n).mul h) hh
      have inside := (inside_gridNeighbourhood ((ofNat n).mul h) hh).left
      (Library.isValue_real (L := standard) (k := 0) p.left (Library.check_iterated rfl j)
        inside).congr (equivalent_refl _)
        (standingWave_time p.left p inside j (Nat.le_succ_of_le hj)) }

/-- **Samples with computed Taylor constants.** On every grid of the line the values of
`cos (b t) sin (a x)` are samples of a solution of `v_tt = v_xx + (a² - b²) v` with the Taylor
constants `(|b|⁴ + 1) / 24` in time and `(|a|⁴ + 1) / 24` in place. -/
theorem standingWave_samples (a b T : FiniteRatio) (hh : Le zero h) :
    RealWaveSamples h T ((natDiv 1 24).mul ((((b.abs.mul b.abs).mul b.abs).mul b.abs).add one))
        ((natDiv 1 24).mul ((((a.abs.mul a.abs).mul a.abs).mul a.abs).add one)) zero
      (fun n i => standingWaveValue a b ((ofNat n).mul h) ((ofInt i).mul h))
      (fun n i => ring.mul (standingWaveValue a b ((ofNat n).mul h) ((ofInt i).mul h))
        (ofRatio ((a.mul a).sub (b.mul b))))
      (fun n i => taylorCoefficients (standingWaveTime a b ((ofNat n).mul h) ((ofInt i).mul h)))
      (fun n i => taylorCoefficients (standingWavePlace a b ((ofNat n).mul h) ((ofInt i).mul h))) :=
  Library.waveSamples_of_computed (gridValues a b hh) hh (fun n _ i => computed_place hh n i)
    (fun n _ i => computed_time hh n i) (fun n _ i =>
      let V := standingWaveValue a b ((ofNat n).mul h) ((ofInt i).mul h)
      have factor : Equal (ofRatio ((a.mul a).sub (b.mul b))) (ring.sub (ring.mul (ofRatio a)
          (ofRatio a)) (ring.mul (ofRatio b) (ofRatio b))) :=
        ringLaws.trans (ofRatio_isHom.map_add (a.mul a) (b.mul b).neg)
          (ringLaws.add_congr (ofRatio_isHom.map_mul a a)
            (ringLaws.neg_congr (ofRatio_isHom.map_mul b b)))
      have balance : Equal ring.zero (ring.sub (ring.mul (ofRatio b) (ring.neg (ring.mul (ofRatio b)
          V))) (ring.add (ring.mul (ofRatio a) (ring.neg (ring.mul (ofRatio a) V))) (ring.mul V
          (ofRatio ((a.mul a).sub (b.mul b)))))) :=
        ringLaws.trans (prove ring ringLaws (.cons (ofRatio b) (.cons V (.cons (ofRatio a)
            (Variables.nil ring)))) .zero (.sub (.mul e0 (.neg (.mul e0 e1))) (.add (.mul e2
            (.neg (.mul e2 e1))) (.mul e1 (.sub (.mul e2 e2) (.mul e0 e0))))) rfl)
          (ringLaws.add_congr (ringLaws.refl _) (ringLaws.neg_congr (ringLaws.add_congr
            (ringLaws.refl _) (ringLaws.mul_congr (ringLaws.refl V) (ringLaws.symm factor)))))
      ((near_ofRatio zero).congr balance).same (equivalent_refl zero) (prove rationalRing
          rationalRingLaws (.cons h (Variables.nil rationalRing)) .zero (.mul .zero (.mul e0 e0))
          rfl))

/-! ### The error of the scheme -/

/-- The constant `|b|³ / 6 + 2 (|b|⁴ + 1) / 24 + 2 (|a|⁴ + 1) / 24`. -/
def standingWaveWeight (a b : FiniteRatio) : FiniteRatio :=
  let P := ((natDiv 1 24).mul ((((b.abs.mul b.abs).mul b.abs).mul b.abs).add one))
  let Q := ((natDiv 1 24).mul ((((a.abs.mul a.abs).mul a.abs).mul a.abs).add one))
  (((b.abs.mul (b.abs.mul (b.abs.mul one))).mul (natDiv 1 6)).add (((P.add P).add (Q.add Q)).add
      zero))

variable {u : Nat → Int → FiniteRatio} {δ₀ ρ₀ ρ : FiniteRatio}

/-- **Error for the standing wave.** For all steps `h > 0` let the numbers `u` be computed by the
scheme for `v_tt = v_xx + (a² - b²) v` with the initial velocity zero, from initial values with
errors of at most `δ₀`, with rounding errors of at most `ρ₀` in the first step and `ρ` in every
later step. Then `u(n, j)` is within `C(T, L) (δ₀ + ρ₀ / h + h L δ₀ / 2 + W h² + ρ / h²)` of
`cos (b t) sin (a x)` at all grid points with `t = n h ≤ T`, where `L = |a² - b²|`, `C(T, L)` is
`semilinearConstant T L` and `W` is `standingWaveWeight a b`. -/
theorem standingWave_error (hh : Lt zero h)
    (values : ∀ i, Near (standingWaveValue a b ((ofNat 0).mul h) ((ofInt i).mul h)) (u 0 i) δ₀)
    (first : ∀ i, Le ((u Nat.one i).sub (((((u Nat.zero (i.add Int.one)).add (u Nat.zero (i.sub
        Int.one))).mul oneHalf).add (h.mul zero)).add (((h.mul h).mul ((u Nat.zero i).mul
        ((a.mul a).sub (b.mul b)))).mul oneHalf))).abs ρ₀)
    (scheme : ∀ n : Nat, Le ((ofNat n.succ.succ).mul h) T → ∀ i,
      Le ((u n.succ.succ i).sub ((((u n.succ (i.add Int.one)).add (u n.succ (i.sub Int.one))).sub
          (u n i)).add ((h.mul h).mul ((u n.succ i).mul ((a.mul a).sub (b.mul b)))))).abs ρ)
          (hρ : Le zero ρ) (n : Nat)
    (hn : Le ((ofNat n).mul h) T) (j : Int) :
    Near (standingWaveValue a b ((ofNat n).mul h) ((ofInt j).mul h)) (u n j)
      (semilinearBound T ((a.mul a).sub (b.mul b)).abs h δ₀ zero ρ₀ ρ (standingWaveWeight a b)) :=
  let c := ((a.mul a).sub (b.mul b))
  have part (d : FiniteRatio) : Le zero ((natDiv 1 24).mul ((((d.abs.mul d.abs).mul d.abs).mul
      d.abs).add one)) :=
    mul_nonneg (FiniteRatio.natDiv_nonneg _ _) (GridScheme.add_nonneg (le_trans
      (mul_nonneg (square_nonneg (d).abs) (square_nonneg (d).abs))
      (le_of_equivalent (prove rationalRing rationalRingLaws (.cons d.abs (Variables.nil
          rationalRing)) (.mul (.mul e0 e0) (.mul e0 e0)) (.mul (.mul (.mul e0 e0) e0) e0) rfl)))
      FiniteRatio.zero_le_one)
  have zeroTime : Equivalent (b.mul ((ofNat 0).mul h)) zero := prove rationalRing rationalRingLaws
      (.cons b (.cons h (Variables.nil rationalRing))) (.mul e0 (.mul .zero e1)) .zero rfl
  have still (i : Int) : Near (taylorCoefficients
      (standingWaveTime a b ((ofNat 0).mul h) ((ofInt i).mul h)) 1) zero zero :=
    (near_ofRatio zero).congr (ringLaws.symm (ringLaws.trans
      (ringLaws.mul_congr (ringLaws.refl (ofRatio b)) (ringLaws.mul_congr
        (ringLaws.neg_congr (sinReal_zero zeroTime)) (ringLaws.refl (sinReal (a.mul ((ofInt i).mul
            h))))))
      (ringLaws.trans (ringLaws.mul_congr (ringLaws.refl (ofRatio b))
        (prove ring ringLaws (.cons (sinReal (a.mul ((ofInt i).mul h))) (Variables.nil ring))
            (.mul (.neg .zero) e0) .zero rfl)) (ringLaws.mul_zero (ofRatio b)))))
  have third (i : Int) : Near (taylorCoefficients
      (standingWaveTime a b ((ofNat 0).mul h) ((ofInt i).mul h)) 3) zero
      ((b.abs.mul (b.abs.mul (b.abs.mul one))).mul (natDiv 1 6)) :=
    have small := near_product (sinReal_within (b.mul ((ofNat 0).mul h))).neg
      (sinReal_within (a.mul ((ofInt i).mul h)))
    ((near_scale (near_neg (near_scale (near_scale small)))).scale (le_of_equivalent
      (FiniteRatio.abs_of_nonneg (FiniteRatio.natDiv_nonneg 1 6)))).same
      (FiniteRatio.zero_mul _) (equivalent_refl _)
  real_semilinear_constant (w := fun _ => zero) (f := fun _ _ x => (x.mul c))
    (FiniteRatio.abs_nonneg c) hh
    (GridScheme.add_nonneg (GridScheme.add_nonneg (GridScheme.add_nonneg (part b) (part b))
      (GridScheme.add_nonneg (part a) (part a))) (le_refl zero))
    (standingWave_samples a b T hh.left) third values still
    (fun _ _ _ _ e _ near => (near.scale (le_refl (c).abs)).same (equivalent_refl _)
      (prove rationalRing rationalRingLaws (.cons e (.cons c.abs (Variables.nil rationalRing)))
          (.mul e0 e1) (.mul e1 e0) rfl))
    first scheme hρ (FiniteRatio.lt_add_of_pos FiniteRatio.zero_lt_one _) n hn j

/-- The numbers computed by the scheme for `v_tt = v_xx + (a² - b²) v` in exact rational arithmetic,
from rational numbers within `2⁻ˢ ≤ h²` of the initial values `sin (a x)`. -/
def standingWaveScheme (a b h : FiniteRatio) : Nat → Int → FiniteRatio :=
  schemeValues h (fun x => (x.mul ((a.mul a).sub (b.mul b))))
    (fun i => (standingWaveValue a b ((ofNat 0).mul h) ((ofInt i).mul h)).approximation
      (dyadicLevel (h.mul h))) (fun _ => zero)

/-- **The worked example.** For all steps with `0 < h ≤ 1` and all grid points of the line with
`t = n h ≤ T` the computed rational number differs from `cos (b t) sin (a x)` by at most
`C(T, L) (1 + L / 2 + W) h²` with `L = |a² - b²|`. -/
theorem standingWave_error_explicit (hh : Lt zero h) (h₁ : Le h one) (n : Nat)
    (hn : Le ((ofNat n).mul h) T) (j : Int) :
    Near (standingWaveValue a b ((ofNat n).mul h) ((ofInt j).mul h)) (standingWaveScheme a b h n j)
      ((semilinearConstant T ((a.mul a).sub (b.mul b)).abs).mul
          (((one.add (((a.mul a).sub (b.mul b)).abs.mul oneHalf)).add (standingWaveWeight a b)).mul
          (h.mul h))) :=
  let H := (h.mul h)
  let δ := dyadic (dyadicLevel H)
  let L := ((a.mul a).sub (b.mul b)).abs
  let W := standingWaveWeight a b
  have exact (x : FiniteRatio) : Le (x.sub x).abs zero :=
    abs_le (le_of_equivalent (prove rationalRing rationalRingLaws (.cons x (Variables.nil
        rationalRing)) (.sub e0 e0) .zero rfl)) (le_of_equivalent (prove rationalRing
        rationalRingLaws (.cons x (Variables.nil rationalRing)) (.neg (.sub e0 e0)) .zero rfl))
  have hT : Le zero T := le_trans (mul_nonneg (GridScheme.ofNat_nonneg n) hh.left) hn
  have hL : Le zero L := FiniteRatio.abs_nonneg _
  have hLhalf : Le zero (L.mul oneHalf) := mul_nonneg hL oneHalf_pos.left
  have level : Le δ H := FiniteRatio.dyadic_dyadicLevel_le (FiniteRatio.mul_pos hh hh)
  have hδ : Le zero δ := (FiniteRatio.dyadic_pos _).left
  have small : Le (h.mul δ) (one.mul H) := le_trans (mul_le_mul_of_nonneg_right hδ h₁)
    (le_trans (le_of_equivalent (prove rationalRing rationalRingLaws (.cons δ (Variables.nil
        rationalRing)) (.mul .one e0) e0 rfl)) (le_trans level (le_of_equivalent
      (prove rationalRing rationalRingLaws (.cons H (Variables.nil rationalRing)) e0 (.mul .one e0)
          rfl))))
  have sum : Le (((((δ.add zero).add (zero.mul h.inv)).add ((h.mul (L.mul δ)).mul oneHalf)).add
      (W.mul (h.mul h))).add (zero.mul (h.inv.mul h.inv))) (((one.add (L.mul oneHalf)).add W).mul
      (h.mul h)) :=
    let I := h.inv
    (le_of_certificate (add_le_add level (mul_le_mul_of_nonneg_left hLhalf small)) (prove
        rationalRing rationalRingLaws (.cons δ (.cons I (.cons h (.cons L (.cons oneHalf (.cons W
        (Variables.nil rationalRing))))))) (.add (.add (.add (.add (.add (.add e0 .zero) (.mul .zero
        e1)) (.mul (.mul e2 (.mul e3 e0)) e4)) (.mul e5 (.mul e2 e2))) (.mul .zero (.mul e1 e1)))
        (.add (.mul e2 e2) (.mul (.mul e3 e4) (.mul .one (.mul e2 e2)))))
        (.add (.mul (.add (.add .one (.mul e3 e4)) e5) (.mul e2 e2)) (.add e0 (.mul (.mul e3 e4)
        (.mul e2 e0)))) rfl))
  (standingWave_error (u := standingWaveScheme a b h) hh (fun _ => near_approximation _ _)
    (fun _ => exact _) (fun _ _ _ => exact _) (le_refl zero) n hn j).weaken
    (mul_le_mul_of_nonneg_left (semilinearConstant_nonneg hT hL) sum)

end Omega.Elementary
