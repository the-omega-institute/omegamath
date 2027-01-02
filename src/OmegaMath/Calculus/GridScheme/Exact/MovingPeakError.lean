/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.GridScheme.Exact.MovingPeak

/-!
Omega original.

The error of the scheme for the moving solution `1 / (1 + (a x - b t)²)` of
`v_tt = v_xx + (a² - b²) (8 v³ - 6 v²)`, with errors of the initial data and of every step.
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

/-! ### The error of the scheme -/

/-- The sum `|b|³ + 2 b⁴ + 2 a⁴` of the Taylor constants of the moving solution. -/
def movingPeakWeight (a b : FiniteRatio) : FiniteRatio :=
  (((b.abs.mul b.abs).mul b.abs).add ((((((b.mul b).mul b).mul b).add (((b.mul b).mul b).mul b)).add
      ((((a.mul a).mul a).mul a).add (((a.mul a).mul a).mul a))).add zero))

variable {a b h T L r ρ₀ ρ δ₀ δ₁ : FiniteRatio} {u : Nat → Int → FiniteRatio}
variable {w : Int → FiniteRatio} {f : FiniteRatio → FiniteRatio}

/-- **Error of the scheme for the moving solution.** Let `f` approximate the nonlinear term
`(a² - b²) (8 v³ - 6 v²)` with the Lipschitz constant `L` at distances of at most `r` from the unit
interval. Let `u` be computed with initial values, velocities and steps whose errors are at most
`δ₀`, `δ₁`, `ρ₀` in the first step and `ρ` in every later step. If the bound below is smaller than
`r`, then `u(n, j)` differs from `1 / (1 + (a x - b t)²)` by at most
`C(T, L) (δ₀ + δ₁ + ρ₀ / h + h L δ₀ / 2 + (|b|³ + 2 b⁴ + 2 a⁴) h² + ρ / h²)` at every grid point
with `t = n h ≤ T`. -/
theorem movingPeak_error (hL : Le zero L) (hh : Lt zero h)
    (lipschitz : ∀ x v, Le zero v → Le v one → Le (x.sub v).abs r →
      Le ((f x).sub (peakForce ((a.mul a).sub (b.mul b)) v)).abs (L.mul (x.sub v).abs))
    (values : ∀ i, Le ((movingPeak a b h Nat.zero i).sub (u Nat.zero i)).abs δ₀)
    (velocities : ∀ i, Le (((peakFirst (phase a b h Nat.zero i)).mul b.neg).sub (w i)).abs δ₁)
    (first : ∀ i, Le ((u Nat.one i).sub (((((u Nat.zero (i.add Int.one)).add (u Nat.zero (i.sub
        Int.one))).mul oneHalf).add (h.mul (w i))).add (((h.mul h).mul (f (u Nat.zero i))).mul
        oneHalf))).abs ρ₀)
    (scheme : ∀ n : Nat, Le ((ofNat n.succ.succ).mul h) T → ∀ i,
      Le ((u n.succ.succ i).sub ((((u n.succ (i.add Int.one)).add (u n.succ (i.sub Int.one))).sub
          (u n i)).add ((h.mul h).mul (f (u n.succ i))))).abs ρ) (hρ : Le zero ρ)
    (room : Lt (semilinearBound T L h δ₀ δ₁ ρ₀ ρ (movingPeakWeight a b)) r) (n : Nat)
    (hn : Le ((ofNat n).mul h) T) (j : Int) :
    Le ((movingPeak a b h n j).sub (u n j)).abs
      (semilinearBound T L h δ₀ δ₁ ρ₀ ρ (movingPeakWeight a b)) :=
  have even (c : FiniteRatio) : Le zero (((c.mul c).mul c).mul c) :=
    le_trans (square_nonneg (c.mul c)) (le_of_equivalent (prove rationalRing rationalRingLaws (.cons
        c (Variables.nil rationalRing)) (.mul (.mul e0 e0) (.mul e0 e0)) (.mul (.mul (.mul e0 e0)
        e0) e0) rfl))
  near_ofRatio_iff.mp (real_semilinear_constant (f := fun _ _ => f) hL hh
    (add_nonneg (add_nonneg (add_nonneg (even b) (even b)) (add_nonneg (even a) (even a)))
      (le_refl zero))
    (movingPeak_samples a b h T).real
    (fun i => near_zero_of_exact (near_ofRatio _) (equivalent_refl zero)
      (movingPeak_third b (phase a b h Nat.zero i)))
    (fun i => near_ofRatio_iff.mpr (values i)) (fun i => near_ofRatio_iff.mpr (velocities i))
    (fun n _ i x e he near =>
      let v := movingPeak a b h n i
      have small : Le (x.sub v).abs e := abs_le_congr (prove rationalRing rationalRingLaws (.cons v
          (.cons x (Variables.nil rationalRing))) (.neg (.sub e0 e1)) (.sub e1 e0) rfl)
        (abs_neg_le (near_ofRatio_iff.mp near))
      have bounds := peak_bounds (phase a b h n i)
      near_ofRatio_iff.mpr (abs_le_congr
        (prove rationalRing rationalRingLaws (.cons (f x) (.cons (peakForce ((a.mul a).sub (b.mul
            b)) v) (Variables.nil rationalRing))) (.neg (.sub e0 e1)) (.sub e1 e0) rfl)
        (abs_neg_le (le_trans
          (lipschitz x v bounds.left bounds.right (le_trans small he))
          (mul_le_mul_of_nonneg_left hL small)))))
    first scheme hρ room n hn j)

/-- **All steps, with the value cut off.** If the nonlinear term is computed from the value cut off
at zero and one, the error is at most
`C(T, 12 |a² - b²|) (δ₀ + δ₁ + ρ₀ / h + 6 |a² - b²| h δ₀ + (|b|³ + 2 b⁴ + 2 a⁴) h² + ρ / h²)` for
all steps `h > 0`, at all places of the line and all times up to `T`. -/
theorem movingPeak_error_clamped (hh : Lt zero h)
    (values : ∀ i, Le ((movingPeak a b h Nat.zero i).sub (u Nat.zero i)).abs δ₀)
    (velocities : ∀ i, Le (((peakFirst (phase a b h Nat.zero i)).mul b.neg).sub (w i)).abs δ₁)
    (first : ∀ i, Le ((u Nat.one i).sub (((((u Nat.zero (i.add Int.one)).add (u Nat.zero (i.sub
        Int.one))).mul oneHalf).add (h.mul (w i))).add (((h.mul h).mul (peakForce ((a.mul a).sub
        (b.mul b)) (unitClamp (u Nat.zero i)))).mul oneHalf))).abs ρ₀)
    (scheme : ∀ n : Nat, Le ((ofNat n.succ.succ).mul h) T → ∀ i,
      Le ((u n.succ.succ i).sub ((((u n.succ (i.add Int.one)).add (u n.succ (i.sub Int.one))).sub
          (u n i)).add ((h.mul h).mul (peakForce ((a.mul a).sub (b.mul b)) (unitClamp (u n.succ
          i)))))).abs ρ) (hρ : Le zero ρ)
    (n : Nat) (hn : Le ((ofNat n).mul h) T) (j : Int) :
    Le ((movingPeak a b h n j).sub (u n j)).abs
      (semilinearBound T (((a.mul a).sub (b.mul b)).abs.mul
          (((((((((((one.add one).add one).add one).add one).add one).add one).add one).add one).add
          one).add one).add one)) h δ₀ δ₁ ρ₀ ρ (movingPeakWeight a b)) :=
  movingPeak_error (f := fun x => peakForce ((a.mul a).sub (b.mul b)) (unitClamp x))
    (mul_nonneg (FiniteRatio.abs_nonneg _)
      (ofNat_nonneg Nat.one.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ)) hh
    (fun x _ h₀ h₁ _ => peakForce_clamp h₀ h₁ x) values velocities first scheme hρ
    (FiniteRatio.lt_add_of_pos FiniteRatio.zero_lt_one _) n hn j

/-- Two neighbouring levels of the scheme: the start values and the values after the first step,
then one step of the scheme for every time. -/
def schemeLevels (h : FiniteRatio) (f : FiniteRatio → FiniteRatio) (a w : Int → FiniteRatio)
    (n : Nat) : Prod (Int → FiniteRatio) (Int → FiniteRatio) :=
  Nat.rec (motive := fun _ => Prod (Int → FiniteRatio) (Int → FiniteRatio))
    (Prod.mk a (fun i => (((((a (i.add Int.one)).add (a (i.sub Int.one))).mul oneHalf).add (h.mul
        (w i))).add (((h.mul h).mul (f (a i))).mul oneHalf))))
    (fun _ l => Prod.mk l.snd (fun i => ((((l.snd (i.add Int.one)).add (l.snd (i.sub Int.one))).sub
        (l.fst i)).add ((h.mul h).mul (f (l.snd i)))))) n

/-- The numbers computed by the scheme for `v_tt = v_xx + f(v)` from the initial values `a` and the
initial velocities `w`, in exact rational arithmetic. -/
def schemeValues (h : FiniteRatio) (f : FiniteRatio → FiniteRatio) (a w : Int → FiniteRatio)
    (n : Nat) (i : Int) : FiniteRatio :=
  (schemeLevels h f a w n).fst i

end Omega.GridScheme
