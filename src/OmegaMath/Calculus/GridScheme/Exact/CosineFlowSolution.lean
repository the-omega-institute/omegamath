/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.GridScheme.Exact.CosineFlowProfile

/-!
Omega original.

The function `v(t, x) = arsinh (e⁻ᵗ cos x)` solves the curvature flow `v_t (1 + v_x²) = v_xx` of
graphs for `t ≥ 0`. The derivatives are given by difference quotients with explicit errors. The
graph is curved: `2 v_xx² = 1` at `t = 0`, `x = 0`.
-/

noncomputable section

@[expose] public section

namespace Omega.GridScheme

open Omega.Polynomial (Variables prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one natDiv)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval.Sequence (RealNumber)
open RatioInterval.Sequence.RealNumber

/-- The function `v` with the speed `p`, the slope `b` and the second derivative `c` solves the
curvature flow `v_t (1 + v_x²) = v_xx` at the point `(t, x)`, where `t ≥ 0`: the numbers are the
derivatives of `v` in `t` and in `x` and of the slope in `x`, with errors of at most `P k²`, `F h²`
and `N h²` for the increments `k` and `h`, and they satisfy the equation. -/
structure CurvatureSolutionAt (v p b c : FiniteRatio → FiniteRatio → RealNumber)
    (P F N t x : FiniteRatio) : Prop where
  /-- The number `p` is the derivative in `t`. -/
  time : ∀ k, Le zero (t.add k) →
    Near (ring.sub (v (t.add k) x) (ring.add (v t x) (ring.mul (p t x) (ofRatio k)))) zero (P.mul
        (k.mul k))
  /-- The number `b` is the derivative in `x`. -/
  place : ∀ h, Near (ring.sub (v t (x.add h)) (ring.add (v t x) (ring.mul (b t x) (ofRatio h))))
      zero (F.mul (h.mul h))
  /-- The number `c` is the derivative of `b` in `x`. -/
  slope : ∀ h, Near (ring.sub (b t (x.add h)) (ring.add (b t x) (ring.mul (c t x) (ofRatio h))))
      zero (N.mul (h.mul h))
  /-- The differential equation. -/
  equation : Equal (ring.mul (p t x) (ring.add ring.one (ring.mul (b t x) (b t x)))) (c t x)

/-- **The differential equation.** The function `arsinh (e⁻ᵗ cos x)` solves the curvature flow
`v_t (1 + v_x²) = v_xx` at all rational `t ≥ 0` and `x`. -/
theorem cosineFlow_solution {t : FiniteRatio} (ht : Le zero t) (x : FiniteRatio) :
    CurvatureSolutionAt cosineFlow cosineFlowSpeed cosineFlowSlope cosineFlowSecond (natDiv 1 5)
      (natDiv 2 5) one t x :=
  have past {t : FiniteRatio} (ht : Le zero t) : Le t.neg zero := FiniteRatio.neg_nonpos ht
  { time := fun k hk => timeProfile_taylor (past ht) x (prove rationalRing rationalRingLaws (.cons t
      (.cons k (Variables.nil rationalRing))) (.add (.neg e0) (.neg e1)) (.neg (.add e0 e1)) rfl)
      (past hk)
    place := fun h => placeProfile_line (past ht) x h (equivalent_refl _)
    slope := fun h => (placeSlope_line (past ht) x h (equivalent_refl _)).same
      (equivalent_refl zero) (prove rationalRing rationalRingLaws (.cons h (Variables.nil
          rationalRing)) (.mul e0 e0) (.mul .one (.mul e0 e0)) rfl)
    equation := cosineFlow_equation t x }

/-- **The graph is curved.** At `t = 0` and `x = 0` the slope of `arsinh (e⁻ᵗ cos x)` is zero and
twice the square of the second derivative in `x` is one. -/
theorem cosineFlow_curved :
    And (Equal (cosineFlowSlope zero zero) ring.zero)
      (Equal (ring.mul (ring.add ring.one ring.one) (ring.mul (cosineFlowSecond zero zero)
          (cosineFlowSecond zero zero))) ring.one) :=
  have scale := scaleReal_square (cosineWave_bound (FiniteRatio.neg_nonpos (FiniteRatio.le_refl
      zero))
    zero)
  have generic {E C S a : RealNumber} (e : Equal E ring.one) (c : Equal C ring.one)
      (s : Equal S ring.zero) (h : Equal (ring.mul (ring.mul a a) (ring.add ring.one (ring.mul
          (ring.mul E C) (ring.mul E C)))) ring.one) :
      And (Equal (ring.mul (ring.neg (ring.mul E S)) a) ring.zero)
        (Equal (ring.mul (ring.add ring.one ring.one) (ring.mul (profileSecond (ring.mul (ring.mul E
            C) a) (ring.mul (ring.neg (ring.mul E S)) a)) (profileSecond (ring.mul (ring.mul E C) a)
            (ring.mul (ring.neg (ring.mul E S)) a)))) ring.one) :=
    have w : Equal (ring.mul E C) ring.one :=
      ringLaws.trans (ringLaws.mul_congr e c) (ringLaws.mul_one ring.one)
    have flat : Equal (ring.mul (ring.neg (ring.mul E S)) a) ring.zero :=
      ringLaws.trans (ringLaws.mul_congr (ringLaws.neg_congr
        (ringLaws.mul_congr (ringLaws.refl E) s)) (ringLaws.refl a)) (prove ring ringLaws (.cons E
            (.cons a (Variables.nil ring))) (.mul (.neg (.mul e0 .zero)) e1) .zero rfl)
    have unit : Equal (ring.mul (ring.mul a a) (ring.add ring.one (ring.mul ring.one ring.one)))
        ring.one :=
      ringLaws.trans (ringLaws.mul_congr (ringLaws.refl (ring.mul a a)) (ringLaws.add_congr
        (ringLaws.refl ring.one) (ringLaws.symm (ringLaws.mul_congr w w)))) h
    have second : Equal (profileSecond (ring.mul (ring.mul E C) a) (ring.mul (ring.neg (ring.mul E
        S)) a)) (ring.neg a) :=
      ringLaws.trans (ringLaws.neg_congr (ringLaws.mul_congr
        (ringLaws.mul_congr w (ringLaws.refl a)) (ringLaws.add_congr (ringLaws.refl ring.one)
          (ringLaws.mul_congr flat flat)))) (prove ring ringLaws (.cons a (Variables.nil ring))
              (.neg (.mul (.mul .one e0) (.add .one (.mul .zero .zero)))) (.neg e0) rfl)
    And.intro flat (ringLaws.trans (ringLaws.mul_congr (ringLaws.refl (ring.add ring.one ring.one))
      (ringLaws.mul_congr second second))
      (ringLaws.trans (prove ring ringLaws (.cons a (Variables.nil ring)) (.mul (.add .one .one)
          (.mul (.neg e0) (.neg e0))) (.mul (.mul e0 e0) (.add .one (.mul .one .one))) rfl) unit))
  generic (expReal_zero rfl) (cosReal_zero (equivalent_refl zero))
    (sinReal_zero (equivalent_refl zero)) scale

end Omega.GridScheme
