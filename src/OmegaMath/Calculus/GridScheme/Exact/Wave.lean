/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.GridScheme.Exact.Taylor
public import OmegaMath.Calculus.GridScheme.Wave.Residual

/-!
Omega original.

The error of the scheme for `u_tt = u_xx + f(u)` against a solution whose values, derivatives and
forces at the grid points are real numbers. The scheme computes with rational numbers and may round
its first step by `ρ₀` and every later step by `ρ`. The bound contains these two numbers, the errors
`δ₀` and `δ₁` of the initial values and velocities, and the constants of the Taylor bounds.
-/

noncomputable section

@[expose] public section

namespace Omega.GridScheme

open Omega.Polynomial (Variables prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one ofNat dyadic)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans add_congr mul_congr)
open FiniteRatio (le_refl le_trans le_congr add_le_add le_of_equivalent ge_of_equivalent)
open FiniteRatio (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)
open RatioInterval.Sequence (RealNumber)
open RatioInterval.Sequence.RealNumber (Near ring ofRatio near_approximation near_of_dyadic)
open RatioInterval.Sequence.RealNumber (exists_level)

variable {h T P Q K : FiniteRatio} {v g : Nat → Int → RealNumber}
  {p q : Nat → Int → Nat → RealNumber}

/-- Samples `v(n, j)` at the times `n h ≤ T` of a solution of `u_tt = u_xx + f(u)`, as real numbers.
The number `g n j` is the force `f(u)` at the grid point, and `p n j k` and `q n j k` for
`k = 1, 2, 3` are Taylor coefficients in time and place. The Taylor bounds are `P h⁴` and `Q h⁴`,
and the second coefficients satisfy the equation up to `K h²`. -/
structure RealWaveSamples (h T P Q K : FiniteRatio) (v g : Nat → Int → RealNumber)
    (p q : Nat → Int → Nat → RealNumber) : Prop where
  /-- The value one step later. -/
  later : ∀ n : Nat, Le ((ofNat n.succ).mul h) T → ∀ i, TaylorNear h (P.mul (((h.mul h).mul h).mul
      h)) (v n i)
    (p n i Nat.one) (p n i Nat.one.succ) (p n i Nat.one.succ.succ) (v n.succ i)
  /-- The value one step earlier. -/
  earlier : ∀ n : Nat, Le ((ofNat n.succ).mul h) T → ∀ i, TaylorNear h.neg (P.mul (((h.mul h).mul
      h).mul h)) (v n.succ i)
    (p n.succ i Nat.one) (p n.succ i Nat.one.succ) (p n.succ i Nat.one.succ.succ) (v n i)
  /-- The value one place to the right. -/
  right : ∀ n : Nat, Le ((ofNat n).mul h) T → ∀ i, TaylorNear h (Q.mul (((h.mul h).mul h).mul h))
      (v n i)
    (q n i Nat.one) (q n i Nat.one.succ) (q n i Nat.one.succ.succ) (v n ((i.add Int.one)))
  /-- The value one place to the left. -/
  left : ∀ n : Nat, Le ((ofNat n).mul h) T → ∀ i, TaylorNear h.neg (Q.mul (((h.mul h).mul h).mul h))
      (v n i)
    (q n i Nat.one) (q n i Nat.one.succ) (q n i Nat.one.succ.succ) (v n ((i.sub Int.one)))
  /-- The differential equation. -/
  equation : ∀ n : Nat, Le ((ofNat n).mul h) T → ∀ i,
    Near (ring.sub (ring.add (p n i Nat.one.succ) (p n i Nat.one.succ)) (ring.add (ring.add (q n i
        Nat.one.succ) (q n i Nat.one.succ)) (g n i))) zero (K.mul (h.mul h))

/-- The factor of the error `ε` of the approximations in the residual. -/
def residualWeight (h : FiniteRatio) : FiniteRatio :=
  ((((((one.add one).add one).add one).mul (taylorWeight h)).mul (h.inv.mul h.inv)).add
      ((((one.add one).add one).add one).add one))

/-- Rational approximations within `ε` of real samples satisfy the scheme with the approximate
forces up to `h² ((2 P + 2 Q + K) h² + w ε)`, where `w` is `residualWeight h`. -/
theorem RealWaveSamples.residual (d : RealWaveSamples h T P Q K v g p q) (hh : Lt zero h) (m : Nat)
    {n : Nat} (hn : Le ((ofNat n.succ.succ).mul h) T) (j : Int) :
    SemilinearResidual h (((((P.add P).add (Q.add Q)).add K).mul (h.mul h)).add ((residualWeight
        h).mul (dyadic m)))
      (fun n i _ => (g n i).approximation m) (fun n i => (v n i).approximation m) n j :=
  let ε := dyadic m
  let S := taylorWeight h
  let H := h.inv
  let p' := fun k => (p n.succ j k).approximation m
  let q' := fun k => (q n.succ j k).approximation m
  let g' := (g n.succ j).approximation m
  have near (x : RealNumber) : Near x (x.approximation m) ε := near_approximation x m
  have steps := abs_step_le hh.left
  have before : Le ((ofNat n.succ).mul h) T :=
    le_trans (mul_le_mul_of_nonneg_right hh.left (ofNat_le (Nat.le_succ n.succ))) hn
  have unit : Equivalent (h.mul H) one :=
    FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos hh)
  have force : Le (((p' Nat.one.succ).add (p' Nat.one.succ)).sub (((q' Nat.one.succ).add
      (q' Nat.one.succ)).add g')).abs
      ((K.mul (h.mul h)).add (((((one.add one).add one).add one).add one).mul ε)) :=
    abs_le_congr (prove rationalRing rationalRingLaws (.cons (p' Nat.one.succ) (.cons
        (q' Nat.one.succ) (.cons g' (Variables.nil rationalRing)))) (.sub (.sub (.add e0 e0)
        (.add (.add e1 e1) e2)) .zero) (.sub (.add e0 e0) (.add (.add e1 e1) e2)) rfl)
      (le_trans ((((near _).add (near _)).sub (((near _).add (near _)).add (near _))).distance
          (d.equation n.succ before j))
        (le_of_equivalent (prove rationalRing rationalRingLaws (.cons ε (.cons K (.cons h
            (Variables.nil rationalRing)))) (.add (.add (.add e0 e0) (.add (.add e0 e0) e0))
            (.mul e1 (.mul e2 e2))) (.add (.mul e1 (.mul e2 e2)) (.mul (.add (.add (.add (.add .one
            .one) .one) .one) .one) e0)) rfl)))
  semilinear_residual (p₁ := p' Nat.one) (p₂ := p' Nat.one.succ) (p₃ := p' Nat.one.succ.succ)
    (q₁ := q' Nat.one) (q₂ := q' Nat.one.succ) (q₃ := q' Nat.one.succ.succ)
    (And.intro
      ((d.later n.succ hn j).rational steps.left (near _) (near _) (near _) (near _) (near _))
      ((d.earlier n before j).rational steps.right (near _) (near _) (near _) (near _) (near _)))
    (And.intro
      ((d.right n.succ before j).rational steps.left (near _) (near _) (near _) (near _) (near _))
      ((d.left n.succ before j).rational steps.right (near _) (near _) (near _) (near _)
        (near _)))
    force
    (le_of_equivalent
      (eqv_of_certificate (equivalent_symm (mul_congr (mul_congr unit unit) (equivalent_refl
          (((((one.add one).add one).add one).mul S).mul ε)))) (prove rationalRing rationalRingLaws
          (.cons P (.cons h (.cons S (.cons ε (.cons Q (.cons K (.cons H (Variables.nil
          rationalRing)))))))) (.add (.add (.add (.add (.add (.mul e0 (.mul (.mul (.mul e1 e1) e1)
          e1)) (.mul e2 e3)) (.add (.mul e0 (.mul (.mul (.mul e1 e1) e1) e1)) (.mul e2 e3)))
          (.add (.add (.mul e4 (.mul (.mul (.mul e1 e1) e1) e1)) (.mul e2 e3)) (.add (.mul e4
          (.mul (.mul (.mul e1 e1) e1) e1)) (.mul e2 e3)))) (.mul (.mul e1 e1) (.add (.mul e5
          (.mul e1 e1)) (.mul (.add (.add (.add (.add .one .one) .one) .one) .one) e3))))
          (.mul (.mul (.mul e1 e6) (.mul e1 e6)) (.mul (.mul (.add (.add (.add .one .one) .one)
          .one) e2) e3))) (.add (.mul (.mul e1 e1) (.add (.mul (.add (.add (.add e0 e0) (.add e4
          e4)) e5) (.mul e1 e1)) (.mul (.add (.mul (.mul (.add (.add (.add .one .one) .one) .one)
          e2) (.mul e6 e6)) (.add (.add (.add (.add .one .one) .one) .one) .one)) e3)))
          (.mul (.mul .one .one) (.mul (.mul (.add (.add (.add .one .one) .one) .one) e2) e3)))
          rfl))) hh.left

/-- The factor is nonnegative for `h > 0`. -/
theorem residualWeight_nonneg (hh : Lt zero h) : Le zero (residualWeight h) :=
  add_nonneg (mul_nonneg (mul_nonneg (ofNat_nonneg Nat.one.succ.succ.succ)
    (taylorWeight_nonneg hh.left)) (square_nonneg _)) (ofNat_nonneg Nat.one.succ.succ.succ.succ)

/-! ### The error -/

/-- The coefficient `δ₁ + ρ₀ / h + h L δ₀ / 2 + N h²` of the growth function `g₁`. -/
def startRate (h L δ₀ δ₁ ρ₀ N : FiniteRatio) : FiniteRatio :=
  (((δ₁.add (ρ₀.mul h.inv)).add ((h.mul (L.mul δ₀)).mul oneHalf)).add (N.mul (h.mul h)))

/-- The coefficient `(2 P + 2 Q + K) h² + ρ / h²` of the growth function `g₂`. -/
def stepRate (h P Q K ρ : FiniteRatio) : FiniteRatio :=
  (((((P.add P).add (Q.add Q)).add K).mul (h.mul h)).add (ρ.mul (h.inv.mul h.inv)))

variable {L β δ₀ δ₁ N ρ₀ ρ r : FiniteRatio} {M : Nat} {w : Int → FiniteRatio}
  {f : Nat → Int → FiniteRatio → FiniteRatio} {u : Nat → Int → FiniteRatio}

/-- The factor of the error `ε` of the approximations in the initial motion. -/
private def motionWeight (h : FiniteRatio) : FiniteRatio := ((one.add (h.mul oneHalf)).add (h.mul
    h))

/-- The factor of the error `ε` of the approximations in every step. -/
private def sourceWeight (h L : FiniteRatio) : FiniteRatio := (((residualWeight h).add L).add one)

/-- The initial motions of the computed values and of the approximate samples. -/
private theorem real_start_error (d : RealWaveSamples h T P Q K v g p q) (hh : Lt zero h)
    (hL : Le zero L) (one_le : Le ((ofNat Nat.one).mul h) T) (hρ : Le zero ρ) (m : Nat) (i : Int)
    (third : Near (p Nat.zero i Nat.one.succ.succ) zero N)
    (velocity : Near (p Nat.zero i Nat.one) (w i) δ₁)
    (force : Near (g Nat.zero i) (f Nat.zero i (u Nat.zero i)) (L.mul δ₀))
    (first : Le ((u Nat.one i).sub (((((u Nat.zero (i.add Int.one)).add (u Nat.zero (i.sub
        Int.one))).mul oneHalf).add (h.mul (w i))).add (((h.mul h).mul (f Nat.zero i (u Nat.zero
        i))).mul oneHalf))).abs ρ₀) :
    Le ((initialMotion u i).sub (initialMotion (fun n i => (v n i).approximation m) i)).abs
      ((h.mul ((startRate h L δ₀ δ₁ ρ₀ N).add ((motionWeight h).mul (dyadic m)))).add
          (((h.mul h).mul ((stepRate h P Q K ρ).add ((sourceWeight h L).mul (dyadic m)))).mul
          oneHalf)) :=
  let ε := dyadic m
  let S := taylorWeight h
  let H := h.inv
  let p' := fun k => (p Nat.zero i k).approximation m
  let q' := fun k => (q Nat.zero i k).approximation m
  let g' := (g Nat.zero i).approximation m
  let φ := f Nat.zero i (u Nat.zero i)
  let y := (((u Nat.zero (i.add Int.one)).add (u Nat.zero (i.sub Int.one))).mul oneHalf)
  let W := ((((u Nat.one i).sub y).sub (((h.mul h).mul g').mul oneHalf)).mul H)
  have near (x : RealNumber) : Near x (x.approximation m) ε := near_approximation x m
  have steps := abs_step_le hh.left
  have hε : Le zero ε := (FiniteRatio.dyadic_pos m).left
  have hH : Le zero H := FiniteRatio.inv_nonneg hh.left
  have half := oneHalf_pos.left
  have origin : Le ((ofNat Nat.zero).mul h) T :=
    le_trans (mul_le_mul_of_nonneg_right hh.left (ofNat_le (Nat.zero_le Nat.one))) one_le
  have unit : Equivalent (h.mul H) one :=
    FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos hh)
  have equation : Le (((p' Nat.one.succ).add (p' Nat.one.succ)).sub (((q' Nat.one.succ).add
      (q' Nat.one.succ)).add g')).abs ((K.mul (h.mul h)).add (((((one.add one).add one).add one).add
      one).mul ε)) :=
    abs_le_congr (prove rationalRing rationalRingLaws (.cons (p' Nat.one.succ) (.cons
        (q' Nat.one.succ) (.cons g' (Variables.nil rationalRing)))) (.sub (.sub (.add e0 e0)
        (.add (.add e1 e1) e2)) .zero) (.sub (.add e0 e0) (.add (.add e1 e1) e2)) rfl)
      (le_trans ((((near _).add (near _)).sub (((near _).add (near _)).add (near _))).distance
          (d.equation Nat.zero origin i))
        (le_of_equivalent (prove rationalRing rationalRingLaws (.cons ε (.cons K (.cons h
            (Variables.nil rationalRing)))) (.add (.add (.add e0 e0) (.add (.add e0 e0) e0))
            (.mul e1 (.mul e2 e2))) (.add (.mul e1 (.mul e2 e2)) (.mul (.add (.add (.add (.add .one
            .one) .one) .one) .one) e0)) rfl)))
  have speed : Le (W.sub (p' Nat.one)).abs
      (((H.mul ρ₀).add (ε.add δ₁)).add ((h.mul oneHalf).mul (ε.add (L.mul δ₀)))) :=
    abs_le_congr
      (eqv_of_certificate (equivalent_symm (mul_congr unit (equivalent_refl ((w i).add
          ((h.mul oneHalf).mul (φ.sub g')))))) (prove rationalRing rationalRingLaws (.cons H (.cons
          (u Nat.one i) (.cons y (.cons h (.cons (w i) (.cons φ (.cons oneHalf (.cons (p' Nat.one)
          (.cons g' (Variables.nil rationalRing)))))))))) (.add (.sub (.sub (.mul e0 (.sub e1
          (.add (.add e2 (.mul e3 e4)) (.mul (.mul (.mul e3 e3) e5) e6)))) (.sub e7 e4))
          (.mul (.mul e3 e6) (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))) e5))) (.mul (.mul e3 e0) (.add e4 (.mul (.mul e3 e6) (.sub e5
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))
          (.add (.sub (.mul (.sub (.sub e1 e2) (.mul (.mul (.mul e3 e3)
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))) e6)) e0) e7)
          (.mul .one (.add e4 (.mul (.mul e3 e6) (.sub e5
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))) rfl))
      (abs_sub_le (abs_sub_le (abs_mul_le hH first) ((near _).distance velocity))
        (abs_mul_le (mul_nonneg hh.left half) ((near _).distance force)))
  have size : Le (p' Nat.one.succ.succ).abs (ε.add N) :=
    abs_le_congr (prove rationalRing rationalRingLaws (.cons (p' Nat.one.succ.succ) (Variables.nil
        rationalRing)) (.sub e0 .zero) e0 rfl)
      ((near _).distance third)
  have zero_le {x : FiniteRatio} : Le (x.sub x).abs zero :=
    le_of_equivalent (equivalent_trans (FiniteRatio.abs_congr (prove rationalRing rationalRingLaws
        (.cons x (Variables.nil rationalRing)) (.sub e0 e0) .zero rfl))
      (FiniteRatio.abs_of_nonneg (le_refl zero)))
  le_trans (start_error (f := fun _ _ _ => g') (w := fun _ => W) (lam := zero)
      (v := fun n i => (v n i).approximation m)
      (p₁ := p' Nat.one) (p₂ := p' Nat.one.succ) (p₃ := p' Nat.one.succ.succ)
      (q₁ := q' Nat.one) (q₂ := q' Nat.one.succ) (q₃ := q' Nat.one.succ.succ) hh.left
      (eqv_of_certificate (equivalent_symm (mul_congr unit (equivalent_refl (((u Nat.one i).sub
          y).sub (((h.mul h).mul g').mul oneHalf))))) (prove rationalRing rationalRingLaws (.cons
          (u Nat.one i) (.cons h (.cons H (.cons y (.cons g' (.cons oneHalf (Variables.nil
          rationalRing))))))) (.add e0 (.mul (.mul e1 e2) (.sub (.sub e0 e3) (.mul (.mul (.mul e1
          e1) e4) e5)))) (.add (.add (.add e3 (.mul e1 (.mul (.sub (.sub e0 e3) (.mul (.mul (.mul e1
          e1) e4) e5)) e2))) (.mul (.mul (.mul e1 e1) e4) e5)) (.mul .one (.sub (.sub e0 e3)
          (.mul (.mul (.mul e1 e1) e4) e5)))) rfl))
      ((d.later Nat.zero one_le i).rational steps.left (near _) (near _) (near _) (near _) (near _))
      (And.intro
        ((d.right Nat.zero origin i).rational steps.left (near _) (near _) (near _) (near _)
          (near _))
        ((d.left Nat.zero origin i).rational steps.right (near _) (near _) (near _) (near _)
          (near _)))
      equation speed zero_le size)
    (le_of_certificate (add_le_add (le_of_equivalent (equivalent_symm (mul_congr (mul_congr unit
        unit) (equivalent_refl ((((((one.add one).add one).add one).mul S).mul ε).mul oneHalf)))))
        (add_le_add (mul_nonneg (mul_nonneg (square_nonneg (h.mul H)) hρ) half) (add_le_add
        (mul_nonneg (mul_nonneg (square_nonneg h) (mul_nonneg hL hε)) half) (mul_nonneg (mul_nonneg
        (square_nonneg h) hε) half)))) (prove rationalRing rationalRingLaws (.cons h (.cons H (.cons
        ρ₀ (.cons ε (.cons δ₁ (.cons oneHalf (.cons L (.cons δ₀ (.cons N (.cons P (.cons S (.cons Q
        (.cons K (.cons ρ (Variables.nil rationalRing))))))))))))))) (.add (.add (.mul e0
        (.add (.add (.add (.add (.mul e1 e2) (.add e3 e4)) (.mul (.mul e0 e5) (.add e3 (.mul e6
        e7)))) (.mul (.mul e0 .zero) e5)) (.mul (.add e3
        (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))) (.mul e0
        e0)))) (.mul (.add (.add (.add
        (.add (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
        .zero)))))))))) (.mul (.mul (.mul e0 e0) e0) e0))
        (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
        .zero))))))))))) e3)) (.add
        (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
        (.mul (.mul (.mul e0 e0) e0) e0))
        (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
        .zero))))))))))) e3))) (.add
        (.add (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
        (.succ .zero)))))))))))) (.mul (.mul (.mul e0 e0) e0) e0))
        (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
        .zero))))))))))) e3)) (.add
        (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
        .zero)))))))))))) (.mul (.mul (.mul e0 e0) e0) e0))
        (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
        .zero))))))))))) e3)))) (.mul (.mul e0 e0)
        (.add (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
        (.succ (.succ .zero))))))))))))) (.mul e0 e0)) (.mul (.add (.add (.add (.add .one .one)
        .one) .one) .one) e3)))) e5)) (.add (.mul (.mul (.mul e0 e1) (.mul e0 e1))
        (.mul (.mul (.mul (.add (.add (.add .one .one) .one) .one)
        (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
        .zero)))))))))))) e3) e5)) (.add (.mul (.mul (.mul (.mul e0 e1) (.mul e0 e1))
        (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
        (.succ .zero))))))))))))))) e5) (.add (.mul (.mul (.mul e0 e0) (.mul e6 e3)) e5)
        (.mul (.mul (.mul e0 e0) e3) e5))))) (.add (.add (.mul e0
        (.add (.add (.add (.add e4 (.mul e2 e1)) (.mul (.mul e0 (.mul e6 e7)) e5))
        (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) (.mul e0
        e0))) (.mul (.add (.add .one (.mul e0 e5)) (.mul e0 e0)) e3))) (.mul (.mul (.mul e0 e0)
        (.add (.add (.mul (.add (.add
        (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
        (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
        (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
        .zero)))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
        (.succ (.succ .zero))))))))))))))
        (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
        .zero)))))))))))))) (.mul e0 e0))
        (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
        (.succ (.succ .zero)))))))))))))) (.mul e1 e1)))
        (.mul (.add (.add (.add (.mul (.mul (.add (.add (.add .one .one) .one) .one)
        (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
        .zero)))))))))))) (.mul e1 e1)) (.add (.add (.add (.add .one .one) .one) .one) .one)) e6)
        .one) e3))) e5)) (.add (.mul (.mul .one .one) (.mul (.mul (.mul (.add (.add (.add .one .one)
        .one) .one) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
        .zero)))))))))))) e3) e5)) (.add .zero (.add .zero .zero)))) rfl))

/-- **Error of the semilinear scheme for a solution with real values.** Let `v` be the samples of a
solution with the forces `g`, the Taylor bounds `P h⁴` and `Q h⁴`, the equation up to `K h²`, and
the bound `N` of the third coefficient in time at time zero. Let the rational numbers `u` be
computed with a rounding error of at most `ρ₀` in the first step and `ρ` in every later step, from
initial values and velocities with errors of at most `δ₀` and `δ₁`. Then `u(n, j)` is within
`δ₀ g₀(t) + (δ₁ + ρ₀ / h + h L δ₀ / 2 + N h²) g₁(t) + ((2 P + 2 Q + K) h² + ρ / h²) g₂(t)` of
`v(n, j)` at the time `t = n h ≤ T`. The computed function `f` has to approximate the force at
rational numbers near the solution with the Lipschitz constant `L`, up to a distance `r` that is
larger than this bound at the time `T`. -/
theorem real_semilinear_convergence (d : GrowthData L β M T) (hh : Lt zero h)
    (nonneg : Le zero (((P.add P).add (Q.add Q)).add K)) (samples : RealWaveSamples h T P Q K v g p
        q)
    (third : ∀ i, Near (p Nat.zero i Nat.one.succ.succ) zero N)
    (values : ∀ i, Near (v Nat.zero i) (u Nat.zero i) δ₀)
    (velocities : ∀ i, Near (p Nat.zero i Nat.one) (w i) δ₁)
    (force : ∀ n : Nat, Le ((ofNat n).mul h) T → ∀ i x e, Le e r → Near (v n i) x e →
      Near (g n i) (f n i x) (L.mul e))
    (first : ∀ i, Le ((u Nat.one i).sub (((((u Nat.zero (i.add Int.one)).add (u Nat.zero (i.sub
        Int.one))).mul oneHalf).add (h.mul (w i))).add (((h.mul h).mul (f Nat.zero i (u Nat.zero
        i))).mul oneHalf))).abs ρ₀)
    (scheme : ∀ n : Nat, Le ((ofNat n.succ.succ).mul h) T → ∀ i,
      Le ((u n.succ.succ i).sub ((((u n.succ (i.add Int.one)).add (u n.succ (i.sub Int.one))).sub
          (u n i)).add ((h.mul h).mul (f n.succ i (u n.succ i))))).abs ρ) (hρ : Le zero ρ)
    (room : Lt (waveGrowth L β M δ₀ (startRate h L δ₀ δ₁ ρ₀ N) (stepRate h P Q K ρ) T) r) :
    ∀ n : Nat, Le ((ofNat n).mul h) T → ∀ j, Near (v n j) (u n j)
      (waveGrowth L β M δ₀ (startRate h L δ₀ δ₁ ρ₀ N) (stepRate h P Q K ρ) ((ofNat n).mul h)) :=
  let b := startRate h L δ₀ δ₁ ρ₀ N
  let τ := stepRate h P Q K ρ
  let c₁ := motionWeight h
  let c₂ := sourceWeight h L
  let H := h.inv
  let y := waveGrowth L β M δ₀ b τ
  let z := waveGrowth L β M one c₁ c₂
  have hL : Le zero L := d.left.left
  have half := oneHalf_pos.left
  have hH : Le zero H := FiniteRatio.inv_nonneg hh.left
  have unit : Equivalent (h.mul H) one :=
    FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos hh)
  have hδ : Le zero δ₀ := (values Int.zero).nonneg
  have hb : Le zero b := add_nonneg (add_nonneg (add_nonneg (velocities Int.zero).nonneg
      (mul_nonneg (nonneg_of_abs_le (first Int.zero)) hH))
      (mul_nonneg (mul_nonneg hh.left (mul_nonneg hL hδ)) half))
    (mul_nonneg (third Int.zero).nonneg (square_nonneg h))
  have hτ : Le zero τ := add_nonneg (mul_nonneg nonneg (square_nonneg h))
    (mul_nonneg hρ (square_nonneg H))
  have h₁ : Le zero c₁ := add_nonneg (add_nonneg FiniteRatio.zero_le_one
    (mul_nonneg hh.left half)) (square_nonneg h)
  have h₂ : Le zero c₂ :=
    add_nonneg (add_nonneg (residualWeight_nonneg hh) hL) FiniteRatio.zero_le_one
  have hz {t : FiniteRatio} (ht : Le zero t) : Le zero (z t) :=
    le_of_certificate (add_le_add (le_waveGrowth d FiniteRatio.zero_le_one h₁ h₂ ht) (add_le_add
        FiniteRatio.zero_le_one (add_le_add (mul_nonneg h₁ ht) (mul_nonneg h₂ (mul_nonneg
        (square_nonneg t) half))))) (prove rationalRing rationalRingLaws (.cons (z t) (.cons c₁
        (.cons t (.cons c₂ (.cons oneHalf (Variables.nil rationalRing)))))) (.add .zero (.add e0
        (.add .one (.add (.mul e1 e2) (.mul e3 (.mul (.mul e2 e2) e4)))))) (.add e0
        (.add (.add (.add .one (.mul e1 e2)) (.mul e3 (.mul (.mul e2 e2) e4))) (.add .zero
        (.add .zero .zero)))) rfl)
  have split (ε t : FiniteRatio) :
      Equivalent (waveGrowth L β M (δ₀.add (one.mul ε)) (b.add (c₁.mul ε)) (τ.add (c₂.mul ε)) t)
          ((y t).add ((z t).mul ε)) :=
    let g₀ := growth L β M Nat.zero t
    let g₁ := growth L β M Nat.one t
    let g₂ := growth L β M Nat.one.succ t
    (prove rationalRing rationalRingLaws (.cons δ₀ (.cons ε (.cons g₀ (.cons b (.cons c₁ (.cons g₁
        (.cons τ (.cons c₂ (.cons g₂ (Variables.nil rationalRing))))))))))
        (.add (.add (.mul (.add e0 (.mul .one e1)) e2) (.mul (.add e3 (.mul e4 e1)) e5))
        (.mul (.add e6 (.mul e7 e1))
        (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
        (.add (.add (.add (.mul e0 e2) (.mul e3 e5)) (.mul e6
        (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
        (.mul (.add (.add (.mul .one e2) (.mul e4 e5)) (.mul e7
        (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))) e1)) rfl)
  fun n => Nat.casesOn (motive := fun n => Le ((ofNat n).mul h) T → ∀ j,
      Near (v n j) (u n j) (y ((ofNat n).mul h))) n
    (fun _ j =>
      let t := ((ofNat Nat.zero).mul h)
      have ht : Le zero t := mul_nonneg (ofNat_nonneg Nat.zero) hh.left
      (values j).weaken (le_of_certificate (add_le_add (le_waveGrowth d hδ hb hτ ht) (add_le_add
          (mul_nonneg hb ht) (mul_nonneg hτ (mul_nonneg (square_nonneg t) half)))) (prove
          rationalRing rationalRingLaws (.cons δ₀ (.cons (y t) (.cons b (.cons t (.cons τ (.cons
          oneHalf (Variables.nil rationalRing))))))) (.add e0 (.add e1 (.add (.mul e2 e3) (.mul e4
          (.mul (.mul e3 e3) e5))))) (.add e1 (.add (.add (.add e0 (.mul e2 e3)) (.mul e4
          (.mul (.mul e3 e3) e5))) (.add .zero .zero))) rfl)))
    (fun l hl j =>
    let n := l.succ
    have hn : Le ((ofNat n).mul h) T := hl
    have one_le : Le ((ofNat Nat.one).mul h) T := le_trans
      (mul_le_mul_of_nonneg_right hh.left (ofNat_le (Nat.succ_le_succ (Nat.zero_le l)))) hl
    have origin : Le ((ofNat Nat.zero).mul h) T := le_trans
      (mul_le_mul_of_nonneg_right hh.left (ofNat_le (Nat.zero_le Nat.one))) one_le
    have hT : Le zero T := le_trans (mul_nonneg (ofNat_nonneg n) hh.left) hn
    have hzT : Le zero ((z T).add one) := add_nonneg (hz hT) FiniteRatio.zero_le_one
    (exists_level hzT (FiniteRatio.sub_pos_iff.mpr room)).elim (fun m₀ small =>
      let t := ((ofNat n).mul h)
      have ht : Le zero t := mul_nonneg (ofNat_nonneg n) hh.left
      near_of_dyadic (K := ((z t).add one)) m₀ (add_nonneg (hz ht) FiniteRatio.zero_le_one)
        (fun m hm =>
          let ε := dyadic m
          let v' := fun n i => (v n i).approximation m
          let e := fun n i => ((u n i).sub (v' n i))
          let s := fun (n : Nat) i => ((e n.succ i).sub (((e n (i.add Int.one)).add
              (e n (i.sub Int.one))).sub (e n.pred i)))
          have hε : Le zero ε := (FiniteRatio.dyadic_pos m).left
          have near (x : RealNumber) : Near x (x.approximation m) ε := near_approximation x m
          have inside : Le (((y T).add ((z T).mul ε)).add ε) r :=
            le_of_certificate (small m hm) (prove rationalRing rationalRingLaws (.cons (y T) (.cons
                (z T) (.cons ε (.cons r (Variables.nil rationalRing))))) (.add (.add (.add e0
                (.mul e1 e2)) e2) (.sub e3 e0)) (.add e3 (.mul (.add e1 .one) e2)) rfl)
          have atT : Le δ₀ r := le_of_certificate (add_le_add room.left (add_le_add (le_waveGrowth d
              hδ hb hτ hT) (add_le_add (mul_nonneg hb hT) (mul_nonneg hτ (mul_nonneg (square_nonneg
              T) half))))) (prove rationalRing rationalRingLaws (.cons δ₀ (.cons r (.cons (y T)
              (.cons b (.cons T (.cons τ (.cons oneHalf (Variables.nil rationalRing)))))))) (.add e0
              (.add e1 (.add e2 (.add (.mul e3 e4) (.mul e5 (.mul (.mul e4 e4) e6)))))) (.add e1
              (.add e2 (.add (.add (.add e0 (.mul e3 e4)) (.mul e5 (.mul (.mul e4 e4) e6)))
              (.add .zero .zero)))) rfl)
          have bound : Le ((u n j).sub (v' n j)).abs ((y t).add ((z t).mul ε)) :=
            le_trans (wave_growth_bound (e := e) (s := s) (a := (δ₀.add (one.mul ε)))
                (b := (b.add (c₁.mul ε))) (τ := (τ.add (c₂.mul ε))) d hh.left
                (add_nonneg hb (mul_nonneg h₁ hε)) (add_nonneg hτ (mul_nonneg h₂ hε))
                (fun k _ i =>
                  prove rationalRing rationalRingLaws (.cons (e k.succ.succ i) (.cons (e k.succ
                      (i.add Int.one)) (.cons (e k.succ (i.sub Int.one)) (.cons (e k i)
                      (Variables.nil rationalRing))))) e0 (.add (.sub (.add e1 e2) e3) (.sub e0
                      (.sub (.add e1 e2) e3))) rfl)
                (fun i => abs_le_congr
                  (prove rationalRing rationalRingLaws (.cons (v' Nat.zero i) (.cons (u Nat.zero i)
                      (Variables.nil rationalRing))) (.neg (.sub e0 e1)) (.sub e1 e0) rfl)
                  (le_trans (abs_neg_le ((near _).distance (values i)))
                    (le_of_equivalent (prove rationalRing rationalRingLaws (.cons ε (.cons δ₀
                        (Variables.nil rationalRing))) (.add e0 e1) (.add e1 (.mul .one e0)) rfl))))
                (fun i => abs_le_congr
                  (prove rationalRing rationalRingLaws (.cons (u Nat.one i) (.cons (u Nat.zero
                      (i.add Int.one)) (.cons (u Nat.zero (i.sub Int.one)) (.cons oneHalf (.cons
                      (v' Nat.one i) (.cons (v' Nat.zero (i.add Int.one)) (.cons (v' Nat.zero (i.sub
                      Int.one)) (Variables.nil rationalRing)))))))) (.sub (.sub e0 (.mul (.add e1
                      e2) e3)) (.sub e4 (.mul (.add e5 e6) e3))) (.sub (.sub e0 e4)
                      (.mul (.add (.sub e1 e5) (.sub e2 e6)) e3)) rfl)
                  (real_start_error samples hh hL one_le hρ m i (third i) (velocities i)
                    (force Nat.zero origin i (u Nat.zero i) δ₀ atT (values i)) (first i)))
                (fun k hk i close =>
                  let E := ((u k.succ i).sub (v' k.succ i)).abs
                  let φ := f k.succ i (u k.succ i)
                  let g' := (g k.succ i).approximation m
                  let a := ((((P.add P).add (Q.add Q)).add K).mul (h.mul h))
                  let ω := residualWeight h
                  have hk' : Le ((ofNat k.succ).mul h) T := le_trans (mul_le_mul_of_nonneg_right
                    hh.left (ofNat_le (Nat.le_succ k.succ))) hk
                  have small : Le (ε.add E) r := le_of_certificate (add_le_add (le_trans close
                      (le_of_equivalent (split ε T))) inside) (prove rationalRing rationalRingLaws
                      (.cons ε (.cons E (.cons (y T) (.cons (z T) (.cons r (Variables.nil
                      rationalRing)))))) (.add (.add e0 e1) (.add (.add e2 (.mul e3 e0)) e4))
                      (.add e4 (.add e1 (.add (.add e2 (.mul e3 e0)) e0))) rfl)
                  have hE : Le ((v' k.succ i).sub (u k.succ i)).abs E := abs_le_congr
                    (prove rationalRing rationalRingLaws (.cons (u k.succ i) (.cons (v' k.succ i)
                        (Variables.nil rationalRing))) (.neg (.sub e0 e1)) (.sub e1 e0) rfl)
                    (abs_neg_le (le_refl E))
                  have here := force k.succ hk' i (u k.succ i) (ε.add E) small
                    ((near (v k.succ i)).move hE)
                  abs_le_congr
                    (prove rationalRing rationalRingLaws (.cons (u k.succ.succ i) (.cons (u k.succ
                        (i.add Int.one)) (.cons (u k.succ (i.sub Int.one)) (.cons (u k i) (.cons h
                        (.cons φ (.cons (v' k.succ.succ i) (.cons (v' k.succ (i.add Int.one)) (.cons
                        (v' k.succ (i.sub Int.one)) (.cons (v' k i) (.cons g' (Variables.nil
                        rationalRing)))))))))))) (.sub (.sub (.sub e0 (.add (.sub (.add e1 e2) e3)
                        (.mul (.mul e4 e4) e5))) (.sub e6 (.add (.sub (.add e7
                        (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
                        .zero)))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ
                        (.succ (.succ .zero))))))))))) (.mul (.mul e4 e4)
                        (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
                        .zero))))))))))))))) (.mul (.mul e4 e4)
                        (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
                        (.succ .zero))))))))))) e5))) (.sub (.sub e0 e6) (.sub (.add (.sub e1 e7)
                        (.sub e2 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
                        .zero))))))))))) (.sub e3
                        (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
                        .zero))))))))))))) rfl)
                    (le_trans (abs_sub_le (abs_sub_le (scheme k hk i)
                          (samples.residual hh m hk i))
                        (abs_mul_le (square_nonneg h) ((near _).distance here)))
                      (le_of_equivalent
                        (eqv_of_certificate (equivalent_symm (mul_congr (mul_congr unit unit)
                            (equivalent_refl ρ))) (prove rationalRing rationalRingLaws (.cons ρ
                            (.cons h (.cons a (.cons ω (.cons ε (.cons L (.cons E (.cons H
                            (Variables.nil rationalRing))))))))) (.add (.add (.add e0 (.mul (.mul e1
                            e1) (.add e2 (.mul e3 e4)))) (.mul (.mul e1 e1) (.add e4 (.mul e5
                            (.add e4 e6))))) (.mul (.mul (.mul e1 e7) (.mul e1 e7)) e0))
                            (.add (.mul (.mul e1 e1) (.add (.mul e5 e6) (.add (.add e2 (.mul e0
                            (.mul e7 e7))) (.mul (.add (.add e3 e5) .one) e4)))) (.mul (.mul .one
                            .one) e0)) rfl)))))
                n hn j)
              (le_of_equivalent (split ε t))
          ((near (v n j)).move (f := ((y t).add ((z t).mul ε)))
            (abs_le_congr (prove rationalRing rationalRingLaws (.cons (u n j) (.cons (v' n j)
                (Variables.nil rationalRing))) (.neg (.sub e0 e1)) (.sub e1 e0) rfl) (abs_neg_le
                bound))).same
            (equivalent_refl _) (prove rationalRing rationalRingLaws (.cons ε (.cons (y t) (.cons
                (z t) (Variables.nil rationalRing)))) (.add e0 (.add e1 (.mul e2 e0))) (.add e1
                (.mul (.add e2 .one) e0)) rfl))))

/-- The constant `C(T, L)` is nonnegative. -/
theorem semilinearConstant_nonneg {T L : FiniteRatio} (hT : Le zero T) (hL : Le zero L) :
    Le zero (semilinearConstant T L) :=
  le_trans (growth_nonneg hL (ofNat_nonneg Nat.one.succ) hT Nat.zero)
    (FiniteRatio.le_max_left _ _)

/-- The bound `C(T, L) (δ₀ + δ₁ + ρ₀ / h + h L δ₀ / 2 + A h² + ρ / h²)` of the error, where the
constant `C(T, L)` is `semilinearConstant T L`. -/
def semilinearBound (T L h δ₀ δ₁ ρ₀ ρ A : FiniteRatio) : FiniteRatio :=
  ((semilinearConstant T L).mul (((((δ₀.add δ₁).add (ρ₀.mul h.inv)).add ((h.mul (L.mul δ₀)).mul
      oneHalf)).add (A.mul (h.mul h))).add (ρ.mul (h.inv.mul h.inv))))

/-- **The error with the computed constant.** Under the hypotheses of `real_semilinear_convergence`
the error at all grid points with `n h ≤ T` is at most
`C(T, L) (δ₀ + δ₁ + ρ₀ / h + h L δ₀ / 2 + (N + 2 P + 2 Q + K) h² + ρ / h²)`. The computed function
has to approximate the force at distances from the solution up to a number `r` larger than this
bound. -/
theorem real_semilinear_constant (hL : Le zero L) (hh : Lt zero h)
    (nonneg : Le zero (((P.add P).add (Q.add Q)).add K)) (samples : RealWaveSamples h T P Q K v g p
        q)
    (third : ∀ i, Near (p Nat.zero i Nat.one.succ.succ) zero N)
    (values : ∀ i, Near (v Nat.zero i) (u Nat.zero i) δ₀)
    (velocities : ∀ i, Near (p Nat.zero i Nat.one) (w i) δ₁)
    (force : ∀ n : Nat, Le ((ofNat n).mul h) T → ∀ i x e, Le e r → Near (v n i) x e →
      Near (g n i) (f n i x) (L.mul e))
    (first : ∀ i, Le ((u Nat.one i).sub (((((u Nat.zero (i.add Int.one)).add (u Nat.zero (i.sub
        Int.one))).mul oneHalf).add (h.mul (w i))).add (((h.mul h).mul (f Nat.zero i (u Nat.zero
        i))).mul oneHalf))).abs ρ₀)
    (scheme : ∀ n : Nat, Le ((ofNat n.succ.succ).mul h) T → ∀ i,
      Le ((u n.succ.succ i).sub ((((u n.succ (i.add Int.one)).add (u n.succ (i.sub Int.one))).sub
          (u n i)).add ((h.mul h).mul (f n.succ i (u n.succ i))))).abs ρ) (hρ : Le zero ρ)
    (room : Lt (semilinearBound T L h δ₀ δ₁ ρ₀ ρ (N.add (((P.add P).add (Q.add Q)).add K))) r)
        (n : Nat)
    (hn : Le ((ofNat n).mul h) T) (j : Int) : Near (v n j) (u n j)
      (semilinearBound T L h δ₀ δ₁ ρ₀ ρ (N.add (((P.add P).add (Q.add Q)).add K))) :=
  let H := h.inv
  let b := startRate h L δ₀ δ₁ ρ₀ N
  let τ := stepRate h P Q K ρ
  let M := wholePart (L.mul (T.mul T))
  have d := growthData_wholePart hL T
  have hH : Le zero H := FiniteRatio.inv_nonneg hh.left
  have hδ : Le zero δ₀ := (values Int.zero).nonneg
  have hb : Le zero b := add_nonneg (add_nonneg (add_nonneg (velocities Int.zero).nonneg
      (mul_nonneg (nonneg_of_abs_le (first Int.zero)) hH))
      (mul_nonneg (mul_nonneg hh.left (mul_nonneg hL hδ)) oneHalf_pos.left))
    (mul_nonneg (third Int.zero).nonneg (square_nonneg h))
  have hτ : Le zero τ := add_nonneg (mul_nonneg nonneg (square_nonneg h))
    (mul_nonneg hρ (square_nonneg H))
  have ht : Le zero ((ofNat n).mul h) := mul_nonneg (ofNat_nonneg n) hh.left
  have largest : Le (waveGrowth L two M δ₀ b τ T)
      (semilinearBound T L h δ₀ δ₁ ρ₀ ρ (N.add (((P.add P).add (Q.add Q)).add K))) :=
    le_trans (waveGrowth_le hδ hb hτ) (le_of_equivalent
      (prove rationalRing rationalRingLaws (.cons (semilinearConstant T L) (.cons δ₀ (.cons δ₁
          (.cons ρ₀ (.cons H (.cons h (.cons L (.cons oneHalf (.cons N (.cons P (.cons Q (.cons K
          (.cons ρ (Variables.nil rationalRing)))))))))))))) (.mul e0 (.add (.add e1
          (.add (.add (.add e2 (.mul e3 e4)) (.mul (.mul e5 (.mul e6 e1)) e7))
          (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
          (.mul e5 e5)))) (.add (.mul
          (.add (.add (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))))) (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ (.succ .zero)))))))))))
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ (.succ .zero))))))))))))) (.mul e5 e5))
          (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ .zero))))))))))))) (.mul e4 e4))))) (.mul e0 (.add (.add (.add (.add (.add e1 e2)
          (.mul e3 e4)) (.mul (.mul e5 (.mul e6 e1)) e7))
          (.mul (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
          (.add (.add (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))))) (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ (.succ .zero)))))))))))
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ (.succ .zero)))))))))))))) (.mul e5 e5)))
          (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ .zero))))))))))))) (.mul e4 e4)))) rfl))
  (real_semilinear_convergence d hh nonneg samples third values velocities force first scheme hρ
    (FiniteRatio.lt_of_le_of_lt largest room) n hn j).weaken
    (le_trans (waveGrowth_mono d hδ hb hτ ht hn) largest)

end Omega.GridScheme
