/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.GridScheme.Exact.Near
public import OmegaMath.Calculus.GridScheme.Flow.Curvature

/-!
Omega original.

Rational approximations of the speed of the curvature flow. The speed `2 c / (1 + b²)` changes by at
most `2 |c - c'| + 2 |c'| |b - b'|`, whatever the size of `b` is. A real number `p` with
`p (1 + b²) = 2 c` is therefore near the speed of rational approximations of `b` and `c`, with a
bound that does not depend on `p` and `b`. The second part bounds the growth of polynomials with
nonnegative coefficients under small changes of the arguments.
-/

noncomputable section

@[expose] public section

namespace Omega.GridScheme

open Omega.Polynomial (Variables prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one ofNat dyadic)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans add_congr mul_congr)
open FiniteRatio (le_refl le_trans le_congr add_le_add le_of_equivalent ge_of_equivalent)
open FiniteRatio (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)
open RatioInterval.Sequence (RealNumber Approximates)
open RatioInterval.Sequence.RealNumber (Near ring ofRatio near_approximation near_of_dyadic)
open RatioInterval.Sequence.RealNumber (approximates approximates_add approximates_mul)
open RatioInterval.Sequence.RealNumber (approximates_neg)

/-! ### The speed -/

/-- **The speed is Lipschitz.** The speeds for `(b, c)` and `(b', c')` differ by at most
`2 |c - c'| + 2 |c'| |b - b'|`. -/
theorem curvatureRate_change (b c b' c' : FiniteRatio) :
    Le ((curvatureRate b c).sub (curvatureRate b' c')).abs
      (((c.sub c').abs.add (c.sub c').abs).add ((c'.abs.add c'.abs).mul (b.sub b').abs)) :=
  let x := curvatureRate b c
  let y := curvatureRate b' c'
  let X := (x.sub y).abs
  let C := (c.sub c').abs
  let B := (b.sub b').abs
  let G := c'.abs
  let s := (one.add (b.mul b))
  let s' := (one.add (b'.mul b'))
  have nonneg : Le zero (b.mul b) := square_nonneg b
  have pos : Lt zero s := one_add_square_pos b
  have pos' : Lt zero s' := one_add_square_pos b'
  have absolute {z t : FiniteRatio} (h : Lt zero t) : Equivalent (z.mul t).abs (z.abs.mul t) :=
    equivalent_trans (FiniteRatio.abs_mul z t)
      (mul_congr (equivalent_refl _) (FiniteRatio.abs_of_nonneg h.left))
  have speed : Equivalent (y.abs.mul s') (G.add G) :=
    equivalent_trans (equivalent_symm (absolute pos')) (equivalent_trans
      (FiniteRatio.abs_congr (equivalent_trans (curvatureRate_mul b' c') (prove rationalRing
          rationalRingLaws (.cons c' (Variables.nil rationalRing)) (.add e0 e0) (.mul (.add .one
          .one) e0) rfl)))
      (equivalent_trans (FiniteRatio.abs_mul _ _) (equivalent_trans (mul_congr
        (FiniteRatio.abs_of_nonneg (ofNat_nonneg Nat.one.succ)) (equivalent_refl G))
        (prove rationalRing rationalRingLaws (.cons G (Variables.nil rationalRing)) (.mul (.add .one
            .one) e0) (.add e0 e0) rfl))))
  have sum : Le (b'.add b).abs (s'.mul s) :=
    have q₁ : Le zero ((b'.mul b').mul (b.mul b)) := mul_nonneg (square_nonneg b') nonneg
    have two : Le zero (one.add one) := ofNat_nonneg Nat.one.succ
    FiniteRatio.le_of_mul_le_mul_left (c := (one.add one)) (ofNat_succ_pos Nat.one) (le_trans
      (le_of_equivalent (equivalent_trans (mul_congr (equivalent_symm
        (FiniteRatio.abs_of_nonneg two)) (equivalent_refl _)) (equivalent_symm
          (FiniteRatio.abs_mul (one.add one) (b'.add b)))))
      (abs_le
        (le_of_certificate (add_le_add (square_nonneg (b'.sub one)) (add_le_add (square_nonneg
            (b.sub one)) (add_le_add (square_nonneg b') (add_le_add nonneg (add_le_add q₁ q₁)))))
            (prove rationalRing rationalRingLaws (.cons b' (.cons b (Variables.nil rationalRing)))
            (.add (.mul (.add .one .one) (.add e0 e1)) (.add (.mul (.sub e0 .one) (.sub e0 .one))
            (.add (.mul (.sub e1 .one) (.sub e1 .one)) (.add (.mul e0 e0) (.add (.mul e1 e1)
            (.add (.mul (.mul e0 e0) (.mul e1 e1)) (.mul (.mul e0 e0) (.mul e1 e1))))))))
            (.add (.mul (.add .one .one) (.mul (.add .one (.mul e0 e0)) (.add .one (.mul e1 e1))))
            (.add .zero (.add .zero (.add .zero (.add .zero (.add .zero .zero)))))) rfl))
        (le_of_certificate (add_le_add (square_nonneg (b'.add one)) (add_le_add (square_nonneg
            (b.add one)) (add_le_add (square_nonneg b') (add_le_add nonneg (add_le_add q₁ q₁)))))
            (prove rationalRing rationalRingLaws (.cons b' (.cons b (Variables.nil rationalRing)))
            (.add (.neg (.mul (.add .one .one) (.add e0 e1))) (.add (.mul (.add e0 .one) (.add e0
            .one)) (.add (.mul (.add e1 .one) (.add e1 .one)) (.add (.mul e0 e0) (.add (.mul e1 e1)
            (.add (.mul (.mul e0 e0) (.mul e1 e1)) (.mul (.mul e0 e0) (.mul e1 e1))))))))
            (.add (.mul (.add .one .one) (.mul (.add .one (.mul e0 e0)) (.add .one (.mul e1 e1))))
            (.add .zero (.add .zero (.add .zero (.add .zero (.add .zero .zero)))))) rfl))))
  have product : Le (X.mul s) ((C.add C).add (B.mul ((G.add G).mul s))) :=
    le_trans (ge_of_equivalent (absolute pos)) (abs_le_congr
      (eqv_of_certificate (add_congr (equivalent_symm (curvatureRate_mul b c)) (curvatureRate_mul b'
          c')) (prove rationalRing rationalRingLaws (.cons c (.cons c' (.cons b (.cons b' (.cons y
          (.cons x (Variables.nil rationalRing))))))) (.add (.sub (.add (.sub e0 e1) (.sub e0 e1))
          (.mul (.sub e2 e3) (.mul e4 (.add e3 e2)))) (.add (.mul e5 (.add .one (.mul e2 e2)))
          (.add e1 e1))) (.add (.mul (.sub e5 e4) (.add .one (.mul e2 e2))) (.add (.add e0 e0)
          (.mul e4 (.add .one (.mul e3 e3))))) rfl))
      (abs_sub_le (abs_add_le (le_refl C) (le_refl C)) (abs_mul_le_mul (le_refl B)
        (le_trans (abs_mul_le_mul (le_refl y.abs) sum) (le_of_equivalent (equivalent_trans
          (prove rationalRing rationalRingLaws (.cons y.abs (.cons s' (.cons s (Variables.nil
              rationalRing)))) (.mul e0 (.mul e1 e2)) (.mul (.mul e0 e1) e2) rfl) (mul_congr speed
              (equivalent_refl s))))))))
  FiniteRatio.le_of_mul_le_mul_left pos
    (le_of_certificate (add_le_add product (mul_nonneg (add_nonneg (FiniteRatio.abs_nonneg _)
        (FiniteRatio.abs_nonneg _)) nonneg)) (prove rationalRing rationalRingLaws (.cons b (.cons X
        (.cons C (.cons B (.cons G (Variables.nil rationalRing)))))) (.add (.mul (.add .one (.mul e0
        e0)) e1) (.add (.add (.add e2 e2) (.mul e3 (.mul (.add e4 e4) (.add .one (.mul e0 e0)))))
        (.mul (.add e2 e2) (.mul e0 e0)))) (.add (.mul (.add .one (.mul e0 e0)) (.add (.add e2 e2)
        (.mul (.add e4 e4) e3))) (.add (.mul e1 (.add .one (.mul e0 e0))) .zero)) rfl))

/-- **Approximation of the speed.** Let `p (1 + b²) = 2 c` hold for real numbers. If `b'` and `c'`
are within `ε` and `ε'` of `b` and `c`, the rational speed for `b'` and `c'` is within
`2 ε' + 2 |c'| ε` of `p`. -/
theorem near_curvatureRate {p b c : RealNumber} {b' c' ε ε' : FiniteRatio}
    (equation : Near (ring.sub (ring.mul p (ring.add ring.one (ring.mul b b))) (ring.add c c)) zero
        zero) (hb : Near b b' ε) (hc : Near c c' ε') :
    Near p (curvatureRate b' c') ((ε'.add ε').add ((c'.abs.add c'.abs).mul ε)) :=
  let G := c'.abs
  have hG : Le zero G := FiniteRatio.abs_nonneg c'
  have hK : Le zero ((((one.add one).add one).add one).add (G.add G)) :=
    add_nonneg (ofNat_nonneg Nat.one.succ.succ.succ) (add_nonneg hG hG)
  have unit := Approximates.const one
  have equal : Approximates (fun n =>
      (((p.approximation n).mul (one.add ((b.approximation n).mul (b.approximation n)))).add
          ((c.approximation n).add (c.approximation n)).neg))
      (ring.sub (ring.mul p (ring.add ring.one (ring.mul b b))) (ring.add c c)).val :=
    approximates_add (approximates_mul (approximates p) (approximates_add (x := ring.one) unit
      (approximates_mul (approximates b) (approximates b))))
      (approximates_neg (approximates_add (approximates c) (approximates c)))
  near_of_dyadic (K := ((((one.add one).add one).add one).add (G.add G))) Nat.zero hK (fun m _ =>
    (Near.approximates equation equal m).elim (fun N hN =>
      let n := Nat.max N m
      let δ := dyadic m
      let P := p.approximation n
      let B := b.approximation n
      let C := c.approximation n
      have fine : Le (dyadic n) δ := FiniteRatio.dyadic_le_iff.mpr (Nat.le_max_right N m)
      have rate : Le (P.sub (curvatureRate B C)).abs δ := curvatureRate_near
        (abs_le_congr (prove rationalRing rationalRingLaws (.cons P (.cons B (.cons C (Variables.nil
            rationalRing)))) (.sub (.add (.mul e0 (.add .one (.mul e1 e1))) (.neg (.add e2 e2)))
            .zero) (.sub (.mul e0 (.add .one (.mul e1 e1))) (.add e2 e2)) rfl)
          (le_trans (hN n (Nat.le_max_left N m)) (le_of_equivalent (prove rationalRing
              rationalRingLaws (.cons δ (Variables.nil rationalRing)) (.add .zero e0) e0 rfl))))
      have dB : Le (B.sub b').abs (δ.add ε) :=
        ((near_approximation b n).weaken fine).distance hb
      have dC : Le (C.sub c').abs (δ.add ε') :=
        ((near_approximation c n).weaken fine).distance hc
      have change : Le ((curvatureRate B C).sub (curvatureRate b' c')).abs
          (((δ.add ε').add (δ.add ε')).add ((G.add G).mul (δ.add ε))) :=
        le_trans (curvatureRate_change B C b' c') (add_le_add (add_le_add dC dC)
          (mul_le_mul_of_nonneg_left (add_nonneg hG hG) dB))
      (((near_approximation p n).weaken fine).move (abs_le_congr
        (prove rationalRing rationalRingLaws (.cons P (.cons (curvatureRate B C) (.cons
            (curvatureRate b' c') (Variables.nil rationalRing)))) (.add (.sub e0 e1) (.sub e1 e2))
            (.sub e0 e2) rfl) (abs_add_le rate change))).same (equivalent_refl _)
        (prove rationalRing rationalRingLaws (.cons δ (.cons ε' (.cons G (.cons ε (Variables.nil
            rationalRing))))) (.add e0 (.add e0 (.add (.add (.add e0 e1) (.add e0 e1))
            (.mul (.add e2 e2) (.add e0 e3))))) (.add (.add (.add e1 e1) (.mul (.add e2 e2) e3))
            (.mul (.add (.add (.add (.add .one .one) .one) .one) (.add e2 e2)) e0)) rfl)))

/-! ### Small changes of the arguments of a polynomial -/

/-- The numbers `a`, `a'` and `α` are nonnegative and `a' ≤ a + α ε`. -/
def Rises (ε a a' α : FiniteRatio) : Prop :=
  And (And (Le zero a) (And (Le zero a') (Le zero α))) (Le a' (a.add (α.mul ε)))

variable {ε a a' b b' α β : FiniteRatio}

/-- A nonnegative number does not rise. -/
theorem rises_const (h : Le zero a) : Rises ε a a zero :=
  And.intro (And.intro h (And.intro h (le_refl zero))) (le_of_equivalent (prove rationalRing
      rationalRingLaws (.cons a (.cons ε (Variables.nil rationalRing))) e0 (.add e0 (.mul .zero e1))
      rfl))

/-- The bounds of sums add up. -/
theorem Rises.add (h : Rises ε a a' α) (g : Rises ε b b' β) :
    Rises ε (a.add b) (a'.add b') (α.add β) :=
  And.intro (And.intro (add_nonneg h.left.left g.left.left)
      (And.intro (add_nonneg h.left.right.left g.left.right.left)
        (add_nonneg h.left.right.right g.left.right.right)))
    (le_of_certificate (add_le_add h.right g.right) (prove rationalRing rationalRingLaws (.cons a'
        (.cons b' (.cons a (.cons α (.cons ε (.cons b (.cons β (Variables.nil rationalRing))))))))
        (.add (.add e0 e1) (.add (.add e2 (.mul e3 e4)) (.add e5 (.mul e6 e4))))
        (.add (.add (.add e2 e5) (.mul (.add e3 e6) e4)) (.add e0 e1)) rfl))

/-- For `ε ≤ 1` a product rises by at most `(a β + α b + α β) ε`. -/
theorem Rises.mul (hε : Le zero ε) (le_one : Le ε one) (h : Rises ε a a' α)
    (g : Rises ε b b' β) : Rises ε (a.mul b) (a'.mul b') (((a.mul β).add (α.mul b)).add (α.mul β))
        :=
  have ha := h.left.left
  have hb := g.left.left
  have hα := h.left.right.right
  have hβ := g.left.right.right
  And.intro (And.intro (mul_nonneg ha hb)
      (And.intro (mul_nonneg h.left.right.left g.left.right.left)
        (add_nonneg (add_nonneg (mul_nonneg ha hβ) (mul_nonneg hα hb)) (mul_nonneg hα hβ))))
    (le_trans (FiniteRatio.mul_le_mul h.right g.right g.left.right.left
        (add_nonneg ha (mul_nonneg hα hε)))
      (le_of_certificate (mul_le_mul_of_nonneg_left (mul_nonneg (mul_nonneg hα hβ) hε) le_one)
          (prove rationalRing rationalRingLaws (.cons a (.cons α (.cons ε (.cons b (.cons β
          (Variables.nil rationalRing)))))) (.add (.mul (.add e0 (.mul e1 e2)) (.add e3 (.mul e4
          e2))) (.mul (.mul (.mul e1 e4) e2) .one)) (.add (.add (.mul e0 e3)
          (.mul (.add (.add (.mul e0 e4) (.mul e1 e3)) (.mul e1 e4)) e2)) (.mul (.mul (.mul e1 e4)
          e2) e2)) rfl)))

end Omega.GridScheme
