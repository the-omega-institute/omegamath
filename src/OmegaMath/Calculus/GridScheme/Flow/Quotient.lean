/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.GridScheme.Flow.Arctangent

/-!
Omega original.

Let `A` have the increments of the arctangent within `η`. Consider the difference of its values at
two neighbouring slopes of a curve on a grid with the step `h`. If the coefficient `p` satisfies
`p (1 + f²) = 2 c`, where `f` is the first and `2 c` the second derivative, the difference is `h p`
up to a multiple of `h³` and `η`.
-/

noncomputable section

@[expose] public section

namespace Omega.GridScheme

open Omega.Polynomial (Expr Variables prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one ofNat)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans add_congr mul_congr)
open FiniteRatio (le_refl le_trans le_congr add_le_add le_of_equivalent ge_of_equivalent)
open FiniteRatio (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)

/-! ### Rules for absolute values -/

/-- Bounds of two factors multiply. -/
theorem abs_mul_le_mul {x y a b : FiniteRatio} (h : Le x.abs a) (g : Le y.abs b) :
    Le (x.mul y).abs (a.mul b) :=
  le_trans (le_of_equivalent (FiniteRatio.abs_mul x y))
    (FiniteRatio.mul_le_mul h g (FiniteRatio.abs_nonneg y) (nonneg_of_abs_le h))

/-- The square of a number with a bound. -/
theorem square_le {x a : FiniteRatio} (h : Le x.abs a) : Le (x.mul x) (a.mul a) :=
  le_trans (FiniteRatio.le_abs_self _) (abs_mul_le_mul h h)

variable {η x y s f p c d r σ h F S Q G Z : FiniteRatio}
  {A B : FiniteRatio → FiniteRatio}

/-- For a function with a slope of at most `a` the increment is at most `a` times the distance. -/
theorem SlopeWithin.abs_le {a Δ : FiniteRatio} (hA : SlopeWithin a A) (l : Le (y.sub x).abs Δ) :
    Le ((A y).sub (A x)).abs (a.mul Δ) :=
  have nonneg := nonneg_of_abs_le l
  GridScheme.abs_le (hA.sub_le nonneg (le_of_abs_le l))
    (le_trans (le_of_equivalent (prove rationalRing rationalRingLaws (.cons (A y) (.cons (A x)
        (Variables.nil rationalRing))) (.neg (.sub e0 e1)) (.sub e1 e0) rfl))
      (hA.sub_le nonneg (le_trans (le_of_equivalent (prove rationalRing rationalRingLaws (.cons x
          (.cons y (Variables.nil rationalRing))) (.sub e0 e1) (.neg (.sub e1 e0)) rfl))
        (neg_le_of_abs_le l))))

/-- Let `A` have the increments of the arctangent within `η`. Its increment between two slopes in
any order differs from the tangent between them by at most `Z³ / 3 + η`, if `Z` bounds the
tangent. -/
theorem ArctanWithin.increment_error (hA : ArctanWithin η A) (hη : Le zero η)
    (positive : Lt zero (one.add (x.mul y))) (hZ : Le (tangentBetween x y).abs Z) :
    Le (((A y).sub (A x)).sub (tangentBetween x y)).abs ((((Z.mul Z).mul Z).mul oneThird).add η) :=
  have cube {z : FiniteRatio} (h₀ : Le zero z) (h : Le z Z) :
      Le (((z.mul z).mul z).mul oneThird) (((Z.mul Z).mul Z).mul oneThird) :=
    have hZ := le_trans h₀ h
    mul_le_mul_of_nonneg_right oneThird_nonneg (FiniteRatio.mul_le_mul
      (FiniteRatio.mul_le_mul h h h₀ hZ) h h₀ (mul_nonneg hZ hZ))
  have hZ3 : Le zero (((Z.mul Z).mul Z).mul oneThird) :=
    have hZ := nonneg_of_abs_le hZ
    mul_nonneg (mul_nonneg (mul_nonneg hZ hZ) hZ) oneThird_nonneg
  (FiniteRatio.le_total x y).elim
    (fun l =>
      let z := tangentBetween x y
      have b := (hA x y l).right positive
      abs_le
        (le_of_certificate (add_le_add b.right hZ3) (prove rationalRing rationalRingLaws (.cons
            (A y) (.cons (A x) (.cons z (.cons η (.cons Z (.cons oneThird (Variables.nil
            rationalRing))))))) (.add (.sub (.sub e0 e1) e2) (.add (.add e2 e3) (.mul (.mul (.mul e4
            e4) e4) e5))) (.add (.add (.mul (.mul (.mul e4 e4) e4) e5) e3) (.add (.sub e0 e1)
            .zero)) rfl))
        (le_of_certificate (add_le_add b.left (add_le_add hη (cube (tangentBetween_nonneg positive
            l) (le_of_abs_le hZ)))) (prove rationalRing rationalRingLaws (.cons (A y) (.cons (A x)
            (.cons z (.cons η (.cons Z (.cons oneThird (Variables.nil rationalRing)))))))
            (.add (.neg (.sub (.sub e0 e1) e2)) (.add (.sub e0 e1) (.add e3 (.mul (.mul (.mul e4 e4)
            e4) e5)))) (.add (.add (.mul (.mul (.mul e4 e4) e4) e5) e3) (.add (.sub e2
            (.mul (.mul (.mul e2 e2) e2) e5)) (.add .zero (.mul (.mul (.mul e2 e2) e2) e5)))) rfl)))
    (fun l =>
      let z := tangentBetween y x
      have positive' : Lt zero (one.add (y.mul x)) :=
        FiniteRatio.lt_congr (equivalent_refl zero) (prove rationalRing rationalRingLaws (.cons x
            (.cons y (Variables.nil rationalRing))) (.add .one (.mul e0 e1)) (.add .one (.mul e1
            e0)) rfl) positive
      have flip : Equivalent (tangentBetween x y) z.neg :=
        equivalent_trans (mul_congr (equivalent_refl (y.sub x))
          (FiniteRatio.inv_congr (prove rationalRing rationalRingLaws (.cons x (.cons y
              (Variables.nil rationalRing))) (.add .one (.mul e0 e1)) (.add .one (.mul e1 e0))
              rfl)))
          (prove rationalRing rationalRingLaws (.cons y (.cons x (.cons (one.add (y.mul x)).inv
              (Variables.nil rationalRing)))) (.mul (.sub e0 e1) e2) (.neg (.mul (.sub e1 e0) e2))
              rfl)
      have small : Le z Z := le_trans (ge_of_equivalent
          (equivalent_trans (FiniteRatio.neg_congr flip) (FiniteRatio.neg_neg z)))
        (neg_le_of_abs_le hZ)
      have b := (hA y x l).right positive'
      abs_le
        (le_of_certificate (add_le_add b.left (add_le_add hη (add_le_add (ge_of_equivalent flip)
            (cube (tangentBetween_nonneg positive' l) small)))) (prove rationalRing rationalRingLaws
            (.cons (A y) (.cons (A x) (.cons (tangentBetween x y) (.cons η (.cons Z (.cons oneThird
            (.cons z (Variables.nil rationalRing)))))))) (.add (.sub (.sub e0 e1) e2) (.add (.sub e1
            e0) (.add e3 (.add e2 (.mul (.mul (.mul e4 e4) e4) e5)))))
            (.add (.add (.mul (.mul (.mul e4 e4) e4) e5) e3) (.add (.sub e6 (.mul (.mul (.mul e6 e6)
            e6) e5)) (.add .zero (.add (.neg e6) (.mul (.mul (.mul e6 e6) e6) e5))))) rfl))
        (le_of_certificate (add_le_add b.right (add_le_add hZ3 (le_of_equivalent flip))) (prove
            rationalRing rationalRingLaws (.cons (A y) (.cons (A x) (.cons (tangentBetween x y)
            (.cons z (.cons η (.cons Z (.cons oneThird (Variables.nil rationalRing))))))))
            (.add (.neg (.sub (.sub e0 e1) e2)) (.add (.add e3 e4) (.add (.mul (.mul (.mul e5 e5)
            e5) e6) (.neg e3)))) (.add (.add (.mul (.mul (.mul e5 e5) e5) e6) e4) (.add (.sub e1 e0)
            (.add .zero e2))) rfl)))

/-! ### The slopes of a curve -/

/-- The equation `p (1 + f²) = 2 c` bounds `p` and `2 f p` by `2 |c|`. -/
theorem curvature_coefficient (e : Equivalent (p.mul (one.add (f.mul f))) (c.add c)) (hc : Le c.abs
    F) :
    And (Le p.abs (F.add F)) (Le (p.mul (f.add f)).abs (F.add F)) :=
  have twice : Le (p.mul (one.add (f.mul f))).abs (F.add F) :=
    abs_le_congr (equivalent_symm e) (abs_add_le hc hc)
  have factor : Le zero (one.add (f.mul f)) := add_nonneg FiniteRatio.zero_le_one (square_nonneg f)
  have product : Equivalent (p.mul (one.add (f.mul f))).abs (p.abs.mul (one.add (f.mul f))) :=
    equivalent_trans (FiniteRatio.abs_mul p _)
      (mul_congr (equivalent_refl _) (FiniteRatio.abs_of_nonneg factor))
  have bound : Le (p.abs.mul (one.add (f.mul f))) (F.add F) :=
    le_trans (ge_of_equivalent product) twice
  have double : Le (f.add f).abs (one.add (f.mul f)) := abs_le
    (le_of_certificate (square_nonneg (one.sub f)) (prove rationalRing rationalRingLaws (.cons f
        (Variables.nil rationalRing)) (.add (.add e0 e0) (.mul (.sub .one e0) (.sub .one e0)))
        (.add (.add .one (.mul e0 e0)) .zero) rfl))
    (le_of_certificate (square_nonneg (one.add f)) (prove rationalRing rationalRingLaws (.cons f
        (Variables.nil rationalRing)) (.add (.neg (.add e0 e0)) (.mul (.add .one e0) (.add .one
        e0))) (.add (.add .one (.mul e0 e0)) .zero) rfl))
  And.intro
    (le_trans (le_of_certificate (mul_nonneg (FiniteRatio.abs_nonneg p) (square_nonneg f)) (prove
        rationalRing rationalRingLaws (.cons p.abs (.cons f (Variables.nil rationalRing))) (.add e0
        (.mul e0 (.mul e1 e1))) (.add (.mul e0 (.add .one (.mul e1 e1))) .zero) rfl))
      bound)
    (le_trans (le_trans (le_of_equivalent (FiniteRatio.abs_mul p _))
      (mul_le_mul_of_nonneg_left (FiniteRatio.abs_nonneg p) double)) bound)

/-- The number `2 Q + 2 F (S + S² + G²)`. -/
def quotientConstant (F S Q G : FiniteRatio) : FiniteRatio :=
  ((Q.add Q).add ((F.add F).mul ((S.add (S.mul S)).add (G.mul G))))

/-- The number `4 Q + 4 F (S + S² + G²) + 64 G³ / 3`. -/
def fluxConstant (F S Q G : FiniteRatio) : FiniteRatio :=
  (((quotientConstant F S Q G).add (quotientConstant F S Q G)).add
      (((((((one.add one).add one).add one).mul G).mul ((((one.add one).add one).add one).mul
      G)).mul ((((one.add one).add one).add one).mul G)).mul oneThird))

/-- With the slopes `f + σ - d` and `f + σ + d`, where `d = c h + r`, the equation
`p (1 + f²) = 2 c` holds for the differences up to a multiple of `h³`. -/
theorem quotient_numerator (hh : Le zero h) (h₁ : Le h one)
    (e : Equivalent (p.mul (one.add (f.mul f))) (c.add c)) (hc : Le c.abs F) (hσ : Le σ.abs (S.mul
        (h.mul h)))
    (hr : Le r.abs (Q.mul ((h.mul h).mul h))) (hS : Le zero S) (ed : Equivalent d ((c.mul h).add r))
    (hd : Le d.abs (G.mul h)) :
    Le ((d.add d).sub ((h.mul p).mul (one.add (((f.add σ).sub d).mul ((f.add σ).add d))))).abs
      ((quotientConstant F S Q G).mul ((h.mul h).mul h)) :=
  let s := (h.mul h)
  have coefficient := curvature_coefficient e hc
  have hs : Le zero s := square_nonneg h
  have hs₁ : Le s one := le_trans (FiniteRatio.mul_le_mul h₁ h₁ hh FiniteRatio.zero_le_one)
    (le_of_equivalent (FiniteRatio.one_mul one))
  have square : Le (σ.mul σ).abs ((S.mul S).mul s) := le_trans (abs_mul_le_mul hσ hσ)
    (le_of_certificate (mul_le_mul_of_nonneg_left (mul_nonneg (mul_nonneg hS hS) hs) hs₁) (prove
        rationalRing rationalRingLaws (.cons S (.cons s (Variables.nil rationalRing)))
        (.add (.mul (.mul e0 e1) (.mul e0 e1)) (.mul (.mul (.mul e0 e0) e1) .one))
        (.add (.mul (.mul e0 e0) e1) (.mul (.mul (.mul e0 e0) e1) e1)) rfl))
  have parts : Le (((p.mul (f.add f)).mul σ).add (p.mul ((σ.mul σ).sub (d.mul d)))).abs
      (((F.add F).mul (S.mul s)).add ((F.add F).mul (((S.mul S).mul s).add ((G.mul h).mul (G.mul
          h))))) :=
    abs_add_le (abs_mul_le_mul coefficient.right hσ)
      (abs_mul_le_mul coefficient.left (abs_sub_le square (abs_mul_le_mul hd hd)))
  abs_le_congr
    (eqv_of_certificate (add_congr (add_congr (equivalent_symm ed) (equivalent_symm ed)) (mul_congr
        (equivalent_refl h) e)) (prove rationalRing rationalRingLaws (.cons r (.cons h (.cons p
        (.cons f (.cons σ (.cons d (.cons c (Variables.nil rationalRing)))))))) (.add (.sub (.add e0
        e0) (.mul e1 (.add (.mul (.mul e2 (.add e3 e3)) e4) (.mul e2 (.sub (.mul e4 e4) (.mul e5
        e5)))))) (.add (.add e5 e5) (.mul e1 (.add e6 e6)))) (.add (.sub (.add e5 e5) (.mul (.mul e1
        e2) (.add .one (.mul (.sub (.add e3 e4) e5) (.add (.add e3 e4) e5)))))
        (.add (.add (.add (.mul e6 e1) e0) (.add (.mul e6 e1) e0)) (.mul e1 (.mul e2 (.add .one
        (.mul e3 e3)))))) rfl))
    (le_trans (abs_sub_le (abs_add_le hr hr) (abs_mul_le hh parts))
      (le_of_equivalent (prove rationalRing rationalRingLaws (.cons Q (.cons h (.cons F (.cons S
          (.cons G (Variables.nil rationalRing)))))) (.add (.add (.mul e0 (.mul (.mul e1 e1) e1))
          (.mul e0 (.mul (.mul e1 e1) e1))) (.mul e1 (.add (.mul (.add e2 e2) (.mul e3 (.mul e1
          e1))) (.mul (.add e2 e2) (.add (.mul (.mul e3 e3) (.mul e1 e1)) (.mul (.mul e4 e1)
          (.mul e4 e1))))))) (.mul (.add (.add e0 e0) (.mul (.add e2 e2) (.add (.add e3 (.mul e3
          e3)) (.mul e4 e4)))) (.mul (.mul e1 e1) e1)) rfl)))

/-- **The flux difference of the curvature flow.** Let `A` have the increments of the arctangent
within `η`. Let `p (1 + f²) = 2 c` with `|c| ≤ F`, and let the two slopes be `f + σ - (c h + r)` and
`f + σ + (c h + r)` with `|σ| ≤ S h²`, `|r| ≤ Q h³` and `0 ≤ h ≤ 1`. Then the difference of the
values of `A` is `h p` up to `(4 Q + 4 F (S + S² + G²) + 64 G³ / 3) h³ + η`, where `G = F + Q`. -/
theorem curvature_flux (hA : ArctanWithin η A) (hη : Le zero η) (hh : Le zero h) (h₁ : Le h one)
    (e : Equivalent (p.mul (one.add (f.mul f))) (c.add c)) (hc : Le c.abs F) (hσ : Le σ.abs (S.mul
        (h.mul h)))
    (hr : Le r.abs (Q.mul ((h.mul h).mul h))) (hS : Le zero S) (hQ : Le zero Q)
    (ed : Equivalent d ((c.mul h).add r)) :
    Le (((A ((f.add σ).add d)).sub (A ((f.add σ).sub d))).sub (h.mul p)).abs
      (((fluxConstant F S Q (F.add Q)).mul ((h.mul h).mul h)).add η) :=
  let G := (F.add Q)
  let x := ((f.add σ).sub d)
  let y := ((f.add σ).add d)
  let q := (one.add (x.mul y))
  let Δ := (G.mul h)
  let M := quotientConstant F S Q G
  let t := ((h.mul h).mul h)
  have hG : Le zero G := add_nonneg (nonneg_of_abs_le hc) hQ
  have hs₁ : Le (h.mul h) one := le_trans (FiniteRatio.mul_le_mul h₁ h₁ hh FiniteRatio.zero_le_one)
    (le_of_equivalent (FiniteRatio.one_mul one))
  have hd : Le d.abs Δ := abs_le_congr (equivalent_symm ed)
    (le_trans (abs_add_le (abs_mul_le_mul hc
        (le_of_equivalent (FiniteRatio.abs_of_nonneg hh))) hr)
      (le_of_certificate (mul_le_mul_of_nonneg_left (mul_nonneg hQ hh) hs₁) (prove rationalRing
          rationalRingLaws (.cons F (.cons h (.cons Q (Variables.nil rationalRing))))
          (.add (.add (.mul e0 e1) (.mul e2 (.mul (.mul e1 e1) e1))) (.mul (.mul e2 e1) .one))
          (.add (.mul (.add e0 e2) e1) (.mul (.mul e2 e1) (.mul e1 e1))) rfl)))
  have hΔ : Le zero Δ := mul_nonneg hG hh
  have numerator : Le ((d.add d).sub ((h.mul p).mul q)).abs (M.mul t) :=
    quotient_numerator hh h₁ e hc hσ hr hS ed hd
  have hMt : Le zero (M.mul t) := nonneg_of_abs_le numerator
  (FiniteRatio.le_total one (q.add q)).elim
    (fun large =>
      have positive : Lt zero q := FiniteRatio.lt_iff_not_le.mpr (fun g =>
        FiniteRatio.lt_iff_not_le.mp FiniteRatio.zero_lt_one
          (le_trans large (le_trans (add_le_add g g) (le_of_equivalent Omega.rfl))))
      let z := tangentBetween x y
      have divide {w m : FiniteRatio} (g : Le (w.mul q).abs m) : Le w.abs (m.add m) :=
        have g' : Le (w.abs.mul q) m := le_trans (le_of_equivalent
          (equivalent_symm (equivalent_trans (FiniteRatio.abs_mul w q)
            (mul_congr (equivalent_refl _) (FiniteRatio.abs_of_nonneg positive.left))))) g
        (le_of_certificate (add_le_add (mul_le_mul_of_nonneg_left (FiniteRatio.abs_nonneg w) large)
            (add_le_add g' g')) (prove rationalRing rationalRingLaws (.cons w.abs (.cons q (.cons m
            (Variables.nil rationalRing)))) (.add e0 (.add (.mul e0 (.add e1 e1)) (.add e2 e2)))
            (.add (.add e2 e2) (.add (.mul e0 .one) (.add (.mul e0 e1) (.mul e0 e1)))) rfl))
      have ez : Equivalent (z.mul q) (d.add d) := equivalent_trans (tangentBetween_mul positive)
        (prove rationalRing rationalRingLaws (.cons f (.cons σ (.cons d (Variables.nil
            rationalRing)))) (.sub (.add (.add e0 e1) e2) (.sub (.add e0 e1) e2)) (.add e2 e2) rfl)
      have hz : Le z.abs ((((one.add one).add one).add one).mul Δ) := le_trans
        (divide (abs_le_congr (equivalent_symm ez) (abs_add_le hd hd)))
        (le_of_equivalent (prove rationalRing rationalRingLaws (.cons Δ (Variables.nil
            rationalRing)) (.add (.add e0 e0) (.add e0 e0)) (.mul (.add (.add (.add .one .one) .one)
            .one) e0) rfl))
      have near : Le (z.sub (h.mul p)).abs ((M.mul t).add (M.mul t)) :=
        divide (abs_le_congr (eqv_of_certificate (equivalent_symm ez) (prove rationalRing
            rationalRingLaws (.cons d (.cons h (.cons p (.cons q (.cons z (Variables.nil
            rationalRing)))))) (.add (.sub (.add e0 e0) (.mul (.mul e1 e2) e3)) (.mul e4 e3))
            (.add (.mul (.sub e4 (.mul e1 e2)) e3) (.add e0 e0)) rfl)) numerator)
      abs_le_congr (prove rationalRing rationalRingLaws (.cons (A y) (.cons (A x) (.cons z (.cons h
          (.cons p (Variables.nil rationalRing)))))) (.add (.sub (.sub e0 e1) e2) (.sub e2 (.mul e3
          e4))) (.sub (.sub e0 e1) (.mul e3 e4)) rfl)
        (le_trans (abs_add_le (hA.increment_error hη positive hz) near)
          (le_of_equivalent (prove rationalRing rationalRingLaws (.cons G (.cons h (.cons oneThird
              (.cons η (.cons M (Variables.nil rationalRing))))))
              (.add (.add (.mul (.mul (.mul (.mul (.add (.add (.add .one .one) .one) .one) (.mul e0
              e1)) (.mul (.add (.add (.add .one .one) .one) .one) (.mul e0 e1)))
              (.mul (.add (.add (.add .one .one) .one) .one) (.mul e0 e1))) e2) e3) (.add (.mul e4
              (.mul (.mul e1 e1) e1)) (.mul e4 (.mul (.mul e1 e1) e1))))
              (.add (.mul (.add (.add e4 e4) (.mul (.mul (.mul (.mul (.add (.add (.add .one .one)
              .one) .one) e0) (.mul (.add (.add (.add .one .one) .one) .one) e0))
              (.mul (.add (.add (.add .one .one) .one) .one) e0)) e2)) (.mul (.mul e1 e1) e1)) e3)
              rfl))))
    (fun small =>
      let w := ((Δ.mul Δ).mul Δ)
      have hw : Le zero w := mul_nonneg (mul_nonneg hΔ hΔ) hΔ
      have square : Le (d.mul d) (Δ.mul Δ) := square_le hd
      have steep : Le one ((Δ.mul Δ).add (Δ.mul Δ)) :=
        le_of_certificate (add_le_add small (add_le_add square (add_le_add square (add_le_add
            (square_nonneg (f.add σ)) (square_nonneg (f.add σ)))))) (prove rationalRing
            rationalRingLaws (.cons Δ (.cons f (.cons σ (.cons d (Variables.nil rationalRing)))))
            (.add .one (.add .one (.add (.mul e0 e0) (.add (.mul e0 e0) (.add (.mul (.add e1 e2)
            (.add e1 e2)) (.mul (.add e1 e2) (.add e1 e2))))))) (.add (.add (.mul e0 e0) (.mul e0
            e0)) (.add (.add (.add .one (.mul (.sub (.add e1 e2) e3) (.add (.add e1 e2) e3)))
            (.add .one (.mul (.sub (.add e1 e2) e3) (.add (.add e1 e2) e3)))) (.add (.mul e3 e3)
            (.add (.mul e3 e3) (.add .zero .zero))))) rfl)
      have rise : Le ((A y).sub (A x)).abs (one.mul (Δ.add Δ)) := hA.slope.abs_le
        (abs_le_congr (prove rationalRing rationalRingLaws (.cons d (.cons f (.cons σ (Variables.nil
            rationalRing)))) (.add e0 e0) (.sub (.add (.add e1 e2) e0) (.sub (.add e1 e2) e0)) rfl)
            (abs_add_le hd hd))
      have drift : Le (h.mul p).abs (h.mul (F.add F)) :=
        abs_mul_le hh (curvature_coefficient e hc).left
      have cubic : Le Δ (w.add w) := le_of_certificate (mul_le_mul_of_nonneg_left hΔ steep) (prove
          rationalRing rationalRingLaws (.cons Δ (Variables.nil rationalRing)) (.add e0 (.mul e0
          (.add (.mul e0 e0) (.mul e0 e0)))) (.add (.add (.mul (.mul e0 e0) e0) (.mul (.mul e0 e0)
          e0)) (.mul e0 .one)) rfl)
      have third : Le ((((((((one.add one).add one).add one).add one).add one).add one).add one).mul
          w)
          (((((((one.add one).add one).add one).mul Δ).mul ((((one.add one).add one).add one).mul
              Δ)).mul ((((one.add one).add one).add one).mul Δ)).mul oneThird) :=
        have a : Le zero (w.mul oneThird) := mul_nonneg hw oneThird_nonneg
        have b : Le zero (((((one.add one).add one).add one).add one).mul
            ((((((((one.add one).add one).add one).add one).add one).add one).add one).mul (w.mul
            oneThird))) :=
          mul_nonneg (ofNat_nonneg Nat.one.succ.succ.succ.succ)
            (mul_nonneg (ofNat_nonneg Nat.one.succ.succ.succ.succ.succ.succ.succ) a)
        (le_of_certificate (add_le_add b (ge_of_equivalent (mul_congr (equivalent_refl
            ((((((((one.add one).add one).add one).add one).add one).add one).add one).mul w))
            oneThird_add))) (prove rationalRing rationalRingLaws (.cons Δ (.cons oneThird
            (Variables.nil rationalRing)))
            (.add (.mul (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one)
            .one) .one) (.mul (.mul e0 e0) e0)) (.add (.mul (.add (.add (.add (.add .one .one) .one)
            .one) .one) (.mul (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one)
            .one) .one) .one) (.mul (.mul (.mul e0 e0) e0) e1)))
            (.mul (.mul (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one)
            .one) .one) (.mul (.mul e0 e0) e0)) (.add (.add e1 e1) e1))))
            (.add (.mul (.mul (.mul (.mul (.add (.add (.add .one .one) .one) .one) e0)
            (.mul (.add (.add (.add .one .one) .one) .one) e0)) (.mul (.add (.add (.add .one .one)
            .one) .one) e0)) e1) (.add .zero
            (.mul (.mul (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one)
            .one) .one) (.mul (.mul e0 e0) e0)) .one))) rfl))
      le_trans (abs_sub_le rise drift)
        (le_of_certificate (add_le_add third (add_le_add cubic (add_le_add cubic (add_le_add cubic
            (add_le_add cubic (add_le_add (mul_nonneg hQ hh) (add_le_add (mul_nonneg hQ hh)
            (add_le_add hMt (add_le_add hMt hη))))))))) (prove rationalRing rationalRingLaws (.cons
            G (.cons h (.cons F (.cons oneThird (.cons w (.cons Q (.cons M (.cons η (Variables.nil
            rationalRing))))))))) (.add (.add (.mul .one (.add (.mul e0 e1) (.mul e0 e1))) (.mul e1
            (.add e2 e2))) (.add (.mul (.mul (.mul (.mul (.add (.add (.add .one .one) .one) .one)
            (.mul e0 e1)) (.mul (.add (.add (.add .one .one) .one) .one) (.mul e0 e1)))
            (.mul (.add (.add (.add .one .one) .one) .one) (.mul e0 e1))) e3) (.add (.add e4 e4)
            (.add (.add e4 e4) (.add (.add e4 e4) (.add (.add e4 e4) (.add (.mul e5 e1)
            (.add (.mul e5 e1) (.add (.mul e6 (.mul (.mul e1 e1) e1)) (.add (.mul e6 (.mul (.mul e1
            e1) e1)) e7)))))))))) (.add (.add (.mul (.add (.add e6 e6)
            (.mul (.mul (.mul (.mul (.add (.add (.add .one .one) .one) .one) e0)
            (.mul (.add (.add (.add .one .one) .one) .one) e0)) (.mul (.add (.add (.add .one .one)
            .one) .one) e0)) e3)) (.mul (.mul e1 e1) e1)) e7)
            (.add (.mul (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one)
            .one) .one) e4) (.add (.mul e0 e1) (.add (.mul e0 e1) (.add (.mul (.add e2 e5) e1)
            (.add (.mul (.add e2 e5) e1) (.add .zero (.add .zero (.add .zero (.add .zero
            .zero)))))))))) rfl)))

end Omega.GridScheme
