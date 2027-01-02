/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Data.FiniteRatio.Dyadic
public import OmegaMath.Calculus.GridScheme.Flow.Quotient
public import OmegaMath.Calculus.GridScheme.Flow.Error
public import OmegaMath.Calculus.GridScheme.TaylorBound

/-!
Omega original.

The curvature flow `v_t = v_xx / (1 + v_x²)` of a graph. The right-hand side is the derivative of
the arctangent of `v_x`, so that the scheme in divergence form applies with the arctangent as flux.
The computation uses rational numbers only, and two numbers measure the replacement of the
arctangent. The number `η` belongs to an increasing function `A` with the increments of the
arctangent within `η`: it bounds the excess of a single increment, not the distance of `A` from the
arctangent. The number `ε` bounds the distance of the computed flux from `A`. The error of the
scheme contains `(η + 2 ε) / h`. It is of the order `h²` as soon as `η` and `ε` are of the order
`h³`. The function `rationalArctan h` has `η = h³ / 4`, although its distance from the arctangent is
of the order `h²`.

Remark without proof: since `π` is irrational, no function with rational values satisfies the
hypothesis on `A` for `η = 0`. The bounds are of use only for `η > 0`.
-/

noncomputable section

@[expose] public section

namespace Omega.GridScheme

open Omega.Polynomial (Expr Variables prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one ofNat)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans add_congr mul_congr)
open FiniteRatio (le_refl le_trans le_congr add_le_add le_of_equivalent ge_of_equivalent)
open FiniteRatio (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)

variable {h k T P Q K F N η ε m : FiniteRatio} {A : FiniteRatio → FiniteRatio}
  {u v p : Nat → Int → FiniteRatio} {q : Nat → Int → Nat → FiniteRatio}

/-- The right-hand side `2 c / (1 + b²)` of the curvature flow for the first derivative `b` and the
second derivative `2 c`. -/
def curvatureRate (b c : FiniteRatio) : FiniteRatio := ((c.add c).mul (one.add (b.mul b)).inv)

/-- The number `1 + b²` is positive. -/
theorem one_add_square_pos (b : FiniteRatio) : Lt zero (one.add (b.mul b)) :=
  FiniteRatio.lt_of_lt_of_le FiniteRatio.zero_lt_one
    (le_of_certificate (square_nonneg b) (prove rationalRing rationalRingLaws (.cons b
        (Variables.nil rationalRing)) (.add .one (.mul e0 e0)) (.add (.add .one (.mul e0 e0)) .zero)
        rfl))

/-- The rate satisfies the equation of the curvature flow. -/
theorem curvatureRate_mul (b c : FiniteRatio) :
    Equivalent ((curvatureRate b c).mul (one.add (b.mul b))) (c.add c) :=
  let w := (one.add (b.mul b))
  (eqv_of_certificate (mul_congr (equivalent_refl (c.add c)) (FiniteRatio.mul_inv_cancel_of_ne
      (FiniteRatio.ne_zero_of_pos (one_add_square_pos b)))) (prove rationalRing rationalRingLaws
      (.cons c (.cons w.inv (.cons w (Variables.nil rationalRing)))) (.add (.mul (.mul (.add e0 e0)
      e1) e2) (.mul (.add e0 e0) .one)) (.add (.add e0 e0) (.mul (.add e0 e0) (.mul e2 e1))) rfl))

/-- A number that satisfies the equation up to `κ` differs from the rate by at most `κ`. -/
theorem curvatureRate_near {p b c κ : FiniteRatio} (e : Le ((p.mul (one.add (b.mul b))).sub (c.add
    c)).abs κ) :
    Le (p.sub (curvatureRate b c)).abs κ :=
  let x := (p.sub (curvatureRate b c))
  have product : Le (x.abs.mul (one.add (b.mul b))) κ :=
    le_trans (le_of_equivalent (equivalent_symm (equivalent_trans (FiniteRatio.abs_mul x _)
        (mul_congr (equivalent_refl _) (FiniteRatio.abs_of_nonneg (one_add_square_pos b).left)))))
      (abs_le_congr (eqv_of_certificate (curvatureRate_mul b c) (prove rationalRing rationalRingLaws
          (.cons p (.cons b (.cons c (.cons (curvatureRate b c) (Variables.nil rationalRing)))))
          (.add (.sub (.mul e0 (.add .one (.mul e1 e1))) (.add e2 e2)) (.add e2 e2))
          (.add (.mul (.sub e0 e3) (.add .one (.mul e1 e1))) (.mul e3 (.add .one (.mul e1 e1))))
          rfl)) e)
  (le_of_certificate (add_le_add product (mul_nonneg (FiniteRatio.abs_nonneg x) (square_nonneg b)))
      (prove rationalRing rationalRingLaws (.cons x.abs (.cons κ (.cons b (Variables.nil
      rationalRing)))) (.add e0 (.add e1 (.mul e0 (.mul e2 e2)))) (.add e1 (.add (.mul e0 (.add .one
      (.mul e2 e2))) .zero)) rfl))

/-- Samples of a solution of `v_t = v_xx / (1 + v_x²)` on the grid with the steps `k` in time and
`h` in place up to the time `T`. The number `p n j` is the time derivative, and `q n j i` is the
`i`-th derivative in place divided by `i!`. The Taylor errors are at most `P k²` in time and `Q h⁴`
in place, and the equation holds up to `K h²`. The second and the third coefficient in place are at
most `F` and `N`. -/
structure CurvatureSamples (h k T P Q K F N : FiniteRatio) (v p : Nat → Int → FiniteRatio)
    (q : Nat → Int → Nat → FiniteRatio) : Prop where
  /-- The value one step later. -/
  later : ∀ n : Nat, Le ((ofNat n.succ).mul k) T → ∀ i,
    Le ((v n.succ i).sub ((v n i).add ((p n i).mul k))).abs (P.mul (k.mul k))
  /-- The values at the two neighbours. -/
  place : ∀ n : Nat, Le ((ofNat n.succ).mul k) T → ∀ i, TaylorPair h (Q.mul (((h.mul h).mul h).mul
      h)) (v n i)
    (q n i Nat.one) (q n i Nat.one.succ) (q n i Nat.one.succ.succ) (v n ((i.add Int.one)))
    (v n ((i.sub Int.one)))
  /-- The differential equation in the form `v_t (1 + v_x²) = v_xx`. -/
  equation : ∀ n : Nat, Le ((ofNat n.succ).mul k) T → ∀ i,
    Le (((p n i).mul (one.add ((q n i Nat.one).mul (q n i Nat.one)))).sub ((q n i Nat.one.succ).add
        (q n i Nat.one.succ))).abs (K.mul (h.mul h))
  /-- The bound of the second coefficient. -/
  second : ∀ n : Nat, Le ((ofNat n.succ).mul k) T → ∀ i, Le (q n i Nat.one.succ).abs F
  /-- The bound of the third coefficient. -/
  third : ∀ n : Nat, Le ((ofNat n.succ).mul k) T → ∀ i, Le (q n i Nat.one.succ.succ).abs N

/-- Straight lines `v = a + b x` are samples with all constants equal to zero. -/
theorem curvatureSamples_line (a b h k T : FiniteRatio) :
    CurvatureSamples h k T zero zero zero zero zero
      (fun _ i => (a.add (b.mul ((FiniteRatio.ofInt i).mul h)))) (fun _ _ => zero)
      (fun _ _ m => Nat.casesOn (motive := fun _ => FiniteRatio) m zero (fun m =>
        Nat.casesOn (motive := fun _ => FiniteRatio) m b (fun _ => zero))) :=
  have none {x y : FiniteRatio} (e : Equivalent zero x) (g : Equivalent zero y) : Le (x).abs y :=
    abs_le_congr e (le_trans (le_of_equivalent (FiniteRatio.abs_of_nonneg (le_refl zero)))
      (le_of_equivalent g))
  have fourth : Equivalent zero (zero.mul (((h.mul h).mul h).mul h)) := prove rationalRing
      rationalRingLaws (.cons h (Variables.nil rationalRing)) .zero (.mul .zero (.mul (.mul (.mul e0
      e0) e0) e0)) rfl
  { later := fun _ _ i =>
      let x := FiniteRatio.ofInt i
      none (prove rationalRing rationalRingLaws (.cons a (.cons b (.cons x (.cons h (.cons k
          (Variables.nil rationalRing)))))) .zero (.sub (.add e0 (.mul e1 (.mul e2 e3)))
          (.add (.add e0 (.mul e1 (.mul e2 e3))) (.mul .zero e4))) rfl) (prove rationalRing
          rationalRingLaws (.cons k (Variables.nil rationalRing)) .zero (.mul .zero (.mul e0 e0))
          rfl)
    place := fun _ _ i =>
      let x := FiniteRatio.ofInt i
      let y := FiniteRatio.ofInt (i.add Int.one)
      let z := FiniteRatio.ofInt (i.sub Int.one)
      And.intro
        (none (eqv_of_certificate (equivalent_symm (mul_congr (equivalent_refl (b.mul h))
            (ofInt_succ i))) (prove rationalRing rationalRingLaws (.cons b (.cons h (.cons y (.cons
            a (.cons x (Variables.nil rationalRing)))))) (.add .zero (.mul (.mul e0 e1) e2))
            (.add (.sub (.add e3 (.mul e0 (.mul e2 e1))) (.add (.add (.add (.add e3 (.mul e0
            (.mul e4 e1))) (.mul e0 e1)) (.mul .zero (.mul e1 e1))) (.mul .zero (.mul (.mul e1 e1)
            e1)))) (.mul (.mul e0 e1) (.add e4 .one))) rfl)) fourth)
        (none (eqv_of_certificate (equivalent_symm (mul_congr (equivalent_refl (b.mul h))
            (ofInt_pred i))) (prove rationalRing rationalRingLaws (.cons b (.cons h (.cons z (.cons
            a (.cons x (Variables.nil rationalRing)))))) (.add .zero (.mul (.mul e0 e1) e2))
            (.add (.sub (.add e3 (.mul e0 (.mul e2 e1))) (.add (.add (.add (.add e3 (.mul e0
            (.mul e4 e1))) (.mul e0 (.neg e1))) (.mul .zero (.mul (.neg e1) (.neg e1)))) (.mul .zero
            (.mul (.mul (.neg e1) (.neg e1)) (.neg e1))))) (.mul (.mul e0 e1) (.sub e4 .one))) rfl))
            fourth)
    equation := fun _ _ _ => none (prove rationalRing rationalRingLaws (.cons b (Variables.nil
        rationalRing)) .zero (.sub (.mul .zero (.add .one (.mul e0 e0))) (.add .zero .zero)) rfl)
        (prove rationalRing rationalRingLaws (.cons h (Variables.nil rationalRing)) .zero
        (.mul .zero (.mul e0 e0)) rfl)
    second := fun _ _ _ => none (equivalent_refl zero) (equivalent_refl zero)
    third := fun _ _ _ => none (equivalent_refl zero) (equivalent_refl zero) }

/-- The constant `C = P / 2 + K + 4 Q + 4 F (S + S² + G²) + 64 G³ / 3` with `S = N + Q` and
`G = F + Q`. -/
def curvatureConstant (P Q K F N : FiniteRatio) : FiniteRatio :=
  (((P.mul oneHalf).add K).add (fluxConstant F (N.add Q) Q (F.add Q)))

/-- The constant is nonnegative. -/
theorem curvatureConstant_nonneg (hP : Le zero P) (hQ : Le zero Q) (hK : Le zero K)
    (hF : Le zero F) (hN : Le zero N) : Le zero (curvatureConstant P Q K F N) :=
  have hS : Le zero (N.add Q) := add_nonneg hN hQ
  have hG : Le zero ((((one.add one).add one).add one).mul (F.add Q)) :=
    mul_nonneg (ofNat_nonneg Nat.one.succ.succ.succ) (add_nonneg hF hQ)
  have hM : Le zero (quotientConstant F (N.add Q) Q (F.add Q)) := add_nonneg (add_nonneg hQ hQ)
    (mul_nonneg (add_nonneg hF hF)
      (add_nonneg (add_nonneg hS (mul_nonneg hS hS)) (square_nonneg _)))
  add_nonneg (add_nonneg (mul_nonneg hP oneHalf_pos.left) hK) (add_nonneg (add_nonneg hM hM)
    (mul_nonneg (mul_nonneg (mul_nonneg hG hG) hG) oneThird_nonneg))

/-- **The flux difference of samples.** The difference of the fluxes at the two sides of a grid
point is `h v_xx / (1 + v_x²)` up to a multiple of `h³` and the bound `η` of the increments. -/
theorem CurvatureSamples.flux (d : CurvatureSamples h k T P Q K F N v p q) (hA : ArctanWithin η A)
    (hη : Le zero η) (hh : Lt zero h) (h₁ : Le h one) (hQ : Le zero Q) {n : Nat}
    (hn : Le ((ofNat n.succ).mul k) T) (j : Int) :
    Le (((A (gridSlope h v n j)).sub (A (gridSlope h v n ((j.sub Int.one))))).sub (h.mul
        (curvatureRate (q n j Nat.one) (q n j Nat.one.succ)))).abs
      (((fluxConstant F (N.add Q) Q (F.add Q)).mul ((h.mul h).mul h)).add η) :=
  let H := h.inv
  let V := v n j
  let R' := v n (j.add Int.one)
  let L := v n (j.sub Int.one)
  let b := q n j Nat.one
  let c := q n j Nat.one.succ
  let g := q n j Nat.one.succ.succ
  let s := ((R'.sub (((V.add (b.mul h)).add (c.mul (h.mul h))).add (g.mul ((h.mul h).mul h)))).mul
      H)
  let t := ((L.sub (((V.add (b.mul h.neg)).add (c.mul (h.neg.mul h.neg))).add (g.mul
      ((h.neg.mul h.neg).mul h.neg)))).mul H)
  let r := ((s.add t).mul oneHalf)
  let σ := ((g.mul (h.mul h)).add ((s.sub t).mul oneHalf))
  have hH : Le zero H := FiniteRatio.inv_nonneg hh.left
  have unit : Equivalent (h.mul H) one :=
    FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos hh)
  have pair := d.place n hn j
  have cube : Equivalent (H.mul (Q.mul (((h.mul h).mul h).mul h))) (Q.mul ((h.mul h).mul h)) :=
    eqv_of_certificate (mul_congr unit (equivalent_refl (Q.mul ((h.mul h).mul h)))) (prove
        rationalRing rationalRingLaws (.cons H (.cons Q (.cons h (Variables.nil rationalRing))))
        (.add (.mul e0 (.mul e1 (.mul (.mul (.mul e2 e2) e2) e2))) (.mul .one (.mul e1
        (.mul (.mul e2 e2) e2)))) (.add (.mul e1 (.mul (.mul e2 e2) e2)) (.mul (.mul e2 e0) (.mul e1
        (.mul (.mul e2 e2) e2)))) rfl)
  have divide {x : FiniteRatio} (b : Le x.abs (Q.mul (((h.mul h).mul h).mul h))) : Le (x.mul H).abs
      (Q.mul ((h.mul h).mul h)) :=
    abs_le_congr (FiniteRatio.mul_comm H x) (le_trans (abs_mul_le hH b) (le_of_equivalent cube))
  have half {x : FiniteRatio} {a : FiniteRatio} (b : Le x.abs (a.add a)) :
      Le (x.mul oneHalf).abs a :=
    abs_le_congr (FiniteRatio.mul_comm oneHalf x)
      (le_trans (abs_mul_le oneHalf_pos.left b) (le_of_equivalent
        (eqv_of_certificate (mul_congr oneHalf_add (equivalent_refl a)) (prove rationalRing
            rationalRingLaws (.cons oneHalf (.cons a (Variables.nil rationalRing))) (.add (.mul e0
            (.add e1 e1)) (.mul .one e1)) (.add e1 (.mul (.add e0 e0) e1)) rfl))))
  have hs := divide pair.left
  have ht := divide pair.right
  have hr : Le r.abs (Q.mul ((h.mul h).mul h)) := half (abs_add_le hs ht)
  have hσ : Le σ.abs ((N.add Q).mul (h.mul h)) :=
    le_trans (abs_add_le (abs_mul_le_mul (d.third n hn j)
        (le_of_equivalent (FiniteRatio.abs_of_nonneg (square_nonneg h)))) (half (abs_sub_le hs ht)))
      (le_of_certificate (mul_le_mul_of_nonneg_left (mul_nonneg hQ (square_nonneg h)) h₁) (prove
          rationalRing rationalRingLaws (.cons N (.cons h (.cons Q (Variables.nil rationalRing))))
          (.add (.add (.mul e0 (.mul e1 e1)) (.mul e2 (.mul (.mul e1 e1) e1))) (.mul (.mul e2
          (.mul e1 e1)) .one)) (.add (.mul (.add e0 e2) (.mul e1 e1)) (.mul (.mul e2 (.mul e1 e1))
          e1)) rfl))
  have hN : Le zero N := nonneg_of_abs_le (d.third n hn j)
  have one₁ : Equivalent (s.mul (oneHalf.add oneHalf)) (s.mul one) :=
    mul_congr (equivalent_refl s) oneHalf_add
  have one₂ : Equivalent (t.mul (oneHalf.add oneHalf)) (t.mul one) :=
    mul_congr (equivalent_refl t) oneHalf_add
  have right : Equivalent (gridSlope h v n j) ((b.add σ).add ((c.mul h).add r)) :=
    eqv_of_certificate (add_congr (mul_congr unit (equivalent_refl ((b.add (c.mul h)).add (g.mul
        (h.mul h))))) (add_congr (equivalent_symm (equivalent_refl s)) (equivalent_symm one₁)))
        (prove rationalRing rationalRingLaws (.cons R' (.cons V (.cons H (.cons b (.cons c (.cons h
        (.cons g (.cons s (.cons oneHalf (.cons t (Variables.nil rationalRing)))))))))))
        (.add (.mul (.sub e0 e1) e2) (.add (.mul .one (.add (.add e3 (.mul e4 e5)) (.mul e6 (.mul e5
        e5)))) (.add e7 (.mul e7 (.add
        (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
        (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))
        (.add (.add (.add e3 (.add (.mul e6 (.mul e5 e5)) (.mul (.sub e7
        (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
        (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
        (.add (.mul e4 e5) (.mul (.add e7
        (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
        (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
        (.add (.mul (.mul e5 e2) (.add (.add e3 (.mul e4 e5)) (.mul e6 (.mul e5 e5))))
        (.add (.mul (.sub e0 (.add (.add (.add e1 (.mul e3 e5)) (.mul e4 (.mul e5 e5))) (.mul e6
        (.mul (.mul e5 e5) e5)))) e2) (.mul e7 .one)))) rfl)
  have left : Equivalent (gridSlope h v n (j.sub Int.one)) ((b.add σ).sub ((c.mul h).add r)) :=
    have back : Equivalent (v n ((j.sub Int.one).add Int.one)) V :=
      same_place rationalRingLaws (v n) (prove intRing intRingLaws (.cons j (Variables.nil intRing))
          (.add (.sub e0 .one) .one) e0 rfl)
    (eqv_of_certificate (add_congr (mul_congr unit (equivalent_refl ((b.sub (c.mul h)).add (g.mul
        (h.mul h))))) (add_congr (mul_congr back (equivalent_refl H)) (add_congr (equivalent_refl t)
        one₂))) (prove rationalRing rationalRingLaws (.cons (v n ((j.sub Int.one).add Int.one))
        (.cons L (.cons H (.cons b (.cons c (.cons h (.cons g (.cons V (.cons t (.cons s (.cons
        oneHalf (Variables.nil rationalRing)))))))))))) (.add (.mul (.sub e0 e1) e2)
        (.add (.mul .one (.add (.sub e3 (.mul e4 e5)) (.mul e6 (.mul e5 e5)))) (.add (.mul e7 e2)
        (.add (.mul (.sub e1 (.add (.add (.add e7 (.mul e3 (.neg e5))) (.mul e4 (.mul (.neg e5)
        (.neg e5)))) (.mul e6 (.mul (.mul (.neg e5) (.neg e5)) (.neg e5))))) e2)
        (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) .one)))))
        (.add (.sub (.add e3 (.add (.mul e6 (.mul e5 e5))
        (.mul (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
        .zero)))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
        .zero)))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
        .zero)))))))))))))) (.add (.mul e4 e5)
        (.mul (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
        .zero)))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
        .zero)))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
        .zero)))))))))))))) (.add (.mul (.mul e5 e2) (.add (.sub e3 (.mul e4 e5)) (.mul e6 (.mul e5
        e5)))) (.add (.mul e0 e2)
        (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
        (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
        (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
        .zero))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
        .zero))))))))))))))))) rfl))
  have flux := curvature_flux (d := ((c.mul h).add r)) hA hη hh.left h₁ (curvatureRate_mul b c)
    (d.second n hn j) hσ hr (add_nonneg hN hQ) hQ (equivalent_refl _)
  abs_le_congr (rationalRingLaws.sub_congr (rationalRingLaws.sub_congr
      (hA.slope.congr (equivalent_symm right)) (hA.slope.congr (equivalent_symm left)))
    (equivalent_refl _)) flux

/-- **The residual of the curvature flow.** For `2 k ≤ h²` and `h ≤ 1` the samples satisfy the
scheme up to `k (C h² + η / h)`, if the flux has the increments of the arctangent within `η`. Here
`C` is `curvatureConstant P Q K F N`. -/
theorem CurvatureSamples.residual (d : CurvatureSamples h k T P Q K F N v p q)
    (hA : ArctanWithin η A) (hη : Le zero η) (hh : Lt zero h) (h₁ : Le h one) (hk : Le zero k)
    (steps : Le (((one.add one).mul one).mul k) (h.mul h)) (hP : Le zero P) (hQ : Le zero Q) {n :
        Nat}
    (hn : Le ((ofNat n.succ).mul k) T) (j : Int) :
    FlowResidual h k (((curvatureConstant P Q K F N).mul (h.mul h)).add (η.mul h.inv)) (fun _ _ =>
        A) v n j :=
  let H := h.inv
  let C := fluxConstant F (N.add Q) Q (F.add Q)
  let D := ((A (gridSlope h v n j)).sub (A (gridSlope h v n ((j.sub Int.one)))))
  let w := curvatureRate (q n j Nat.one) (q n j Nat.one.succ)
  have hkH : Le zero (k.mul H) := mul_nonneg hk (FiniteRatio.inv_nonneg hh.left)
  have unit : Equivalent (h.mul H) one :=
    FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos hh)
  have weight : Le zero ((P.mul k).mul oneHalf) := mul_nonneg (mul_nonneg hP hk) oneHalf_pos.left
  abs_le_congr
    (eqv_of_certificate (mul_congr unit (equivalent_refl (k.mul w))) (prove rationalRing
        rationalRingLaws (.cons (v n.succ j) (.cons (v n j) (.cons (p n j) (.cons k (.cons w (.cons
        H (.cons D (.cons h (Variables.nil rationalRing))))))))) (.add (.sub (.add (.sub e0 (.add e1
        (.mul e2 e3))) (.mul e3 (.sub e2 e4))) (.mul (.mul e3 e5) (.sub e6 (.mul e7 e4))))
        (.mul .one (.mul e3 e4))) (.add (.sub e0 (.add e1 (.mul (.mul e3 e5) e6))) (.mul (.mul e7
        e5) (.mul e3 e4))) rfl))
    (le_trans (abs_sub_le (abs_add_le (d.later n hn j)
          (abs_mul_le hk (curvatureRate_near (d.equation n hn j))))
        (abs_mul_le hkH (d.flux hA hη hh h₁ hQ hn j)))
      (le_of_certificate (add_le_add (le_of_equivalent (mul_congr unit (equivalent_refl
          ((k.mul C).mul (h.mul h))))) (add_le_add (ge_of_equivalent (mul_congr (equivalent_refl
          ((P.mul k).mul k)) oneHalf_add)) (mul_le_mul_of_nonneg_left weight steps))) (prove
          rationalRing rationalRingLaws (.cons P (.cons k (.cons K (.cons h (.cons H (.cons C (.cons
          η (.cons oneHalf (Variables.nil rationalRing))))))))) (.add (.add (.add (.mul e0 (.mul e1
          e1)) (.mul e1 (.mul e2 (.mul e3 e3)))) (.mul (.mul e1 e4) (.add (.mul e5 (.mul (.mul e3
          e3) e3)) e6))) (.add (.mul .one (.mul (.mul e1 e5) (.mul e3 e3)))
          (.add (.mul (.mul (.mul e0 e1) e1) (.add e7 e7)) (.mul (.mul (.mul e0 e1) e7) (.mul e3
          e3))))) (.add (.mul e1 (.add (.mul (.add (.add (.mul e0 e7) e2) e5) (.mul e3 e3)) (.mul e6
          e4))) (.add (.mul (.mul e3 e4) (.mul (.mul e1 e5) (.mul e3 e3)))
          (.add (.mul (.mul (.mul e0 e1) e1) .one) (.mul (.mul (.mul e0 e1) e7)
          (.mul (.mul (.add .one .one) .one) e1))))) rfl)))

/-- **Error of the curvature flow with a rational flux.** Let `0 < h ≤ 1` and `2 k ≤ h²`. Let
`A` have the increments of the arctangent within `η`, and let the computed fluxes
`B` differ from `A` at the slopes of `u` by at most `ε`. Then at every grid point with `n k ≤ T` the
error is at most the initial error plus `T (C h² + (η + 2 ε) / h)`. -/
theorem curvature_error {B : Nat → Int → FiniteRatio → FiniteRatio}
    (d : CurvatureSamples h k T P Q K F N v p q) (hh : Lt zero h) (h₁ : Le h one) (hk : Le zero k)
    (steps : Le (((one.add one).mul one).mul k) (h.mul h)) (hP : Le zero P) (hQ : Le zero Q)
        (hK : Le zero K)
    (hF : Le zero F) (hN : Le zero N) (hA : ArctanWithin η A) (hη : Le zero η) (hε : Le zero ε)
    (hB : ∀ l : Nat, Le ((ofNat l.succ).mul k) T → ∀ i,
      Le ((B l i (gridSlope h u l i)).sub (A (gridSlope h u l i))).abs ε)
    (hu : ∀ l : Nat, Le ((ofNat l.succ).mul k) T → ∀ i, FlowStep h k B u (fun _ _ => zero) l i)
    (start : ∀ i, Le ((u Nat.zero i).sub (v Nat.zero i)).abs m) (n : Nat) (hn : Le ((ofNat n).mul k)
        T)
    (j : Int) : Le ((u n j).sub (v n j)).abs
      (m.add (T.mul (((curvatureConstant P Q K F N).mul (h.mul h)).add ((η.add ((one.add one).mul
          ε)).mul h.inv)))) :=
  let C := curvatureConstant P Q K F N
  have hτ : Le zero ((C.mul (h.mul h)).add (η.mul h.inv)) :=
    add_nonneg (mul_nonneg (curvatureConstant_nonneg hP hQ hK hF hN) (square_nonneg h))
      (mul_nonneg hη (FiniteRatio.inv_nonneg hh.left))
  le_trans (flow_error_until (A := fun _ _ => A) hh hk steps hτ hε (fun _ _ _ => hA.slope) hB hu
      (fun _ hl i => d.residual hA hη hh h₁ hk steps hP hQ hl i) start n hn j)
    (le_of_equivalent (prove rationalRing rationalRingLaws (.cons m (.cons T (.cons C (.cons h
        (.cons η (.cons h.inv (.cons ε (Variables.nil rationalRing)))))))) (.add e0 (.mul e1
        (.add (.add (.mul e2 (.mul e3 e3)) (.mul e4 e5)) (.mul (.mul (.add .one .one) e6) e5))))
        (.add e0 (.mul e1 (.add (.mul e2 (.mul e3 e3)) (.mul (.add e4 (.mul (.add .one .one) e6))
        e5)))) rfl))

/-- **Second order.** If the bound `η` of the increments and the distance `ε` of the computed flux
satisfy `η + 2 ε ≤ c h³`, the error of the curvature flow is at most the initial error plus
`T (C + c) h²`. -/
theorem curvature_second_order {c : FiniteRatio} {B : Nat → Int → FiniteRatio → FiniteRatio}
    (d : CurvatureSamples h k T P Q K F N v p q) (hh : Lt zero h) (h₁ : Le h one) (hk : Le zero k)
    (steps : Le (((one.add one).mul one).mul k) (h.mul h)) (hP : Le zero P) (hQ : Le zero Q)
        (hK : Le zero K)
    (hF : Le zero F) (hN : Le zero N) (hA : ArctanWithin η A) (hη : Le zero η) (hε : Le zero ε)
    (small : Le (η.add ((one.add one).mul ε)) (c.mul ((h.mul h).mul h)))
    (hB : ∀ l : Nat, Le ((ofNat l.succ).mul k) T → ∀ i,
      Le ((B l i (gridSlope h u l i)).sub (A (gridSlope h u l i))).abs ε)
    (hu : ∀ l : Nat, Le ((ofNat l.succ).mul k) T → ∀ i, FlowStep h k B u (fun _ _ => zero) l i)
    (start : ∀ i, Le ((u Nat.zero i).sub (v Nat.zero i)).abs m) (n : Nat) (hn : Le ((ofNat n).mul k)
        T)
    (j : Int) :
    Le ((u n j).sub (v n j)).abs (m.add (T.mul (((curvatureConstant P Q K F N).add c).mul (h.mul
        h)))) :=
  let C := curvatureConstant P Q K F N
  let H := h.inv
  have hT : Le zero T := le_trans (mul_nonneg (ofNat_nonneg n) hk) hn
  have unit : Equivalent (h.mul H) one :=
    FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos hh)
  have divided : Le ((η.add ((one.add one).mul ε)).mul H) (c.mul (h.mul h)) :=
    le_trans (mul_le_mul_of_nonneg_right (FiniteRatio.inv_nonneg hh.left) small)
      (le_of_equivalent (eqv_of_certificate (mul_congr unit (equivalent_refl (c.mul (h.mul h))))
          (prove rationalRing rationalRingLaws (.cons c (.cons h (.cons H (Variables.nil
          rationalRing)))) (.add (.mul (.mul e0 (.mul (.mul e1 e1) e1)) e2) (.mul .one (.mul e0
          (.mul e1 e1)))) (.add (.mul e0 (.mul e1 e1)) (.mul (.mul e1 e2) (.mul e0 (.mul e1 e1))))
          rfl)))
  le_trans (curvature_error d hh h₁ hk steps hP hQ hK hF hN hA hη hε hB hu start n hn j)
    (le_of_certificate (mul_le_mul_of_nonneg_left hT divided) (prove rationalRing rationalRingLaws
        (.cons m (.cons T (.cons C (.cons h (.cons η (.cons ε (.cons H (.cons c (Variables.nil
        rationalRing))))))))) (.add (.add e0 (.mul e1 (.add (.mul e2 (.mul e3 e3)) (.mul (.add e4
        (.mul (.add .one .one) e5)) e6)))) (.mul e1 (.mul e7 (.mul e3 e3)))) (.add (.add e0 (.mul e1
        (.mul (.add e2 e7) (.mul e3 e3)))) (.mul e1 (.mul (.add e4 (.mul (.add .one .one) e5)) e6)))
        rfl))

/-- **A computable scheme of second order.** With the flux `rationalArctan h`, whose mesh is equal
to the place step `h ≤ 1`, and with `2 k ≤ h²` the error of the curvature flow at every grid point
with `n k ≤ T` is at most the initial error plus `T (C + 1/4) h²`. -/
theorem curvature_convergence (d : CurvatureSamples h k T P Q K F N v p q) (hh : Lt zero h)
    (h₁ : Le h one) (hk : Le zero k) (steps : Le (((one.add one).mul one).mul k) (h.mul h)) (hP : Le
        zero P)
    (hQ : Le zero Q) (hK : Le zero K) (hF : Le zero F) (hN : Le zero N)
    (hu : ∀ l : Nat, Le ((ofNat l.succ).mul k) T → ∀ i,
      FlowStep h k (fun _ _ => rationalArctan h) u (fun _ _ => zero) l i)
    (start : ∀ i, Le ((u Nat.zero i).sub (v Nat.zero i)).abs m) (n : Nat) (hn : Le ((ofNat n).mul k)
        T)
    (j : Int) : Le ((u n j).sub (v n j)).abs
      (m.add (T.mul (((curvatureConstant P Q K F N).add (oneHalf.mul oneHalf)).mul (h.mul h)))) :=
  let t := ((h.mul h).mul h)
  let η := ((oneHalf.mul oneHalf).mul t)
  have hη : Le zero η := mul_nonneg (mul_nonneg oneHalf_pos.left oneHalf_pos.left)
    (mul_nonneg (mul_nonneg hh.left hh.left) hh.left)
  have four : Equivalent t ((((one.add one).add one).add one).mul ((oneHalf.mul oneHalf).mul t)) :=
    eqv_of_certificate (equivalent_symm (mul_congr (mul_congr oneHalf_add oneHalf_add)
        (equivalent_refl t))) (prove rationalRing rationalRingLaws (.cons t (.cons oneHalf
        (Variables.nil rationalRing))) (.add e0 (.mul (.mul (.add e1 e1) (.add e1 e1)) e0))
        (.add (.mul (.add (.add (.add .one .one) .one) .one) (.mul (.mul e1 e1) e0))
        (.mul (.mul .one .one) e0)) rfl)
  curvature_second_order (η := η) (ε := zero) d hh h₁ hk steps hP hQ hK hF hN
    (rationalArctan_within hh (le_of_equivalent four)) hη (le_refl zero)
    (le_of_equivalent (prove rationalRing rationalRingLaws (.cons η (Variables.nil rationalRing))
        (.add e0 (.mul (.add .one .one) .zero)) e0 rfl))
    (fun l _ i =>
      let y := rationalArctan h (gridSlope h u l i)
      abs_le (le_of_equivalent (prove rationalRing rationalRingLaws (.cons y (Variables.nil
          rationalRing)) (.sub e0 e0) .zero rfl)) (le_of_equivalent (prove rationalRing
          rationalRingLaws (.cons y (Variables.nil rationalRing)) (.neg (.sub e0 e0)) .zero rfl)))
    hu start n hn j

/-! ### The condition on the steps for the arctangent -/

/-- **The condition on the steps is necessary for the arctangent itself.** Let `A` have the
increments of the arctangent within some `η`, and let `h > 0` and `k ≥ 0`. The maximum of the
difference of two solutions with the flux `A` never grows if and only if `2 k ≤ h²`. -/
theorem arctan_contraction_iff (hA : ArctanWithin η A) (hh : Lt zero h) (hk : Le zero k) :
    Iff (∀ u v : Nat → Int → FiniteRatio,
        (∀ n j, FlowStep h k (fun _ _ => A) u (fun _ _ => zero) n j) →
        (∀ n j, FlowStep h k (fun _ _ => A) v (fun _ _ => zero) n j) →
        ∀ m, (∀ j, Le ((u Nat.zero j).sub (v Nat.zero j)).abs m) → ∀ n j, Le ((u n j).sub
            (v n j)).abs m)
      (Le (((one.add one).mul one).mul k) (h.mul h)) :=
  Iff.intro
    (fun stable =>
      let m := (((((((one.add one).add one).add one).mul (((one.add one).add one).add one)).mul
          (((one.add one).add one).add one)).mul oneThird).mul k)
      have four : Le zero (((one.add one).add one).add one) := ofNat_nonneg Nat.one.succ.succ.succ
      have hm : Le zero m :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg four four) four) oneThird_nonneg) hk
      FiniteRatio.le_of_forall_dyadic (K := m) (fun n =>
        let s := FiniteRatio.dyadic n.succ
        let r := s.neg
        have hs : Lt zero s := FiniteRatio.dyadic_pos n.succ
        have half : Le s oneHalf := le_trans
          (FiniteRatio.dyadic_le_iff.mpr (Nat.succ_le_succ (Nat.zero_le n)))
          (le_of_equivalent Omega.rfl)
        let z := tangentBetween r s
        have unit : Le s one := le_trans half (le_of_certificate (add_le_add (le_of_equivalent
            oneHalf_add) oneHalf_pos.left) (prove rationalRing rationalRingLaws (.cons oneHalf
            (Variables.nil rationalRing)) (.add e0 (.add .one e0)) (.add .one (.add (.add e0 e0)
            .zero)) rfl))
        have square : Le (s.mul s) oneHalf := le_trans
          (mul_le_mul_of_nonneg_left hs.left unit) (le_trans (le_of_equivalent (prove rationalRing
              rationalRingLaws (.cons s (Variables.nil rationalRing)) (.mul e0 .one) e0 rfl)) half)
        have lower : Le oneHalf (one.add (s.neg.mul s)) := le_of_certificate (add_le_add square
            (le_of_equivalent oneHalf_add)) (prove rationalRing rationalRingLaws (.cons oneHalf
            (.cons s (Variables.nil rationalRing))) (.add e0 (.add e0 .one)) (.add (.add .one
            (.mul (.neg e1) e1)) (.add (.mul e1 e1) (.add e0 e0))) rfl)
        have positive : Lt zero (one.add (s.neg.mul s)) := FiniteRatio.lt_of_lt_of_le oneHalf_pos
            lower
        have l : Le r s := le_of_certificate (add_le_add hs.left hs.left) (prove rationalRing
            rationalRingLaws (.cons s (Variables.nil rationalRing)) (.add (.neg e0) (.add e0 e0))
            (.add e0 (.add .zero .zero)) rfl)
        have hz : Le zero z := tangentBetween_nonneg positive l
        have ez : Equivalent (z.mul (one.add (s.neg.mul s))) (s.sub s.neg) := tangentBetween_mul
            positive
        have big : Le ((one.add one).mul s) z := le_of_certificate (add_le_add (ge_of_equivalent ez)
            (mul_nonneg hz (mul_nonneg hs.left hs.left))) (prove rationalRing rationalRingLaws
            (.cons s (.cons z (Variables.nil rationalRing))) (.add (.mul (.add .one .one) e0)
            (.add (.mul e1 (.add .one (.mul (.neg e0) e0))) (.mul e1 (.mul e0 e0)))) (.add e1
            (.add (.sub e0 (.neg e0)) .zero)) rfl)
        have small : Le z ((((one.add one).add one).add one).mul s) := le_of_certificate (add_le_add
            (le_of_equivalent ez) (add_le_add (le_of_equivalent ez) (add_le_add
            (mul_le_mul_of_nonneg_left hz lower) (add_le_add (mul_le_mul_of_nonneg_left hz lower)
            (ge_of_equivalent (mul_congr (equivalent_refl z) oneHalf_add)))))) (prove rationalRing
            rationalRingLaws (.cons z (.cons s (.cons oneHalf (Variables.nil rationalRing))))
            (.add e0 (.add (.sub e1 (.neg e1)) (.add (.sub e1 (.neg e1)) (.add (.mul e0 (.add .one
            (.mul (.neg e1) e1))) (.add (.mul e0 (.add .one (.mul (.neg e1) e1))) (.mul e0 (.add e2
            e2))))))) (.add (.mul (.add (.add (.add .one .one) .one) .one) e1) (.add (.mul e0
            (.add .one (.mul (.neg e1) e1))) (.add (.mul e0 (.add .one (.mul (.neg e1) e1)))
            (.add (.mul e0 e2) (.add (.mul e0 e2) (.mul e0 .one)))))) rfl)
        have h4 : Le zero ((((one.add one).add one).add one).mul s) := le_trans hz small
        have cube : Le (((z.mul z).mul z).mul oneThird) (((((((one.add one).add one).add one).mul
            s).mul ((((one.add one).add one).add one).mul s)).mul ((((one.add one).add one).add
            one).mul s)).mul oneThird) :=
          mul_le_mul_of_nonneg_right oneThird_nonneg (FiniteRatio.mul_le_mul
            (FiniteRatio.mul_le_mul small small hz h4) small hz (mul_nonneg h4 h4))
        have rise : Le (((one.add one).mul s).sub (((((((one.add one).add one).add one).mul s).mul
            ((((one.add one).add one).add one).mul s)).mul ((((one.add one).add one).add one).mul
            s)).mul oneThird)) ((A s).sub (A (s).neg)) :=
          le_of_certificate (add_le_add big (add_le_add cube ((hA r s l).right positive).left))
              (prove rationalRing rationalRingLaws (.cons s (.cons oneThird (.cons z (.cons (A s)
              (.cons (A r) (Variables.nil rationalRing)))))) (.add (.sub (.mul (.add .one .one) e0)
              (.mul (.mul (.mul (.mul (.add (.add (.add .one .one) .one) .one) e0)
              (.mul (.add (.add (.add .one .one) .one) .one) e0)) (.mul (.add (.add (.add .one .one)
              .one) .one) e0)) e1)) (.add e2
              (.add (.mul (.mul (.mul (.mul (.add (.add (.add .one .one) .one) .one) e0)
              (.mul (.add (.add (.add .one .one) .one) .one) e0)) (.mul (.add (.add (.add .one .one)
              .one) .one) e0)) e1) (.sub e3 e4)))) (.add (.sub e3 e4) (.add (.mul (.add .one .one)
              e0) (.add (.mul (.mul (.mul e2 e2) e2) e1) (.sub e2 (.mul (.mul (.mul e2 e2) e2)
              e1))))) rfl)
        have next : Le ((h.mul h).add (s.mul m)) ((h.mul h).add (m.mul (FiniteRatio.dyadic n))) :=
          add_le_add (le_refl _) (le_trans (le_of_equivalent (FiniteRatio.mul_comm s m))
            (mul_le_mul_of_nonneg_left hm (FiniteRatio.dyadic_le_iff.mpr (Nat.le_succ n))))
        le_trans (FiniteRatio.le_of_mul_le_mul_left hs
          (le_of_certificate (add_le_add (flux_le_of_contraction hA.slope hh stable hs.left)
              (add_le_add (mul_le_mul_of_nonneg_left hk rise) (mul_le_mul_of_nonneg_left (mul_nonneg
              (mul_nonneg hs.left hs.left) hm) unit))) (prove rationalRing rationalRingLaws (.cons s
              (.cons k (.cons h (.cons (A s) (.cons (A r) (.cons oneThird (Variables.nil
              rationalRing))))))) (.add (.mul e0 (.mul (.mul (.add .one .one) .one) e1))
              (.add (.mul e0 (.mul e2 e2)) (.add (.mul e1 (.sub e3 e4)) (.mul (.mul (.mul e0 e0)
              (.mul (.mul (.mul (.mul (.add (.add (.add .one .one) .one) .one)
              (.add (.add (.add .one .one) .one) .one)) (.add (.add (.add .one .one) .one) .one))
              e5) e1)) .one)))) (.add (.mul e0 (.add (.mul e2 e2) (.mul e0
              (.mul (.mul (.mul (.mul (.add (.add (.add .one .one) .one) .one)
              (.add (.add (.add .one .one) .one) .one)) (.add (.add (.add .one .one) .one) .one))
              e5) e1)))) (.add (.mul e1 (.sub e3 e4)) (.add (.mul e1 (.sub (.mul (.add .one .one)
              e0) (.mul (.mul (.mul (.mul (.add (.add (.add .one .one) .one) .one) e0)
              (.mul (.add (.add (.add .one .one) .one) .one) e0)) (.mul (.add (.add (.add .one .one)
              .one) .one) e0)) e5))) (.mul (.mul (.mul e0 e0)
              (.mul (.mul (.mul (.mul (.add (.add (.add .one .one) .one) .one)
              (.add (.add (.add .one .one) .one) .one)) (.add (.add (.add .one .one) .one) .one))
              e5) e1)) e0)))) rfl))) next))
    (fun steps _ _ hu hv _ start => flow_contraction (A := fun _ _ => A) hh hk steps
      (fun _ _ => hA.slope) hu hv start)

end Omega.GridScheme
