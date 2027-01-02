/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.GridScheme.Exact.Rate
public import OmegaMath.Calculus.GridScheme.Exact.Taylor

/-!
Omega original.

The error of the scheme for the curvature flow `v_t = v_xx / (1 + v_x²)` of a graph against a
solution whose values and derivatives at the grid points are real numbers. The scheme computes with
rational numbers and may round every step by `ρ`. The bound contains the error of the initial data,
the number of steps times `ρ`, and the same constant as for a solution with rational samples.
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
open RatioInterval.Sequence.RealNumber (Near ring ringLaws ofRatio near_approximation)
open RatioInterval.Sequence.RealNumber (near_of_dyadic near_ofRatio)

variable {h k T P Q K F N η ε m ρ : FiniteRatio} {A : FiniteRatio → FiniteRatio}
  {B : Nat → Int → FiniteRatio → FiniteRatio} {u : Nat → Int → FiniteRatio}

/-! ### Rounding -/

/-- One step of the scheme in divergence form with a rounding error of at most `ρ`. -/
def RoundedFlowStep (h k ρ : FiniteRatio) (A : Nat → Int → FiniteRatio → FiniteRatio)
    (u : Nat → Int → FiniteRatio) (n : Nat) (j : Int) : Prop :=
  Le ((u n.succ j).sub ((u n j).add ((k.mul h.inv).mul ((A n j (gridSlope h u n j)).sub
      (A n (j.sub Int.one) (gridSlope h u n ((j.sub Int.one)))))))).abs ρ

/-- **Error of the curvature flow with rounding.** Under the hypotheses of `curvature_error`, but
with a rounding error of at most `ρ` in every step, the error at the time `n k ≤ T` is at most
`m + n ρ + T (C h² + (η + 2 ε) / h)`. -/
theorem rounded_curvature_error {v p : Nat → Int → FiniteRatio} {q : Nat → Int → Nat → FiniteRatio}
    (d : CurvatureSamples h k T P Q K F N v p q) (hh : Lt zero h) (h₁ : Le h one) (hk : Le zero k)
    (steps : Le (((one.add one).mul one).mul k) (h.mul h)) (hP : Le zero P) (hQ : Le zero Q)
        (hK : Le zero K)
    (hF : Le zero F) (hN : Le zero N) (hA : ArctanWithin η A) (hη : Le zero η) (hε : Le zero ε)
    (hB : ∀ l : Nat, Le ((ofNat l.succ).mul k) T → ∀ i,
      Le ((B l i (gridSlope h u l i)).sub (A (gridSlope h u l i))).abs ε)
    (hu : ∀ l : Nat, Le ((ofNat l.succ).mul k) T → ∀ i, RoundedFlowStep h k ρ B u l i)
    (start : ∀ i, Le ((u Nat.zero i).sub (v Nat.zero i)).abs m) (n : Nat) (hn : Le ((ofNat n).mul k)
        T)
    (j : Int) : Le ((u n j).sub (v n j)).abs
      ((m.add ((ofNat n).mul ρ)).add (T.mul (((curvatureConstant P Q K F N).mul (h.mul h)).add
          ((η.add ((one.add one).mul ε)).mul h.inv)))) :=
  let C := curvatureConstant P Q K F N
  let H := h.inv
  let c := (k.mul H)
  let τ := ((C.mul (h.mul h)).add (η.mul H))
  let flux := fun (w : Nat → Int → FiniteRatio) (l : Nat) (i : Int) =>
    ((A (gridSlope h w l i)).sub (A (gridSlope h w l ((i.sub Int.one)))))
  let s := fun (w : Nat → Int → FiniteRatio) (l : Nat) (i : Int) =>
    ((w l.succ i).sub ((w l i).add (c.mul (flux w l i))))
  have hH : Le zero H := FiniteRatio.inv_nonneg hh.left
  have hc : Le zero c := mul_nonneg hk hH
  have inside {l : Nat} (hl : Nat.lt l n) : Le ((ofNat l.succ).mul k) T :=
    le_trans (mul_le_mul_of_nonneg_right hk (ofNat_le hl)) hn
  have step (w : Nat → Int → FiniteRatio) (l : Nat) (i : Int) :
      FlowStep h k (fun _ _ => A) w (s w) l i :=
    prove rationalRing rationalRingLaws (.cons (w l.succ i) (.cons (w l i) (.cons c (.cons (flux w l
        i) (Variables.nil rationalRing))))) e0 (.add (.add e1 (.mul e2 e3)) (.sub e0 (.add e1
        (.mul e2 e3)))) rfl
  have rate : Le zero (τ.add (((one.add one).mul ε).mul H)) :=
    add_nonneg (add_nonneg (mul_nonneg (curvatureConstant_nonneg hP hQ hK hF hN)
      (square_nonneg h)) (mul_nonneg hη hH))
      (mul_nonneg (mul_nonneg (ofNat_nonneg Nat.one.succ) hε) hH)
  le_trans (flow_abs_le (A := fun _ _ => A) (s := s u) (t := s v)
      (σ := fun _ => (ρ.add (k.mul (τ.add (((one.add one).mul ε).mul H))))) hh hk steps (fun _ _ _
          => hA.slope)
      (fun l _ i => step u l i) (fun l _ i => step v l i) start
      (fun l hl i =>
        let b := B l i (gridSlope h u l i)
        let b' := B l (i.sub Int.one) (gridSlope h u l (i.sub Int.one))
        let a := A (gridSlope h u l i)
        let a' := A (gridSlope h u l (i.sub Int.one))
        abs_le_congr
          (prove rationalRing rationalRingLaws (.cons (u l.succ i) (.cons (u l i) (.cons c (.cons b
              (.cons b' (.cons a (.cons a' (.cons (s v l i) (Variables.nil rationalRing)))))))))
              (.sub (.add (.sub e0 (.add e1 (.mul e2 (.sub e3 e4)))) (.mul e2 (.sub (.sub e3 e5)
              (.sub e4 e6)))) e7) (.sub (.sub e0 (.add e1 (.mul e2 (.sub e5 e6)))) e7) rfl)
          (le_trans (abs_sub_le (abs_add_le (hu l (inside hl) i)
              (abs_mul_le hc (abs_sub_le (hB l (inside hl) i) (hB l (inside hl) (i.sub Int.one)))))
              (d.residual hA hη hh h₁ hk steps hP hQ (inside hl) i))
            (le_of_equivalent (prove rationalRing rationalRingLaws (.cons ρ (.cons k (.cons H (.cons
                ε (.cons C (.cons h (.cons η (Variables.nil rationalRing)))))))) (.add (.add e0
                (.mul (.mul e1 e2) (.add e3 e3))) (.mul e1 (.add (.mul e4 (.mul e5 e5)) (.mul e6
                e2)))) (.add e0 (.mul e1 (.add (.add (.mul e4 (.mul e5 e5)) (.mul e6 e2))
                (.mul (.mul (.add .one .one) e3) e2)))) rfl)))) j)
    (le_of_certificate (add_le_add (le_of_equivalent (sum_const _ n)) (mul_le_mul_of_nonneg_right
        rate hn)) (prove rationalRing rationalRingLaws (.cons m (.cons (sum (fun _ => (ρ.add (k.mul
        (τ.add (((one.add one).mul ε).mul H))))) n) (.cons (ofNat n) (.cons ρ (.cons k (.cons C
        (.cons h (.cons η (.cons H (.cons ε (.cons T (Variables.nil rationalRing))))))))))))
        (.add (.add e0 e1) (.add (.mul e2 (.add e3 (.mul e4 (.add (.add (.mul e5 (.mul e6 e6))
        (.mul e7 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
        (.mul (.mul (.add .one .one)
        (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
        (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))
        (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
        .zero))))))))))) (.add (.add (.mul e5 (.mul e6 e6)) (.mul e7
        (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
        (.mul (.mul (.add .one .one)
        (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
        (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))
        (.add (.add (.add e0 (.mul e2 e3))
        (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
        .zero))))))))))) (.add (.mul e5 (.mul e6 e6)) (.mul (.add e7 (.mul (.add .one .one)
        (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
        (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))) (.add e1
        (.mul (.mul e2 e4) (.add (.add (.mul e5 (.mul e6 e6)) (.mul e7
        (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
        (.mul (.mul (.add .one .one)
        (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
        (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))) rfl))

/-! ### Real samples -/

/-- Samples of a solution of `v_t = v_xx / (1 + v_x²)` on the grid with the steps `k` in time and
`h` in place up to the time `T`, as real numbers. The number `p n j` is the time derivative, and
`q n j i` is the `i`-th derivative in place divided by `i!`. The Taylor errors are at most `P k²` in
time and `Q h⁴` in place, and the equation `v_t (1 + v_x²) = v_xx` holds up to `K h²`. The second
and the third coefficient in place are at most `F` and `N`. -/
structure RealCurvatureSamples (h k T P Q K F N : FiniteRatio) (v p : Nat → Int → RealNumber)
    (q : Nat → Int → Nat → RealNumber) : Prop where
  /-- The value one step later. -/
  later : ∀ n : Nat, Le ((ofNat n.succ).mul k) T → ∀ i,
    Near (ring.sub (v n.succ i) (ring.add (v n i) (ring.mul (p n i) (ofRatio k)))) zero (P.mul
        (k.mul k))
  /-- The value one place to the right. -/
  right : ∀ n : Nat, Le ((ofNat n.succ).mul k) T → ∀ i, TaylorNear h (Q.mul (((h.mul h).mul h).mul
      h)) (v n i)
    (q n i Nat.one) (q n i Nat.one.succ) (q n i Nat.one.succ.succ) (v n ((i.add Int.one)))
  /-- The value one place to the left. -/
  left : ∀ n : Nat, Le ((ofNat n.succ).mul k) T → ∀ i, TaylorNear h.neg (Q.mul (((h.mul h).mul
      h).mul h)) (v n i)
    (q n i Nat.one) (q n i Nat.one.succ) (q n i Nat.one.succ.succ) (v n ((i.sub Int.one)))
  /-- The differential equation in the form `v_t (1 + v_x²) = v_xx`. -/
  equation : ∀ n : Nat, Le ((ofNat n.succ).mul k) T → ∀ i,
    Near (ring.sub (ring.mul (p n i) (ring.add ring.one (ring.mul (q n i Nat.one) (q n i Nat.one))))
        (ring.add (q n i Nat.one.succ) (q n i Nat.one.succ)))
      zero (K.mul (h.mul h))
  /-- The bound of the second coefficient. -/
  second : ∀ n : Nat, Le ((ofNat n.succ).mul k) T → ∀ i, Near (q n i Nat.one.succ) zero F
  /-- The bound of the third coefficient. -/
  third : ∀ n : Nat, Le ((ofNat n.succ).mul k) T → ∀ i, Near (q n i Nat.one.succ.succ) zero N

/-- The factor of the error `ε` of the approximations in the speed. -/
def speedWeight (h K F : FiniteRatio) : FiniteRatio :=
  ((((one.add one).add one).add one).add (((F.add (K.mul (h.mul h))).add (one.add one)).add
      ((F.add (K.mul (h.mul h))).add (one.add one))))

/-- The left side of the equation minus the right side. -/
def equationDefect (p b c : RealNumber) : RealNumber := (ring.sub (ring.mul p (ring.add ring.one
    (ring.mul b b))) (ring.add c c))

/-- The rational speed for approximations of the derivatives, corrected by half of an approximation
of the defect of the equation. -/
def approximateSpeed (m : Nat) (p b c : RealNumber) : FiniteRatio :=
  curvatureRate (b.approximation m)
    ((c.approximation m).add (((equationDefect p b c).approximation m).mul oneHalf))

/-- The approximate speed is near the real one, with a factor that does not depend on the values of
the speed and of the first derivative. -/
theorem near_approximateSpeed {p b c : RealNumber} {κ : FiniteRatio} (m : Nat)
    (equation : Near (equationDefect p b c) zero κ) (second : Near c zero F) :
    Near p (approximateSpeed m p b c) (((((one.add one).add one).add one).add (((F.add κ).add
        (one.add one)).add ((F.add κ).add (one.add one)))).mul (dyadic m)) :=
  let δ := dyadic m
  let z := equationDefect p b c
  let c' := c.approximation m
  let z' := z.approximation m
  let x := (c'.add (z'.mul oneHalf))
  have hδ : Le zero δ := (FiniteRatio.dyadic_pos m).left
  have le_one : Le δ one := FiniteRatio.dyadic_le_iff (k := Nat.zero).mpr (Nat.zero_le m)
  have half : Le oneHalf.abs oneHalf :=
    le_of_equivalent (FiniteRatio.abs_of_nonneg oneHalf_pos.left)
  have half_le : Le oneHalf one :=
    le_of_certificate (add_le_add (le_of_equivalent oneHalf_add) oneHalf_pos.left) (prove
        rationalRing rationalRingLaws (.cons oneHalf (Variables.nil rationalRing)) (.add e0
        (.add .one e0)) (.add .one (.add (.add e0 e0) .zero)) rfl)
  have centre {y : RealNumber} {a : FiniteRatio} (g : Near y zero a) :
      Le (y.approximation m).abs (δ.add a) :=
    abs_le_congr (prove rationalRing rationalRingLaws (.cons (y.approximation m) (Variables.nil
        rationalRing)) (.sub e0 .zero) e0 rfl)
      ((near_approximation y m).distance g)
  have hκ : Le zero κ := equation.nonneg
  have size : Le x.abs ((F.add κ).add (one.add one)) :=
    le_trans (abs_add_le (centre second) (abs_mul_le_mul (centre equation) half))
      (le_of_certificate (add_le_add (mul_le_mul_of_nonneg_left (add_nonneg hδ hκ) half_le)
          (add_le_add le_one le_one)) (prove rationalRing rationalRingLaws (.cons δ (.cons F (.cons
          κ (.cons oneHalf (Variables.nil rationalRing))))) (.add (.add (.add e0 e1) (.mul (.add e0
          e2) e3)) (.add (.mul (.add e0 e2) .one) (.add .one .one))) (.add (.add (.add e1 e2)
          (.add .one .one)) (.add (.mul (.add e0 e2) e3) (.add e0 e0))) rfl))
  have halves : ring.eqv (ring.add (ofRatio oneHalf) (ofRatio oneHalf)) ring.one := fun _ =>
    And.intro (le_of_equivalent oneHalf_add) (ge_of_equivalent oneHalf_add)
  have exact : ring.eqv ring.zero (ring.sub (ring.mul p (ring.add ring.one (ring.mul b b)))
      (ring.add (ring.add c (ring.mul z (ofRatio oneHalf))) (ring.add c (ring.mul z (ofRatio
      oneHalf))))) :=
    eqv_of_sum ringLaws (ringLaws.mul_congr (ringLaws.refl (ring.sub (ring.mul p (ring.add ring.one
        (ring.mul b b))) (ring.add c c))) halves) (prove ring ringLaws (.cons p (.cons b (.cons c
        (.cons (ofRatio oneHalf) (Variables.nil ring))))) (.add .zero (.mul (.sub (.mul e0
        (.add .one (.mul e1 e1))) (.add e2 e2)) .one)) (.add (.sub (.mul e0 (.add .one (.mul e1
        e1))) (.add (.add e2 (.mul (.sub (.mul e0 (.add .one (.mul e1 e1))) (.add e2 e2)) e3))
        (.add e2 (.mul (.sub (.mul e0 (.add .one (.mul e1 e1))) (.add e2 e2)) e3))))
        (.mul (.sub (.mul e0 (.add .one (.mul e1 e1))) (.add e2 e2)) (.add e3 e3))) rfl)
  (near_curvatureRate ((near_ofRatio zero).congr exact) (near_approximation b m)
      ((near_approximation c m).add ((near_approximation z m).scale half))).weaken
    (le_of_certificate (add_le_add (mul_le_mul_of_nonneg_left hδ half_le) (add_le_add
        (mul_le_mul_of_nonneg_left hδ half_le) (add_le_add (mul_le_mul_of_nonneg_right hδ size)
        (mul_le_mul_of_nonneg_right hδ size)))) (prove rationalRing rationalRingLaws (.cons δ (.cons
        oneHalf (.cons x.abs (.cons F (.cons κ (Variables.nil rationalRing))))))
        (.add (.add (.add (.add e0 (.mul e0 e1)) (.add e0 (.mul e0 e1))) (.mul (.add e2 e2) e0))
        (.add (.mul e0 .one) (.add (.mul e0 .one) (.add (.mul (.add (.add e3 e4) (.add .one .one))
        e0) (.mul (.add (.add e3 e4) (.add .one .one)) e0)))))
        (.add (.mul (.add (.add (.add (.add .one .one) .one) .one) (.add (.add (.add e3 e4)
        (.add .one .one)) (.add (.add e3 e4) (.add .one .one)))) e0) (.add (.mul e0 e1)
        (.add (.mul e0 e1) (.add (.mul e2 e0) (.mul e2 e0))))) rfl))

variable {v p : Nat → Int → RealNumber} {q : Nat → Int → Nat → RealNumber}

/-- The factor of the error `ε` of the approximations in the constant `P`. -/
def laterWeight (h k K F : FiniteRatio) : FiniteRatio :=
  (((one.add one).add ((speedWeight h K F).mul k)).mul (k.inv.mul k.inv))

/-- The factor of the error `ε` of the approximations in the constant `Q`. -/
def placeWeight (h : FiniteRatio) : FiniteRatio := ((taylorWeight h).mul (((h.inv.mul h.inv).mul
    h.inv).mul h.inv))

/-- **Rational samples from real ones.** The rational approximations within `ε = 2 ^ -m` are samples
of the curvature flow with constants that are larger by multiples of `ε`. -/
theorem RealCurvatureSamples.rational (d : RealCurvatureSamples h k T P Q K F N v p q)
    (hh : Lt zero h) (hk : Lt zero k) (m : Nat) :
    CurvatureSamples h k T (P.add ((laterWeight h k K F).mul (dyadic m))) (Q.add ((placeWeight
        h).mul (dyadic m)))
      (K.add ((h.inv.mul h.inv).mul (dyadic m))) (F.add (one.mul (dyadic m))) (N.add (one.mul
          (dyadic m)))
      (fun n i => (v n i).approximation m)
      (fun n i => approximateSpeed m (p n i) (q n i Nat.one) (q n i Nat.one.succ))
      (fun n i l => (q n i l).approximation m) :=
  let δ := dyadic m
  let H := h.inv
  let J := k.inv
  let S := taylorWeight h
  have near (x : RealNumber) : Near x (x.approximation m) δ := near_approximation x m
  have steps := abs_step_le hh.left
  have unit : Equivalent (h.mul H) one :=
    FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos hh)
  have unit' : Equivalent (k.mul J) one :=
    FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos hk)
  have units : Equivalent ((((h.mul H).mul (h.mul H)).mul (h.mul H)).mul (h.mul H)) one :=
    equivalent_trans (mul_congr (mul_congr (mul_congr unit unit) unit) unit) (prove rationalRing
        rationalRingLaws (Variables.nil rationalRing) (.mul (.mul (.mul .one .one) .one) .one) .one
        rfl)
  have centre {x : RealNumber} {a : FiniteRatio} (g : Near x zero a) :
      Le (x.approximation m).abs (a.add (one.mul δ)) :=
    abs_le_congr (prove rationalRing rationalRingLaws (.cons (x.approximation m) (Variables.nil
        rationalRing)) (.sub e0 .zero) e0 rfl)
      (le_trans ((near x).distance g) (le_of_equivalent (prove rationalRing rationalRingLaws (.cons
          δ (.cons a (Variables.nil rationalRing))) (.add e0 e1) (.add e1 (.mul .one e0)) rfl)))
  have wide {t c₀ c₁ c₂ c₃ y : FiniteRatio} (g : TaylorAhead t ((Q.mul (((h.mul h).mul h).mul
      h)).add (S.mul δ)) c₀ c₁ c₂ c₃ y) :
      TaylorAhead t ((Q.add ((S.mul (((H.mul H).mul H).mul H)).mul δ)).mul (((h.mul h).mul h).mul
          h)) c₀ c₁ c₂ c₃ y :=
    le_trans g (le_of_equivalent (eqv_of_certificate (equivalent_symm (mul_congr units
        (equivalent_refl (S.mul δ)))) (prove rationalRing rationalRingLaws (.cons Q (.cons h (.cons
        S (.cons δ (.cons H (Variables.nil rationalRing)))))) (.add (.add (.mul e0
        (.mul (.mul (.mul e1 e1) e1) e1)) (.mul e2 e3)) (.mul (.mul (.mul (.mul (.mul e1 e4)
        (.mul e1 e4)) (.mul e1 e4)) (.mul e1 e4)) (.mul e2 e3))) (.add (.mul (.add e0 (.mul (.mul e2
        (.mul (.mul (.mul e4 e4) e4) e4)) e3)) (.mul (.mul (.mul e1 e1) e1) e1)) (.mul .one (.mul e2
        e3))) rfl)))
  { later := fun n hn i =>
      let w := speedWeight h K F
      let p' := approximateSpeed m (p n i) (q n i Nat.one) (q n i Nat.one.succ)
      let a := (v n.succ i).approximation m
      let b := (v n i).approximation m
      have speed := near_approximateSpeed m (d.equation n hn i) (d.second n hn i)
      have g := ((near _).sub ((near _).add (speed.scale
        (le_of_equivalent (FiniteRatio.abs_of_nonneg hk.left))))).distance (d.later n hn i)
      abs_le_congr (prove rationalRing rationalRingLaws (.cons a (.cons b (.cons p' (.cons k
          (Variables.nil rationalRing))))) (.sub (.sub e0 (.add e1 (.mul e2 e3))) .zero) (.sub e0
          (.add e1 (.mul e2 e3))) rfl) (le_trans g
        (le_of_equivalent (eqv_of_certificate (equivalent_symm (mul_congr (mul_congr unit' unit')
            (equivalent_refl (((one.add one).add (w.mul k)).mul δ)))) (prove rationalRing
            rationalRingLaws (.cons δ (.cons w (.cons k (.cons P (.cons J (Variables.nil
            rationalRing)))))) (.add (.add (.add e0 (.add e0 (.mul (.mul e1 e0) e2))) (.mul e3
            (.mul e2 e2))) (.mul (.mul (.mul e2 e4) (.mul e2 e4)) (.mul (.add (.add .one .one)
            (.mul e1 e2)) e0))) (.add (.mul (.add e3 (.mul (.mul (.add (.add .one .one) (.mul e1
            e2)) (.mul e4 e4)) e0)) (.mul e2 e2)) (.mul (.mul .one .one) (.mul (.add (.add .one
            .one) (.mul e1 e2)) e0))) rfl))))
    place := fun n hn i => And.intro
      (wide ((d.right n hn i).rational steps.left (near _) (near _) (near _) (near _) (near _)))
      (wide ((d.left n hn i).rational steps.right (near _) (near _) (near _) (near _) (near _)))
    equation := fun n hn i =>
      let b := (q n i Nat.one).approximation m
      let c := (q n i Nat.one.succ).approximation m
      let z := (equationDefect (p n i) (q n i Nat.one) (q n i Nat.one.succ)).approximation m
      let y := approximateSpeed m (p n i) (q n i Nat.one) (q n i Nat.one.succ)
      have size : Le (z).abs ((K.mul (h.mul h)).add (one.mul δ)) :=
        centre (x := equationDefect _ _ _) (d.equation n hn i)
      abs_le_congr (eqv_of_certificate (add_congr (equivalent_symm (curvatureRate_mul b (c.add
          (z.mul oneHalf)))) (equivalent_symm (mul_congr (equivalent_refl z) oneHalf_add))) (prove
          rationalRing rationalRingLaws (.cons z (.cons y (.cons b (.cons oneHalf (.cons c
          (Variables.nil rationalRing)))))) (.add e0 (.add (.mul e1 (.add .one (.mul e2 e2)))
          (.mul e0 (.add e3 e3)))) (.add (.sub (.mul e1 (.add .one (.mul e2 e2))) (.add e4 e4))
          (.add (.add (.add e4 (.mul e0 e3)) (.add e4 (.mul e0 e3))) (.mul e0 .one))) rfl))
        (le_trans size (le_of_equivalent
          (eqv_of_certificate (equivalent_symm (mul_congr (mul_congr unit unit) (equivalent_refl
              δ))) (prove rationalRing rationalRingLaws (.cons K (.cons h (.cons δ (.cons H
              (Variables.nil rationalRing))))) (.add (.add (.mul e0 (.mul e1 e1)) (.mul .one e2))
              (.mul (.mul (.mul e1 e3) (.mul e1 e3)) e2)) (.add (.mul (.add e0 (.mul (.mul e3 e3)
              e2)) (.mul e1 e1)) (.mul (.mul .one .one) e2)) rfl))))
    second := fun n hn i => centre (d.second n hn i)
    third := fun n hn i => centre (d.third n hn i) }

/-- The constant of the curvature flow rises by at most a multiple of `ε ≤ 1` if its arguments rise
by multiples of `ε`. -/
theorem curvatureConstant_rises {α β κ φ ν : FiniteRatio} (hP : Le zero P) (hQ : Le zero Q)
    (hK : Le zero K) (hF : Le zero F) (hN : Le zero N) (hα : Le zero α) (hβ : Le zero β)
    (hκ : Le zero κ) (hφ : Le zero φ) (hν : Le zero ν) :
    Exists (fun D => And (Le zero D) (∀ δ, Le zero δ → Le δ one →
      Le (curvatureConstant (P.add (α.mul δ)) (Q.add (β.mul δ)) (K.add (κ.mul δ)) (F.add (φ.mul δ))
          (N.add (ν.mul δ)))
        ((curvatureConstant P Q K F N).add (D.mul δ)))) :=
  have rise {a α : FiniteRatio} (ha : Le zero a) (hα : Le zero α) (δ : FiniteRatio)
      (hδ : Le zero δ) : Rises δ a (a.add (α.mul δ)) α :=
    And.intro (And.intro ha (And.intro (add_nonneg ha (mul_nonneg hα hδ)) hα)) (le_refl _)
  have four : Le zero (((one.add one).add one).add one) := ofNat_nonneg Nat.one.succ.succ.succ
  have all (δ : FiniteRatio) (hδ : Le zero δ) (le_one : Le δ one) :=
    have p := rise hP hα δ hδ
    have q := rise hQ hβ δ hδ
    have f := rise hF hφ δ hδ
    have s := (rise hN hν δ hδ).add q
    have g := f.add q
    have x := (rises_const (ε := δ) four).mul hδ le_one g
    have quotient := (q.add q).add ((f.add f).mul hδ le_one
      ((s.add (s.mul hδ le_one s)).add (g.mul hδ le_one g)))
    ((p.mul hδ le_one (rises_const oneHalf_pos.left)).add (rise hK hκ δ hδ)).add
      ((quotient.add quotient).add (((x.mul hδ le_one x).mul hδ le_one x).mul hδ le_one
        (rises_const oneThird_nonneg)))
  Exists.intro _ (And.intro (all zero (le_refl zero) FiniteRatio.zero_le_one).left.right.right
    (fun δ hδ le_one => (all δ hδ le_one).right))

/-- **Error of the curvature flow for a solution with real values.** Let `0 < h ≤ 1`, `k > 0` and
`2 k ≤ h²`. Let `v` be real samples of a solution with the constants `P`, `Q`, `K`, `F`, `N`. Let
`A` have the increments of the arctangent within `η`, let the computed fluxes `B` differ from `A` at
the slopes of `u` by at most `ε`, and let every step be rounded by at most `ρ`. If the initial
values have errors of at most `m`, then `u(n, j)` is within `m + n ρ + T (C h² + (η + 2 ε) / h)` of
`v(n, j)` at every grid point with `n k ≤ T`. -/
theorem real_curvature_error (d : RealCurvatureSamples h k T P Q K F N v p q) (hh : Lt zero h)
    (h₁ : Le h one) (hk : Lt zero k) (steps : Le (((one.add one).mul one).mul k) (h.mul h)) (hP : Le
        zero P)
    (hQ : Le zero Q) (hK : Le zero K) (hF : Le zero F) (hN : Le zero N) (hA : ArctanWithin η A)
    (hη : Le zero η) (hε : Le zero ε)
    (hB : ∀ l : Nat, Le ((ofNat l.succ).mul k) T → ∀ i,
      Le ((B l i (gridSlope h u l i)).sub (A (gridSlope h u l i))).abs ε)
    (hu : ∀ l : Nat, Le ((ofNat l.succ).mul k) T → ∀ i, RoundedFlowStep h k ρ B u l i)
    (start : ∀ i, Near (v Nat.zero i) (u Nat.zero i) m) (n : Nat) (hn : Le ((ofNat n).mul k) T)
    (j : Int) : Near (v n j) (u n j)
      ((m.add ((ofNat n).mul ρ)).add (T.mul (((curvatureConstant P Q K F N).mul (h.mul h)).add
          ((η.add ((one.add one).mul ε)).mul h.inv)))) :=
  let H := h.inv
  let J := k.inv
  let C := curvatureConstant P Q K F N
  let κ := (K.mul (h.mul h))
  have hH : Le zero H := FiniteRatio.inv_nonneg hh.left
  have two : Le zero (one.add one) := ofNat_nonneg Nat.one.succ
  have hT : Le zero T := le_trans (mul_nonneg (ofNat_nonneg n) hk.left) hn
  have inner : Le zero ((F.add κ).add (one.add one)) := add_nonneg (add_nonneg hF (mul_nonneg hK
      (square_nonneg h))) two
  have hα : Le zero (laterWeight h k K F) := mul_nonneg (add_nonneg two (mul_nonneg
    (add_nonneg (ofNat_nonneg Nat.one.succ.succ.succ) (add_nonneg inner inner)) hk.left))
    (square_nonneg J)
  have hβ : Le zero (placeWeight h) := mul_nonneg (taylorWeight_nonneg hh.left)
    (mul_nonneg (mul_nonneg (mul_nonneg hH hH) hH) hH)
  (curvatureConstant_rises hP hQ hK hF hN hα hβ (square_nonneg H) FiniteRatio.zero_le_one
      FiniteRatio.zero_le_one).elim (fun D hD =>
    near_of_dyadic (K := ((one.add one).add (T.mul (D.mul (h.mul h))))) Nat.zero
      (add_nonneg two (mul_nonneg hT (mul_nonneg hD.left (square_nonneg h))))
      (fun l _ =>
        let δ := dyadic l
        let v' := (v n j).approximation l
        have hδ : Le zero δ := (FiniteRatio.dyadic_pos l).left
        have le_one : Le δ one := FiniteRatio.dyadic_le_iff (k := Nat.zero).mpr (Nat.zero_le l)
        have grow {a w : FiniteRatio} (ha : Le zero a) (hw : Le zero w) : Le zero (a.add (w.mul δ))
            :=
          add_nonneg ha (mul_nonneg hw hδ)
        let C' := curvatureConstant (P.add ((laterWeight h k K F).mul δ)) (Q.add ((placeWeight
            h).mul δ))
          (K.add ((H.mul H).mul δ)) (F.add (one.mul δ)) (N.add (one.mul δ))
        have bound : Le ((u n j).sub v').abs
            (((δ.add m).add ((ofNat n).mul ρ)).add (T.mul ((C'.mul (h.mul h)).add
                ((η.add ((one.add one).mul ε)).mul H)))) :=
          rounded_curvature_error (d.rational hh hk l) hh h₁ hk.left steps (grow hP hα)
            (grow hQ hβ) (grow hK (square_nonneg H)) (grow hF FiniteRatio.zero_le_one)
            (grow hN FiniteRatio.zero_le_one) hA hη hε hB hu
            (fun i => abs_le_congr
              (prove rationalRing rationalRingLaws (.cons ((v Nat.zero i).approximation l) (.cons
                  (u Nat.zero i) (Variables.nil rationalRing))) (.neg (.sub e0 e1)) (.sub e1 e0)
                  rfl)
              (abs_neg_le ((near_approximation (v Nat.zero i) l).distance (start i)))) n hn j
        have rise : Le C' (C.add (D.mul δ)) := hD.right δ hδ le_one
        ((near_approximation (v n j) l).move (abs_le_congr
            (prove rationalRing rationalRingLaws (.cons (u n j) (.cons v' (Variables.nil
                rationalRing))) (.neg (.sub e0 e1)) (.sub e1 e0) rfl) (abs_neg_le bound))).weaken
          (le_of_certificate (mul_le_mul_of_nonneg_left hT (mul_le_mul_of_nonneg_right
              (square_nonneg h) rise)) (prove rationalRing rationalRingLaws (.cons δ (.cons m (.cons
              (ofNat n) (.cons ρ (.cons T (.cons C' (.cons h (.cons η (.cons ε (.cons H (.cons C
              (.cons D (Variables.nil rationalRing))))))))))))) (.add (.add e0 (.add (.add (.add e0
              e1) (.mul e2 e3)) (.mul e4 (.add (.mul e5 (.mul e6 e6)) (.mul (.add e7
              (.mul (.add .one .one) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
              .zero))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
              .zero))))))))))))))) (.mul e4
              (.mul (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
              (.succ .zero))))))))))) (.mul
              (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
              .zero)))))))))))) e0)) (.mul e6 e6)))) (.add (.add (.add (.add e1 (.mul e2 e3))
              (.mul e4 (.add (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
              (.succ (.succ .zero))))))))))) (.mul e6 e6)) (.mul (.add e7 (.mul (.add .one .one)
              (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
              (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
              .zero)))))))))))))) (.mul (.add (.add .one .one) (.mul e4
              (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
              (.succ .zero)))))))))))) (.mul e6 e6)))) e0)) (.mul e4 (.mul e5 (.mul e6 e6))))
              rfl))))

/-- **A computable scheme of second order for a solution with real values.** With the flux
`rationalArctan h` and rounding errors of at most `ρ` the computed rational number `u(n, j)` is
within `m + n ρ + T (C + 1/4) h²` of the real number `v(n, j)` at every grid point with `n k ≤ T`,
for all steps with `0 < h ≤ 1`, `k > 0` and `2 k ≤ h²`. -/
theorem real_curvature_convergence (d : RealCurvatureSamples h k T P Q K F N v p q)
    (hh : Lt zero h) (h₁ : Le h one) (hk : Lt zero k) (steps : Le (((one.add one).mul one).mul k)
        (h.mul h))
    (hP : Le zero P) (hQ : Le zero Q) (hK : Le zero K) (hF : Le zero F) (hN : Le zero N)
    (hu : ∀ l : Nat, Le ((ofNat l.succ).mul k) T → ∀ i,
      RoundedFlowStep h k ρ (fun _ _ => rationalArctan h) u l i)
    (start : ∀ i, Near (v Nat.zero i) (u Nat.zero i) m) (n : Nat) (hn : Le ((ofNat n).mul k) T)
    (j : Int) : Near (v n j) (u n j)
      ((m.add ((ofNat n).mul ρ)).add (T.mul (((curvatureConstant P Q K F N).add (oneHalf.mul
          oneHalf)).mul (h.mul h)))) :=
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
  have unit : Equivalent (h.mul h.inv) one :=
    FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos hh)
  (real_curvature_error (η := η) (ε := zero) d hh h₁ hk steps hP hQ hK hF hN
    (rationalArctan_within hh (le_of_equivalent four)) hη (le_refl zero)
    (fun l _ i =>
      let y := rationalArctan h (gridSlope h u l i)
      abs_le (le_of_equivalent (prove rationalRing rationalRingLaws (.cons y (Variables.nil
          rationalRing)) (.sub e0 e0) .zero rfl)) (le_of_equivalent (prove rationalRing
          rationalRingLaws (.cons y (Variables.nil rationalRing)) (.neg (.sub e0 e0)) .zero rfl)))
    hu start n hn j).weaken (le_of_equivalent
      (let C := curvatureConstant P Q K F N
      (eqv_of_certificate (mul_congr unit (equivalent_refl (T.mul ((oneHalf.mul oneHalf).mul (h.mul
          h))))) (prove rationalRing rationalRingLaws (.cons m (.cons (ofNat n) (.cons ρ (.cons T
          (.cons C (.cons h (.cons oneHalf (.cons h.inv (Variables.nil rationalRing)))))))))
          (.add (.add (.add e0 (.mul e1 e2)) (.mul e3 (.add (.mul e4 (.mul e5 e5))
          (.mul (.add (.mul (.mul e6 e6) (.mul (.mul e5 e5) e5)) (.mul (.add .one .one) .zero))
          e7)))) (.mul .one (.mul e3 (.mul (.mul e6 e6) (.mul e5 e5))))) (.add (.add (.add e0
          (.mul e1 e2)) (.mul e3 (.mul (.add e4 (.mul e6 e6)) (.mul e5 e5)))) (.mul (.mul e5 e7)
          (.mul e3 (.mul (.mul e6 e6) (.mul e5 e5))))) rfl))))

end Omega.GridScheme
