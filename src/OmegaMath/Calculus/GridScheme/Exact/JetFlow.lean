/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.GridScheme.Exact.CosineFlowError
public import OmegaMath.Calculus.GridScheme.Jet.Samples

/-!
Omega original.

The error of the jet scheme `u + k 2 a₂ / (1 + a₁²)` for the curvature flow of a graph against a
solution whose values and derivatives at the grid points are real numbers. Every step may be
rounded. For the curved solution `arsinh (e⁻ᵗ cos x)` and all steps `h, k > 0` with `2 k ≤ h²` and
`(1 + T) h² ≤ 1` the computed values have an error of at most `(1 + T) h²` at all grid points of the
line with `t ≤ T`.
-/

noncomputable section

@[expose] public section

namespace Omega.GridScheme

open Omega.Polynomial (Variables prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one natDiv ofNat ofInt dyadic dyadicLevel)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans add_congr mul_congr)
open FiniteRatio (le_refl le_trans le_congr add_le_add le_of_equivalent)
open FiniteRatio (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)
open RatioInterval.Sequence (RealNumber)
open RatioInterval.Sequence.RealNumber (Near near_approximation near_of_dyadic exists_level)

variable {h k T P Q K F N ε m : FiniteRatio} {u : Nat → Int → FiniteRatio}

/-! ### A solution with real values -/

/-- The constant of the jet scheme and the left side of its condition rise by at most multiples of
`ε ≤ 1` if the Taylor constants and the initial error rise by multiples of `ε`. -/
private theorem jet_rises {α β κ : FiniteRatio} (hP : Le zero P) (hQ : Le zero Q) (hK : Le zero K)
    (hF : Le zero F) (hN : Le zero N) (hα : Le zero α) (hβ : Le zero β) (hκ : Le zero κ)
    (hm : Le zero m) (hT : Le zero T) (hε : Le zero ε) (hh : Le zero h) :
    Exists (fun D => Exists (fun E => And (And (Le zero D) (Le zero E))
      (∀ δ, Le zero δ → Le δ one →
        let C' := curvatureJetConstant (P.add (α.mul δ)) (Q.add (β.mul δ)) (K.add (κ.mul δ)) (F.add
            (one.mul δ))
          (N.add (one.mul δ))
        let G' := ((F.add (one.mul δ)).add (Q.add (β.mul δ)))
        And (Le C' ((curvatureJetConstant P Q K F N).add (D.mul δ)))
          (Le ((G'.mul ((m.add (one.mul δ)).add (T.mul ((C'.mul (h.mul h)).add ε)))).add
              ((G'.mul h).mul (G'.mul h)))
            ((((F.add Q).mul (m.add (T.mul (((curvatureJetConstant P Q K F N).mul (h.mul h)).add
                ε)))).add (((F.add Q).mul h).mul ((F.add Q).mul h))).add (E.mul δ)))))) :=
  have unit := FiniteRatio.zero_le_one
  have rise {a α : FiniteRatio} (ha : Le zero a) (hα : Le zero α) (δ : FiniteRatio)
      (hδ : Le zero δ) : Rises δ a (a.add (α.mul δ)) α :=
    And.intro (And.intro ha (And.intro (add_nonneg ha (mul_nonneg hα hδ)) hα)) (le_refl _)
  have constant (δ : FiniteRatio) (hδ : Le zero δ) (le_one : Le δ one) :=
    have q := rise hQ hβ δ hδ
    have f := rise hF unit δ hδ
    (((((rise hP hα δ hδ).mul hδ le_one (rises_const oneHalf_pos.left)).add (rise hK hκ δ hδ)).add
      (q.add q)).add ((f.add f).mul hδ le_one ((rise hN unit δ hδ).add q)))
  have room (δ : FiniteRatio) (hδ : Le zero δ) (le_one : Le δ one) :=
    have g := (rise hF unit δ hδ).add (rise hQ hβ δ hδ)
    have s := g.mul hδ le_one (rises_const hh)
    (g.mul hδ le_one ((rise hm unit δ hδ).add ((rises_const hT).mul hδ le_one
      (((constant δ hδ le_one).mul hδ le_one (rises_const (square_nonneg h))).add
        (rises_const hε))))).add (s.mul hδ le_one s)
  Exists.intro _ (Exists.intro _ (And.intro
    (And.intro (constant zero (le_refl zero) unit).left.right.right
      (room zero (le_refl zero) unit).left.right.right)
    (fun δ hδ le_one => And.intro (constant δ hδ le_one).right (room δ hδ le_one).right)))

/-- **Error of the rounded jet scheme for a solution with real values.** Let `0 < h ≤ 1`, `k > 0`
and `2 k ≤ h²`. Let `v` be real samples of a solution of the curvature flow with the constants `P`,
`Q`, `K`, `F`, `N`. Let `u` satisfy the jet scheme up to the rounding error `k ε`, with initial
errors of at most `m`. Let `G = F + Q` and `C = P / 2 + K + 2 Q + 2 F (N + Q)`. If
`G (m + T (C h² + ε)) + (G h)² < 1`, then `u(n, j)` is within `m + n k (C h² + ε)` of `v(n, j)` at
every grid point with `n k ≤ T`. -/
theorem real_curvatureJet_error {v p : Nat → Int → RealNumber} {q : Nat → Int → Nat → RealNumber}
    (d : RealCurvatureSamples h k T P Q K F N v p q) (hh : Lt zero h) (h₁ : Le h one)
    (hk : Lt zero k) (steps : Le ((one.add one).mul k) (h.mul h)) (hP : Le zero P) (hQ : Le zero Q)
    (hK : Le zero K) (hF : Le zero F) (hN : Le zero N) (hε : Le zero ε)
    (room : Lt (((F.add Q).mul (m.add (T.mul (((curvatureJetConstant P Q K F N).mul (h.mul h)).add
        ε)))).add (((F.add Q).mul h).mul ((F.add Q).mul h))) one)
    (rounded : ∀ l : Nat, Le ((ofNat l.succ).mul k) T → ∀ i,
      JetResidual h k ε curvatureJetRate u l i)
    (start : ∀ i, Near (v Nat.zero i) (u Nat.zero i) m) (n : Nat) (hn : Le ((ofNat n).mul k) T)
    (j : Int) : Near (v n j) (u n j)
      (m.add (((ofNat n).mul k).mul (((curvatureJetConstant P Q K F N).mul (h.mul h)).add ε))) :=
  let H := h.inv
  let J := k.inv
  let C := curvatureJetConstant P Q K F N
  let κ := (K.mul (h.mul h))
  let α := laterWeight h k K F
  let β := placeWeight h
  let t := ((ofNat n).mul k)
  have hH : Le zero H := FiniteRatio.inv_nonneg hh.left
  have two : Le zero (one.add one) := ofNat_nonneg Nat.one.succ
  have ht : Le zero t := mul_nonneg (ofNat_nonneg n) hk.left
  have hT : Le zero T := le_trans ht hn
  have inner : Le zero ((F.add κ).add (one.add one)) := add_nonneg (add_nonneg hF (mul_nonneg hK
      (square_nonneg h))) two
  have hα : Le zero α := mul_nonneg (add_nonneg two (mul_nonneg
    (add_nonneg (ofNat_nonneg Nat.one.succ.succ.succ) (add_nonneg inner inner)) hk.left))
    (square_nonneg J)
  have hβ : Le zero β := mul_nonneg (taylorWeight_nonneg hh.left)
    (mul_nonneg (mul_nonneg (mul_nonneg hH hH) hH) hH)
  (jet_rises (m := m) (T := T) (ε := ε) (h := h) hP hQ hK hF hN hα hβ (square_nonneg H)
      (start j).nonneg hT hε hh.left).elim (fun D hD => hD.elim (fun E hE =>
    (exists_level hE.left.right (FiniteRatio.sub_pos_iff.mpr room)).elim (fun M hM =>
      near_of_dyadic (K := ((one.add one).add (t.mul (D.mul (h.mul h))))) M
        (add_nonneg two (mul_nonneg ht (mul_nonneg hE.left.left (square_nonneg h))))
        (fun l hl =>
          let δ := dyadic l
          let v' := (v n j).approximation l
          have hδ : Le zero δ := (FiniteRatio.dyadic_pos l).left
          have le_one : Le δ one := FiniteRatio.dyadic_le_iff (k := Nat.zero).mpr (Nat.zero_le l)
          have grow {a w : FiniteRatio} (ha : Le zero a) (hw : Le zero w) : Le zero (a.add (w.mul
              δ)) :=
            add_nonneg ha (mul_nonneg hw hδ)
          have unit := FiniteRatio.zero_le_one
          let P' := (P.add (α.mul δ))
          let Q' := (Q.add (β.mul δ))
          let K' := (K.add ((H.mul H).mul δ))
          let F' := (F.add (one.mul δ))
          let N' := (N.add (one.mul δ))
          let C' := curvatureJetConstant P' Q' K' F' N'
          have r := d.rational hh hk l
          have rises := hE.right δ hδ le_one
          let X := (((F.add Q).mul (m.add (T.mul ((C.mul (h.mul h)).add ε)))).add (((F.add Q).mul
              h).mul ((F.add Q).mul h)))
          have small : Le (E.mul δ) (one.sub X) := hM l hl
          have room' : Le (((F'.add Q').mul ((m.add (one.mul δ)).add (T.mul ((C'.mul (h.mul h)).add
              ε)))).add (((F'.add Q').mul h).mul ((F'.add Q').mul h))) one :=
            le_trans rises.right (le_of_certificate small (prove rationalRing rationalRingLaws
                (.cons X (.cons E (.cons δ (Variables.nil rationalRing)))) (.add (.add e0 (.mul e1
                e2)) (.sub .one e0)) (.add .one (.mul e1 e2)) rfl))
          have bound : Le ((u n j).sub v').abs ((m.add (one.mul δ)).add (t.mul
              ((C'.mul (h.mul h)).add ε))) :=
            curvatureJet_error_rounded (T := T) (G := (F'.add Q')) hh hk.left steps
              (mul_nonneg (curvatureJetConstant_nonneg (grow hP hα) (grow hQ hβ)
                (grow hK (square_nonneg H)) (grow hF unit) (grow hN unit)) (square_nonneg h)) hε
              room' rounded
              (fun _ hl i => r.jet_residual hh h₁ hk.left steps (grow hP hα) (grow hQ hβ) hl i)
              (fun _ hl i => r.jet_second hh h₁ (grow hQ hβ) hl i)
              (fun i =>
                let a := (v Nat.zero i).approximation l
                let b := u Nat.zero i
                abs_le_congr (prove rationalRing rationalRingLaws (.cons a (.cons b (Variables.nil
                    rationalRing))) (.neg (.sub e0 e1)) (.sub e1 e0) rfl)
                  (le_trans (abs_neg_le ((near_approximation (v Nat.zero i) l).distance (start i)))
                    (le_of_equivalent (prove rationalRing rationalRingLaws (.cons δ (.cons m
                        (Variables.nil rationalRing))) (.add e0 e1) (.add e1 (.mul .one e0)) rfl))))
                        n hn j
          ((near_approximation (v n j) l).move (abs_le_congr
              (prove rationalRing rationalRingLaws (.cons (u n j) (.cons v' (Variables.nil
                  rationalRing))) (.neg (.sub e0 e1)) (.sub e1 e0) rfl) (abs_neg_le bound))).weaken
            (le_of_certificate (mul_le_mul_of_nonneg_left ht (mul_le_mul_of_nonneg_right
                (square_nonneg h) rises.left)) (prove rationalRing rationalRingLaws (.cons δ (.cons
                m (.cons t (.cons C' (.cons h (.cons ε (.cons C (.cons D (Variables.nil
                rationalRing))))))))) (.add (.add e0 (.add (.add e1 (.mul .one e0)) (.mul e2
                (.add (.mul e3 (.mul e4 e4)) e5)))) (.mul e2 (.mul (.add e6 (.mul e7 e0)) (.mul e4
                e4)))) (.add (.add (.add e1 (.mul e2 (.add (.mul e6 (.mul e4 e4)) e5)))
                (.mul (.add (.add .one .one) (.mul e2 (.mul e7 (.mul e4 e4)))) e0)) (.mul e2
                (.mul e3 (.mul e4 e4)))) rfl))))))

/-- **Second order of the jet scheme for a solution with real values.** Under the same hypotheses
let `u` solve the jet scheme exactly. If `G (m + T C h²) + (G h)² < 1`, then `u(n, j)` is within
`m + T C h²` of `v(n, j)` at every grid point with `n k ≤ T`. -/
theorem real_curvatureJet_convergence {v p : Nat → Int → RealNumber}
    {q : Nat → Int → Nat → RealNumber} (d : RealCurvatureSamples h k T P Q K F N v p q)
    (hh : Lt zero h) (h₁ : Le h one) (hk : Lt zero k) (steps : Le ((one.add one).mul k) (h.mul h))
    (hP : Le zero P) (hQ : Le zero Q) (hK : Le zero K) (hF : Le zero F) (hN : Le zero N)
    (room : Lt (((F.add Q).mul (m.add (T.mul ((curvatureJetConstant P Q K F N).mul (h.mul h))))).add
        (((F.add Q).mul h).mul ((F.add Q).mul h))) one)
    (scheme : ∀ l : Nat, Le ((ofNat l.succ).mul k) T → ∀ i, JetStep h k curvatureJetRate u l i)
    (start : ∀ i, Near (v Nat.zero i) (u Nat.zero i) m) (n : Nat) (hn : Le ((ofNat n).mul k) T)
    (j : Int) :
    Near (v n j) (u n j) (m.add (T.mul ((curvatureJetConstant P Q K F N).mul (h.mul h)))) :=
  let C := curvatureJetConstant P Q K F N
  let G := (F.add Q)
  let t := ((ofNat n).mul k)
  have hC : Le zero (C.mul (h.mul h)) :=
    mul_nonneg (curvatureJetConstant_nonneg hP hQ hK hF hN) (square_nonneg h)
  (real_curvatureJet_error (ε := zero) d hh h₁ hk steps hP hQ hK hF hN (le_refl zero)
    (FiniteRatio.lt_of_le_of_lt (le_of_equivalent
      (prove rationalRing rationalRingLaws (.cons G (.cons m (.cons T (.cons C (.cons h
          (Variables.nil rationalRing)))))) (.add (.mul e0 (.add e1 (.mul e2 (.add (.mul e3 (.mul e4
          e4)) .zero)))) (.mul (.mul e0 e4) (.mul e0 e4))) (.add (.mul e0 (.add e1 (.mul e2 (.mul e3
          (.mul e4 e4))))) (.mul (.mul e0 e4) (.mul e0 e4))) rfl)) room)
    (fun l hl i => (scheme l hl i).residual) start n hn j).weaken
    (le_of_certificate (mul_le_mul_of_nonneg_right hC hn) (prove rationalRing rationalRingLaws
        (.cons m (.cons t (.cons C (.cons h (.cons T (Variables.nil rationalRing))))))
        (.add (.add e0 (.mul e1 (.add (.mul e2 (.mul e3 e3)) .zero))) (.mul e4 (.mul e2 (.mul e3
        e3)))) (.add (.add e0 (.mul e4 (.mul e2 (.mul e3 e3)))) (.mul e1 (.mul e2 (.mul e3 e3))))
        rfl))

/-! ### The curved solution `arsinh (e⁻ᵗ cos x)` -/

/-- The sum `2/5 + 25/144` of the bounds of the second and of the fourth Taylor coefficient. -/
private def jetWeight : FiniteRatio := ((natDiv 2 5).add (natDiv 25 144))

/-- The constant of the jet scheme for the Taylor constants of `arsinh (e⁻ᵗ cos x)`. -/
private def jetConstant : FiniteRatio :=
  curvatureJetConstant (natDiv 1 5) (natDiv 25 144) zero (natDiv 2 5) (natDiv 1 3)

private theorem jetConstant_le : Le (jetConstant.add (natDiv 1 8)) one := FiniteRatio.ble_iff.mp rfl

private theorem jetWeight_le : Le ((jetWeight.add (jetWeight.mul jetWeight)).add (natDiv 1 16)) one
    :=
  FiniteRatio.ble_iff.mp rfl

private theorem jetWeight_le_one : Le jetWeight one := FiniteRatio.ble_iff.mp rfl

/-- **Error of the jet scheme for the solution `arsinh (e⁻ᵗ cos x)`.** For all steps with `h > 0`,
`k > 0`, `2 k ≤ h²` and `(1 + T) h² ≤ 1` let `u` satisfy the jet scheme up to rounding errors of at
most `k h² / 8`, with initial errors of at most `m ≤ h²`. Then `u(n, j)` is within `m + T h²` of the
solution at every grid point with `n k ≤ T`. -/
theorem cosineFlow_jet_error (hh : Lt zero h) (hk : Lt zero k) (steps : Le ((one.add one).mul k)
    (h.mul h))
    (small : Le ((one.add T).mul (h.mul h)) one) (hm : Le m (h.mul h))
    (rounded : ∀ l : Nat, Le ((ofNat l.succ).mul k) T → ∀ i,
      JetResidual h k ((natDiv 1 8).mul (h.mul h)) curvatureJetRate u l i)
    (start : ∀ i, Near (cosineFlowGrid h k Nat.zero i) (u Nat.zero i) m) (n : Nat)
    (hn : Le ((ofNat n).mul k) T) (j : Int) :
    Near (cosineFlowGrid h k n j) (u n j) (m.add (T.mul (h.mul h))) :=
  let H := (h.mul h)
  let G := jetWeight
  let C := jetConstant
  let r := natDiv 1 8
  let s := natDiv 1 16
  let t := ((ofNat n).mul k)
  have hH : Lt zero H := FiniteRatio.mul_pos hh hh
  have ht : Le zero t := mul_nonneg (ofNat_nonneg n) hk.left
  have hT : Le zero T := le_trans ht hn
  have hTH : Le zero (T.mul H) := mul_nonneg hT hH.left
  have hG : Le zero G := add_nonneg (FiniteRatio.natDiv_nonneg _ _) (FiniteRatio.natDiv_nonneg _ _)
  have h₁ : Le h one := (FiniteRatio.le_total h one).elim (fun l => l) (fun large =>
    le_trans (le_of_equivalent (prove rationalRing rationalRingLaws (.cons h (Variables.nil
        rationalRing)) e0 (.mul e0 .one) rfl)) (le_trans (mul_le_mul_of_nonneg_left hh.left large)
      (le_trans (le_of_certificate hTH (prove rationalRing rationalRingLaws (.cons H (.cons T
          (Variables.nil rationalRing))) (.add e0 (.mul e1 e0)) (.add (.mul (.add .one e1) e0)
          .zero) rfl)) small)))
  have rest : Lt zero (s.mul H) := FiniteRatio.mul_pos
    (FiniteRatio.natDiv_pos (Nat.zero_lt_succ Nat.zero) _) hH
  have constant : Le ((C.add r).mul H) (one.mul H) := mul_le_mul_of_nonneg_right hH.left
      jetConstant_le
  have total : Le (((G.mul (m.add (T.mul ((C.mul H).add (r.mul H))))).add ((G.mul h).mul (G.mul
      h))).add (s.mul H)) one := le_trans
    (le_of_certificate (add_le_add (mul_le_mul_of_nonneg_left hG hm) (add_le_add
        (mul_le_mul_of_nonneg_left (mul_nonneg hG hT) constant) (add_le_add
        (mul_le_mul_of_nonneg_right hTH jetWeight_le_one) (mul_le_mul_of_nonneg_right hH.left
        jetWeight_le)))) (prove rationalRing rationalRingLaws (.cons G (.cons m (.cons T (.cons C
        (.cons h (.cons r (.cons s (Variables.nil rationalRing))))))))
        (.add (.add (.add (.mul e0 (.add e1 (.mul e2 (.add (.mul e3 (.mul e4 e4)) (.mul e5 (.mul e4
        e4)))))) (.mul (.mul e0 e4) (.mul e0 e4))) (.mul e6 (.mul e4 e4))) (.add (.mul e0 (.mul e4
        e4)) (.add (.mul (.mul e0 e2) (.mul .one (.mul e4 e4))) (.add (.mul .one (.mul e2 (.mul e4
        e4))) (.mul .one (.mul e4 e4)))))) (.add (.mul (.add .one e2) (.mul e4 e4)) (.add (.mul e0
        e1) (.add (.mul (.mul e0 e2) (.mul (.add e3 e5) (.mul e4 e4))) (.add (.mul e0 (.mul e2
        (.mul e4 e4))) (.mul (.add (.add e0 (.mul e0 e0)) e6) (.mul e4 e4)))))) rfl)) small
  (real_curvatureJet_error (cosineFlow_samples h T hk.left) hh h₁ hk steps
    (FiniteRatio.natDiv_nonneg _ _) (FiniteRatio.natDiv_nonneg _ _) (le_refl zero)
    (FiniteRatio.natDiv_nonneg _ _) (FiniteRatio.natDiv_nonneg _ _)
    (mul_nonneg (FiniteRatio.natDiv_nonneg _ _) hH.left)
    (FiniteRatio.lt_of_lt_of_le (FiniteRatio.lt_add_of_pos rest _) total) rounded start n hn
    j).weaken
    (le_of_certificate (add_le_add (mul_le_mul_of_nonneg_left ht constant)
        (mul_le_mul_of_nonneg_right hH.left hn)) (prove rationalRing rationalRingLaws (.cons m
        (.cons t (.cons C (.cons H (.cons r (.cons T (Variables.nil rationalRing)))))))
        (.add (.add e0 (.mul e1 (.add (.mul e2 e3) (.mul e4 e3)))) (.add (.mul e1 (.mul .one e3))
        (.mul e5 e3))) (.add (.add e0 (.mul e5 e3)) (.add (.mul e1 (.mul (.add e2 e4) e3)) (.mul e1
        e3))) rfl))

/-- The values of the jet scheme with the initial row `a` and the rounding `c` of every new value.
-/
def jetFlowValues (h k : FiniteRatio) (c : FiniteRatio → FiniteRatio) (a : Int → FiniteRatio) :
    Nat → Int → FiniteRatio :=
  Nat.rec (motive := fun _ => Int → FiniteRatio) a (fun _ u i =>
    let b := threeJet rationalRing (halfInv h) (u (i.sub Int.one)) (u i) (u (i.add Int.one))
    c ((u i).add (k.mul (curvatureRate (b.j1) (b.j2)))))

/-- These values satisfy the jet scheme up to the error of the rounding. -/
theorem jetFlowValues_step {c : FiniteRatio → FiniteRatio} (hc : ∀ x, Le ((c x).sub x).abs (k.mul
    ε))
    (a : Int → FiniteRatio) (n : Nat) (i : Int) :
    JetResidual h k ε curvatureJetRate (jetFlowValues h k c a) n i := hc _

/-- The values of the jet scheme for `arsinh (e⁻ᵗ cos x)`. The initial row is the lower end of the
interval for `arsinh (cos x)` at a level `s` with `2⁻ˢ ≤ h²`, and every new value is rounded to a
multiple of `2⁻ʳ` with `2⁻ʳ ≤ k h² / 8`. -/
def cosineFlowJetValues (h k : FiniteRatio) : Nat → Int → FiniteRatio :=
  jetFlowValues h k (roundDyadic (dyadicLevel (k.mul ((natDiv 1 8).mul (h.mul h)))))
    (fun i => (cosineFlowGrid h k Nat.zero i).approximation (dyadicLevel (h.mul h)))

/-- **The jet scheme for a curved solution.** For all steps with `h > 0`, `k > 0`, `2 k ≤ h²` and
`(1 + T) h² ≤ 1` and for every grid point of the line with `t = n k ≤ T` the rational number
computed by the jet scheme differs from `arsinh (e⁻ᵗ cos x)` by at most `(1 + T) h²`. -/
theorem cosineFlow_jet_explicit (hh : Lt zero h) (hk : Lt zero k) (steps : Le ((one.add one).mul k)
    (h.mul h))
    (small : Le ((one.add T).mul (h.mul h)) one) (n : Nat) (hn : Le ((ofNat n).mul k) T) (j : Int) :
    Near (cosineFlow ((ofNat n).mul k) ((ofInt j).mul h)) (cosineFlowJetValues h k n j)
      ((one.add T).mul (h.mul h)) :=
  let H := (h.mul h)
  have hH : Lt zero H := FiniteRatio.mul_pos hh hh
  let d := dyadic (dyadicLevel H)
  have initial : Le d H := FiniteRatio.dyadic_dyadicLevel_le hH
  have step := FiniteRatio.dyadic_dyadicLevel_le
    (FiniteRatio.mul_pos hk (FiniteRatio.mul_pos
      (FiniteRatio.natDiv_pos (Nat.zero_lt_succ Nat.zero) 8) hH))
  (cosineFlow_jet_error (u := cosineFlowJetValues h k) hh hk steps small initial
    (fun l _ i => jetFlowValues_step (fun x => le_trans (roundDyadic_error _ x) step) _ l i)
    (fun _ => near_approximation _ _) n hn j).weaken
    (le_of_certificate initial (prove rationalRing rationalRingLaws (.cons d (.cons T (.cons H
        (Variables.nil rationalRing)))) (.add (.add e0 (.mul e1 e2)) e2) (.add (.mul (.add .one e1)
        e2) e0) rfl))

end Omega.GridScheme
