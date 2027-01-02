/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.GridScheme.Jet.Taylor
public import OmegaMath.Calculus.GridScheme.Jet.Parabolic
public import OmegaMath.Calculus.GridScheme.Jet.Compound

/-!
Omega original.

Convergence of the jet scheme for a parabolic equation `u_t = F(u, u_x, u_xx / 2)`. For samples of a
solution with Taylor bounds the error is at most an explicit constant times the initial error plus
`T (P k + C h²)`. The constant depends on the Lipschitz constant in `u` and on the time `T`, and not
on the steps. The semilinear heat equation is an example, and the polynomial
`x⁴ + 12 x² t + 12 t²` gives samples of a solution of the heat equation for all steps.
-/

noncomputable section

@[expose] public section

namespace Omega.GridScheme

open Omega.Polynomial (Expr Variables prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one ofNat)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans add_congr mul_congr)
open FiniteRatio (le_refl le_trans le_congr add_le_add le_of_equivalent ge_of_equivalent)
open FiniteRatio (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)

variable {h k T P Q K N Λ M m α β : FiniteRatio}
  {F : Nat → Int → RingJet2 FiniteRatio → FiniteRatio} {u v p : Nat → Int → FiniteRatio}
  {q : Nat → Int → Nat → FiniteRatio}

/-- Samples of a solution of `u_t = F(u, u_x, u_xx / 2)` on the grid with the steps `k` in time and
`h` in place up to the time `T`. The number `p n j` is the time derivative, and `q n j i` is the
`i`-th derivative in place divided by `i!`. The Taylor errors are at most `P k²` in time and `Q h⁴`
in place, and the equation holds up to `K h²`. The product of `M` and the third coefficient in place
is at most `N`, where `M` is the Lipschitz constant of `F` in the slope. -/
structure ParabolicSamples (h k T P Q K M N : FiniteRatio)
    (F : Nat → Int → RingJet2 FiniteRatio → FiniteRatio) (v p : Nat → Int → FiniteRatio)
    (q : Nat → Int → Nat → FiniteRatio) : Prop where
  /-- The value one step later. -/
  later : ∀ n : Nat, Le ((ofNat n.succ).mul k) T → ∀ i,
    Le ((v n.succ i).sub ((v n i).add ((p n i).mul k))).abs (P.mul (k.mul k))
  /-- The values at the two neighbours. -/
  place : ∀ n : Nat, Le ((ofNat n.succ).mul k) T → ∀ i, TaylorPair h (Q.mul (((h.mul h).mul h).mul
      h)) (v n i)
    (q n i Nat.one) (q n i Nat.one.succ) (q n i Nat.one.succ.succ) (v n ((i.add Int.one)))
    (v n ((i.sub Int.one)))
  /-- The differential equation. -/
  equation : ∀ n : Nat, Le ((ofNat n.succ).mul k) T → ∀ i,
    Le ((p n i).sub (F n i ⟨v n i, q n i Nat.one, q n i Nat.one.succ⟩)).abs (K.mul (h.mul h))
  /-- The bound of the third coefficient. -/
  third : ∀ n : Nat, Le ((ofNat n.succ).mul k) T → ∀ i,
    Le (M.mul (q n i Nat.one.succ.succ).abs) N

/-- A function whose slope lies between `α ≥ 0` and `β` is Lipschitz with the constant `β`. -/
theorem SlopeBetween.abs_le {G : FiniteRatio → FiniteRatio} (hG : SlopeBetween α β G)
    (hα : Le zero α) (c d : FiniteRatio) : Le ((G c).sub (G d)).abs (β.mul (c.sub d).abs) :=
  have ordered {c d : FiniteRatio} (l : Le c d) : Le ((G d).sub (G c)).abs (β.mul (d.sub c).abs) :=
    have g := hG c d l
    have hd : Le zero (d.sub c) := FiniteRatio.sub_nonneg_iff.mpr l
    le_trans (le_of_equivalent (FiniteRatio.abs_of_nonneg (le_trans (mul_nonneg hα hd) g.left)))
      (le_trans g.right (ge_of_equivalent
        (mul_congr (equivalent_refl β) (FiniteRatio.abs_of_nonneg hd))))
  (FiniteRatio.le_total c d).elim
    (fun l => le_trans (le_of_equivalent (FiniteRatio.abs_sub_comm _ _)) (le_trans (ordered l)
      (le_of_equivalent (mul_congr (equivalent_refl β) (FiniteRatio.abs_sub_comm _ _)))))
    (fun l => ordered l)

/-- **The residual of the jet scheme for a parabolic equation.** For `0 ≤ h ≤ 1` and `k ≥ 0` the
samples satisfy the jet scheme up to `k (P k + (K + β Q + N + M Q) h²)`. -/
theorem ParabolicSamples.residual (d : ParabolicSamples h k T P Q K M N F v p q) (hh : Lt zero h)
    (h₁ : Le h one) (hk : Le zero k) (hα : Le zero α) (hβ : Le zero β) (hM : Le zero M)
    (hQ : Le zero Q) (slope : ∀ n i x y, SlopeBetween α β (fun c => F n i ⟨x, y, c⟩))
    (lipschitz : ∀ n i x y x' y' c, Le ((F n i ⟨x, y, c⟩).sub (F n i ⟨x', y', c⟩)).abs
      ((Λ.mul (x.sub x').abs).add (M.mul (y.sub y').abs)))
    {n : Nat} (hn : Le ((ofNat n.succ).mul k) T) (i : Int) :
    JetResidual h k ((P.mul k).add ((((K.add (β.mul Q)).add N).add (M.mul Q)).mul (h.mul h)))
      F v n i :=
  let b := gridJet h v n i
  let w := v n i
  let x := q n i Nat.one
  let c := q n i Nat.one.succ
  let t := (q n i Nat.one.succ.succ).abs
  let s := (h.mul h)
  let f := F n i b
  let f₁ := F n i ⟨w, b.j1, c⟩
  let f₂ := F n i ⟨w, x, c⟩
  have near := TaylorPair.threeJet_near hh (d.place n hn i)
  have hs : Le zero s := square_nonneg h
  have second : Le (f.sub f₁).abs (β.mul (Q.mul s)) :=
    le_trans ((slope n i w b.j1).abs_le hα b.j2 c) (mul_le_mul_of_nonneg_left hβ near.right)
  have first : Le (f₁.sub f₂).abs ((N.add (M.mul Q)).mul s) :=
    have zero_abs : Equivalent (w.sub w).abs zero := equivalent_trans
      (FiniteRatio.abs_congr (prove rationalRing rationalRingLaws (.cons w (Variables.nil
          rationalRing)) (.sub e0 e0) .zero rfl)) (FiniteRatio.abs_of_nonneg (le_refl zero))
    (le_of_certificate (add_le_add (lipschitz n i w b.j1 w x c) (add_le_add (le_of_equivalent
        (mul_congr (equivalent_refl Λ) zero_abs)) (add_le_add (mul_le_mul_of_nonneg_left hM
        near.left) (add_le_add (mul_le_mul_of_nonneg_right hs (d.third n hn i))
        (mul_le_mul_of_nonneg_left (mul_nonneg (mul_nonneg hM hQ) hs) h₁))))) (prove rationalRing
        rationalRingLaws (.cons (f₁.sub f₂).abs (.cons Λ (.cons (w.sub w).abs (.cons M (.cons
        (b.j1.sub x).abs (.cons t (.cons h (.cons Q (.cons N (Variables.nil rationalRing))))))))))
        (.add e0 (.add (.add (.mul e1 e2) (.mul e3 e4)) (.add (.mul e1 .zero) (.add (.mul e3
        (.add (.mul e5 (.mul e6 e6)) (.mul e7 (.mul (.mul e6 e6) e6))))
        (.add (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
        (.mul e6 e6)) (.mul (.mul (.mul e3 e7) (.mul e6 e6)) .one))))))
        (.add (.mul (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
        .zero))))))))) (.mul e3 e7)) (.mul e6 e6)) (.add e0 (.add (.mul e1 e2) (.add (.mul e3 e4)
        (.add (.mul (.mul e3 e5) (.mul e6 e6)) (.mul (.mul (.mul e3 e7) (.mul e6 e6)) e6)))))) rfl))
  abs_le_congr
    (prove rationalRing rationalRingLaws (.cons (v n.succ i) (.cons w (.cons (p n i) (.cons k (.cons
        f₂ (.cons f (.cons f₁ (Variables.nil rationalRing)))))))) (.sub (.add (.sub e0 (.add e1
        (.mul e2 e3))) (.mul e3 (.sub e2 e4))) (.mul e3 (.add (.sub e5 e6) (.sub e6 e4)))) (.sub e0
        (.add e1 (.mul e3 e5))) rfl)
    (le_trans (abs_sub_le (abs_add_le (d.later n hn i) (abs_mul_le hk (d.equation n hn i)))
        (abs_mul_le hk (abs_add_le second first)))
      (le_of_equivalent (prove rationalRing rationalRingLaws (.cons P (.cons k (.cons K (.cons h
          (.cons β (.cons Q (.cons N (.cons M (Variables.nil rationalRing)))))))))
          (.add (.add (.mul e0 (.mul e1 e1)) (.mul e1 (.mul e2 (.mul e3 e3)))) (.mul e1
          (.add (.mul e4 (.mul e5 (.mul e3 e3))) (.mul (.add e6 (.mul e7 e5)) (.mul e3 e3)))))
          (.mul e1 (.add (.mul e0 e1) (.mul (.add (.add (.add e2 (.mul e4 e5)) e6) (.mul e7 e5))
          (.mul e3 e3)))) rfl)))

/-- **Convergence of the jet scheme for a parabolic equation.** Let `F` increase in the second
coefficient with a slope between `α` and `β`, and let it be Lipschitz in the value and in the slope
with the constants `Λ` and `M`. Let `0 < h ≤ 1`, `h M ≤ α` and `k β ≤ h²`, and let the initial error
be at most `m`. Then the error at every grid point with `n k ≤ T` is at most
`E (m + T (P k + C h²))` with `C = K + β Q + N + M Q` and `E = compoundBound (Λ T)`, and the number
`E` does not depend on the steps. -/
theorem parabolic_convergence (d : ParabolicSamples h k T P Q K M N F v p q) (hh : Lt zero h)
    (h₁ : Le h one) (hk : Le zero k) (hΛ : Le zero Λ) (hM : Le zero M)
    (transport : Le (h.mul M) α) (steps : Le (k.mul β) (h.mul h)) (hP : Le zero P) (hQ : Le zero Q)
    (hK : Le zero K) (hN : Le zero N)
    (slope : ∀ n i x y, SlopeBetween α β (fun c => F n i ⟨x, y, c⟩))
    (lipschitz : ∀ n i x y x' y' c, Le ((F n i ⟨x, y, c⟩).sub (F n i ⟨x', y', c⟩)).abs
      ((Λ.mul (x.sub x').abs).add (M.mul (y.sub y').abs)))
    (scheme : ∀ l : Nat, Le ((ofNat l.succ).mul k) T → ∀ i, JetStep h k F u l i)
    (start : ∀ i, Le ((u Nat.zero i).sub (v Nat.zero i)).abs m) (n : Nat)
    (hn : Le ((ofNat n).mul k) T) (j : Int) :
    Le ((u n j).sub (v n j)).abs ((compoundBound (Λ.mul T)).mul (m.add (T.mul ((P.mul k).add
        ((((K.add (β.mul Q)).add N).add (M.mul Q)).mul (h.mul h)))))) :=
  have hα : Le zero α := le_trans (mul_nonneg hh.left hM) transport
  have hβ : Le zero β := le_trans hα (slope Nat.zero Int.zero zero zero).le
  have hτ : Le zero ((P.mul k).add ((((K.add (β.mul Q)).add N).add (M.mul Q)).mul (h.mul h))) :=
    add_nonneg (mul_nonneg hP hk) (mul_nonneg (add_nonneg (add_nonneg (add_nonneg hK
      (mul_nonneg hβ hQ)) hN) (mul_nonneg hM hQ)) (square_nonneg h))
  have inside {l : Nat} (hl : Nat.lt l n) : Le ((ofNat l.succ).mul k) T :=
    le_trans (mul_le_mul_of_nonneg_right hk (ofNat_le hl)) hn
  le_trans (parabolic_error hh hk hΛ hM transport steps (fun l _ i => slope l i)
      (fun l _ i x y _ _ => lipschitz l i x y _ _ _) (fun l hl => scheme l (inside hl))
      (fun _ hl i => d.residual hh h₁ hk hα hβ hM hQ slope lipschitz (inside hl) i) start j)
    (stepMajorant_le_compound hk hΛ hτ (nonneg_of_abs_le (start Int.zero)) hn)

/-! ### The semilinear heat equation -/

/-- **Convergence for the semilinear heat equation** `u_t = u_xx + f(u)`. Let `f` be Lipschitz with
the constant `Λ`, and let `0 < h ≤ 1` and `0 ≤ 2 k ≤ h²`. Then the error at every grid point with
`n k ≤ T` is at most `E (m + T (P k + (K + 2 Q) h²))` with `E = compoundBound (Λ T)`. No bound of
the third derivative in place is needed. -/
theorem heat_convergence {f : Nat → Int → FiniteRatio → FiniteRatio}
    (d : ParabolicSamples h k T P Q K zero zero (heatRate f) v p q) (hh : Lt zero h)
    (h₁ : Le h one) (hk : Le zero k) (hΛ : Le zero Λ) (steps : Le ((one.add one).mul k) (h.mul h))
    (hP : Le zero P) (hQ : Le zero Q) (hK : Le zero K)
    (lipschitz : ∀ n i x y, Le ((f n i x).sub (f n i y)).abs (Λ.mul (x.sub y).abs))
    (scheme : ∀ l : Nat, Le ((ofNat l.succ).mul k) T → ∀ i, JetStep h k (heatRate f) u l i)
    (start : ∀ i, Le ((u Nat.zero i).sub (v Nat.zero i)).abs m) (n : Nat)
    (hn : Le ((ofNat n).mul k) T) (j : Int) :
    Le ((u n j).sub (v n j)).abs
      ((compoundBound (Λ.mul T)).mul (m.add (T.mul ((P.mul k).add ((K.add ((one.add one).mul Q)).mul
          (h.mul h)))))) :=
  let E := compoundBound (Λ.mul T)
  le_trans (parabolic_convergence (F := heatRate f) (α := (one.add one)) (β := (one.add one)) d hh
      h₁ hk hΛ
      (le_refl zero) (le_trans (le_of_equivalent (FiniteRatio.mul_zero h)) (ofNat_nonneg
          Nat.one.succ))
      (le_trans (le_of_equivalent (FiniteRatio.mul_comm k _)) steps) hP hQ hK (le_refl zero)
      (fun n i x _ c d _ =>
        have e : Equivalent ((one.add one).mul (d.sub c)) (((d.add d).add (f n i x)).sub
            ((c.add c).add (f n i x))) :=
          prove rationalRing rationalRingLaws (.cons d (.cons c (.cons (f n i x) (Variables.nil
              rationalRing)))) (.mul (.add .one .one) (.sub e0 e1)) (.sub (.add (.add e0 e0) e2)
              (.add (.add e1 e1) e2)) rfl
        And.intro (le_of_equivalent e) (ge_of_equivalent e))
      (fun n i x y x' y' c => le_trans (abs_le_congr (prove rationalRing rationalRingLaws (.cons
          (f n i x) (.cons (f n i x') (.cons c (Variables.nil rationalRing)))) (.sub e0 e1)
          (.sub (.add (.add e2 e2) e0) (.add (.add e2 e2) e1)) rfl) (lipschitz n i x x'))
        (le_of_equivalent (prove rationalRing rationalRingLaws (.cons Λ (.cons (x.sub x').abs (.cons
            (y.sub y').abs (Variables.nil rationalRing)))) (.mul e0 e1) (.add (.mul e0 e1)
            (.mul .zero e2)) rfl)))
      scheme start n hn j)
    (le_of_equivalent (prove rationalRing rationalRingLaws (.cons E (.cons m (.cons T (.cons P
        (.cons k (.cons K (.cons Q (.cons h (Variables.nil rationalRing))))))))) (.mul e0 (.add e1
        (.mul e2 (.add (.mul e3 e4) (.mul (.add (.add (.add e5 (.mul (.add .one .one) e6)) .zero)
        (.mul .zero e6)) (.mul e7 e7)))))) (.mul e0 (.add e1 (.mul e2 (.add (.mul e3 e4)
        (.mul (.add e5 (.mul (.add .one .one) e6)) (.mul e7 e7)))))) rfl))

/-- The values `x⁴ + 12 x² t + 12 t²` of a solution of the heat equation at `x = i h`, `t = n k`. -/
def heatQuartic (h k : FiniteRatio) (n : Nat) (i : Int) : FiniteRatio :=
  let x := ((FiniteRatio.ofInt i).mul h)
  let t := ((ofNat n).mul k)
  (((((x.mul x).mul x).mul x).add ((((((((((((one.add one).add one).add one).add one).add one).add
      one).add one).add one).add one).add one).add one).mul ((x.mul x).mul t))).add
      ((((((((((((one.add one).add one).add one).add one).add one).add one).add one).add one).add
      one).add one).add one).mul (t.mul t)))

/-- **Samples for all steps.** The polynomial `x⁴ + 12 x² t + 12 t²` solves `u_t = u_xx`. Its values
are samples with `P = 12`, `Q = 1` and `K = N = 0`, for all steps `h`, `k` and all times `T`. -/
theorem heatQuartic_samples (h k T : FiniteRatio) :
    ParabolicSamples h k T (((((((((((one.add one).add one).add one).add one).add one).add one).add
        one).add one).add one).add one).add one) one zero zero zero (heatRate (fun _ _ _ => zero))
      (heatQuartic h k)
      (fun n i => (((((((((((((one.add one).add one).add one).add one).add one).add one).add
          one).add one).add one).add one).add one).mul (((FiniteRatio.ofInt i).mul h).mul
          ((FiniteRatio.ofInt i).mul h))).add
          ((((((((((((((((((((((((one.add one).add one).add one).add one).add one).add one).add
          one).add one).add one).add one).add one).add one).add one).add one).add one).add one).add
          one).add one).add one).add one).add one).add one).add one).mul ((ofNat n).mul k))))
      (fun n i m => Nat.casesOn (motive := fun _ => FiniteRatio) m zero (fun m =>
        Nat.casesOn (motive := fun _ => FiniteRatio) m
          (((((one.add one).add one).add one).mul ((((FiniteRatio.ofInt i).mul h).mul
              ((FiniteRatio.ofInt i).mul h)).mul ((FiniteRatio.ofInt i).mul h))).add
              (((((((((((((((((((((((((one.add one).add one).add one).add one).add one).add one).add
              one).add one).add one).add one).add one).add one).add one).add one).add one).add
              one).add one).add one).add one).add one).add one).add one).add one).mul
              ((FiniteRatio.ofInt i).mul h)).mul ((ofNat n).mul k)))
          (fun m => Nat.casesOn (motive := fun _ => FiniteRatio) m
            (((((((one.add one).add one).add one).add one).add one).mul (((FiniteRatio.ofInt i).mul
                h).mul ((FiniteRatio.ofInt i).mul h))).add
                ((((((((((((one.add one).add one).add one).add one).add one).add one).add one).add
                one).add one).add one).add one).mul ((ofNat n).mul k)))
            (fun _ => ((((one.add one).add one).add one).mul ((FiniteRatio.ofInt i).mul h)))))) :=
  have h4 : Le zero (one.mul (((h.mul h).mul h).mul h)) := le_trans (mul_nonneg (square_nonneg h)
      (square_nonneg h))
    (le_of_equivalent (prove rationalRing rationalRingLaws (.cons h (Variables.nil rationalRing))
        (.mul (.mul e0 e0) (.mul e0 e0)) (.mul .one (.mul (.mul (.mul e0 e0) e0) e0)) rfl))
  have hk : Le zero ((((((((((((one.add one).add one).add one).add one).add one).add one).add
      one).add one).add one).add one).add one).mul (k.mul k)) := mul_nonneg (ofNat_nonneg
    (Nat.zero.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ)) (square_nonneg k)
  have exact {x y : FiniteRatio} (hy : Le zero y) (e : Equivalent y x) : Le x.abs y :=
    abs_le_congr e (le_of_equivalent (FiniteRatio.abs_of_nonneg hy))
  { later := fun n _ i =>
      let x := ((FiniteRatio.ofInt i).mul h)
      let t := ofNat n
      let s := ofNat n.succ
      have es : Equivalent s (t.add one) := ofNat_succ n
      exact hk (eqv_of_certificate (add_congr (equivalent_symm (mul_congr (equivalent_refl
          (((((((((((((one.add one).add one).add one).add one).add one).add one).add one).add
          one).add one).add one).add one).mul (x.mul x)).mul k)) es)) (equivalent_symm (mul_congr
          (equivalent_refl ((((((((((((one.add one).add one).add one).add one).add one).add one).add
          one).add one).add one).add one).add one).mul (k.mul k))) (mul_congr es es)))) (prove
          rationalRing rationalRingLaws (.cons k (.cons x (.cons s (.cons t (Variables.nil
          rationalRing))))) (.add (.mul
          (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one)
          .one) .one) .one) .one) .one) .one) .one) .one) (.mul e0 e0))
          (.add (.mul (.mul (.mul (.add
          (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one)
          .one) .one) .one) .one) .one) .one) .one) (.mul e1 e1)) e0) e2)
          (.mul (.mul (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one)
          .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) (.mul e0 e0)) (.mul e2 e2))))
          (.add (.sub (.add (.add (.mul (.mul (.mul e1 e1) e1) e1)
          (.mul (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one)
          .one) .one) .one) .one) .one) .one) .one) .one) .one) (.mul (.mul e1 e1) (.mul e2 e0))))
          (.mul (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one)
          .one) .one) .one) .one) .one) .one) .one) .one) .one) (.mul (.mul e2 e0) (.mul e2 e0))))
          (.add (.add (.add (.mul (.mul (.mul e1 e1) e1) e1)
          (.mul (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one)
          .one) .one) .one) .one) .one) .one) .one) .one) .one) (.mul (.mul e1 e1) (.mul e3 e0))))
          (.mul (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one)
          .one) .one) .one) .one) .one) .one) .one) .one) .one) (.mul (.mul e3 e0) (.mul e3 e0))))
          (.mul (.add (.mul (.add (.add
          (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one)
          .one) .one) .one) .one) .one) .one) (.mul e1 e1))
          (.mul (.add (.add (.add (.add
          (.add (.add (.add (.add (.add
          (.add (.add (.add (.add (.add
          (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one)
          .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one)
          .one) .one) .one) (.mul e3 e0))) e0)))
          (.add (.mul (.mul (.mul (.add
          (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one)
          .one) .one) .one) .one) .one) .one) .one) (.mul e1 e1)) e0) (.add e3 .one))
          (.mul (.mul (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one)
          .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) (.mul e0 e0)) (.mul (.add e3
          .one) (.add e3 .one))))) rfl))
    place := fun n _ i =>
      let x := FiniteRatio.ofInt i
      let y := FiniteRatio.ofInt (i.add Int.one)
      let z := FiniteRatio.ofInt (i.sub Int.one)
      let t := ((ofNat n).mul k)
      have square {a b : FiniteRatio} (e : Equivalent a b) : Equivalent (a.mul a) (b.mul b) :=
        mul_congr e e
      have fourth {a b : FiniteRatio} (e : Equivalent a b) : Equivalent (((a.mul a).mul a).mul a)
          (((b.mul b).mul b).mul b) :=
        mul_congr (mul_congr (mul_congr e e) e) e
      have ey : Equivalent (y.mul h) ((x.mul h).add h) :=
        eqv_of_certificate (mul_congr (ofInt_succ i) (equivalent_refl h)) (prove rationalRing
            rationalRingLaws (.cons y (.cons h (.cons x (Variables.nil rationalRing))))
            (.add (.mul e0 e1) (.mul (.add e2 .one) e1)) (.add (.add (.mul e2 e1) e1) (.mul e0 e1))
            rfl)
      have ez : Equivalent (z.mul h) ((x.mul h).sub h) :=
        eqv_of_certificate (mul_congr (ofInt_pred i) (equivalent_refl h)) (prove rationalRing
            rationalRingLaws (.cons z (.cons h (.cons x (Variables.nil rationalRing))))
            (.add (.mul e0 e1) (.mul (.sub e2 .one) e1)) (.add (.sub (.mul e2 e1) e1) (.mul e0 e1))
            rfl)
      And.intro
        (exact h4 (eqv_of_certificate (add_congr (equivalent_symm (fourth ey)) (equivalent_symm
            (mul_congr (equivalent_refl ((((((((((((one.add one).add one).add one).add one).add
            one).add one).add one).add one).add one).add one).add one).mul t)) (square ey)))) (prove
            rationalRing rationalRingLaws (.cons h (.cons y (.cons t (.cons x (Variables.nil
            rationalRing))))) (.add (.mul .one (.mul (.mul (.mul e0 e0) e0) e0))
            (.add (.mul (.mul (.mul (.mul e1 e0) (.mul e1 e0)) (.mul e1 e0)) (.mul e1 e0))
            (.mul (.mul (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one)
            .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) e2) (.mul (.mul e1 e0)
            (.mul e1 e0))))) (.add (.sub (.add (.add (.mul (.mul (.mul (.mul e1 e0) (.mul e1 e0))
            (.mul e1 e0)) (.mul e1 e0))
            (.mul (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one)
            .one) .one) .one) .one) .one) .one) .one) .one) .one) (.mul (.mul (.mul e1 e0) (.mul e1
            e0)) e2))) (.mul (.add (.add
            (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one)
            .one) .one) .one) .one) .one) .one) (.mul e2 e2)))
            (.add (.add (.add (.add (.add (.mul (.mul (.mul (.mul e3 e0) (.mul e3 e0)) (.mul e3 e0))
            (.mul e3 e0)) (.mul (.add
            (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one)
            .one) .one) .one) .one) .one) .one) .one) (.mul (.mul (.mul e3 e0) (.mul e3 e0)) e2)))
            (.mul (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one)
            .one) .one) .one) .one) .one) .one) .one) .one) .one) (.mul e2 e2)))
            (.mul (.add (.mul (.add (.add (.add .one .one) .one) .one) (.mul (.mul (.mul e3 e0)
            (.mul e3 e0)) (.mul e3 e0)))
            (.mul (.mul (.add (.add (.add
            (.add (.add (.add (.add (.add
            (.add (.add (.add (.add (.add
            (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one)
            .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one)
            .one) .one) .one) .one) .one) (.mul e3 e0)) e2)) e0))
            (.mul (.add (.mul (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one)
            (.mul (.mul e3 e0) (.mul e3 e0)))
            (.mul (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one)
            .one) .one) .one) .one) .one) .one) .one) .one) .one) e2)) (.mul e0 e0)))
            (.mul (.mul (.add (.add (.add .one .one) .one) .one) (.mul e3 e0)) (.mul (.mul e0 e0)
            e0)))) (.add (.mul (.mul (.mul (.add (.mul e3 e0) e0) (.add (.mul e3 e0) e0))
            (.add (.mul e3 e0) e0)) (.add (.mul e3 e0) e0))
            (.mul (.mul (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one)
            .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) e2) (.mul (.add (.mul e3 e0)
            e0) (.add (.mul e3 e0) e0))))) rfl)))
        (exact h4 (eqv_of_certificate (add_congr (equivalent_symm (fourth ez)) (equivalent_symm
            (mul_congr (equivalent_refl ((((((((((((one.add one).add one).add one).add one).add
            one).add one).add one).add one).add one).add one).add one).mul t)) (square ez)))) (prove
            rationalRing rationalRingLaws (.cons h (.cons z (.cons t (.cons x (Variables.nil
            rationalRing))))) (.add (.mul .one (.mul (.mul (.mul e0 e0) e0) e0))
            (.add (.mul (.mul (.mul (.mul e1 e0) (.mul e1 e0)) (.mul e1 e0)) (.mul e1 e0))
            (.mul (.mul (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one)
            .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) e2) (.mul (.mul e1 e0)
            (.mul e1 e0))))) (.add (.sub (.add (.add (.mul (.mul (.mul (.mul e1 e0) (.mul e1 e0))
            (.mul e1 e0)) (.mul e1 e0))
            (.mul (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one)
            .one) .one) .one) .one) .one) .one) .one) .one) .one) (.mul (.mul (.mul e1 e0) (.mul e1
            e0)) e2))) (.mul (.add (.add
            (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one)
            .one) .one) .one) .one) .one) .one) (.mul e2 e2)))
            (.add (.add (.add (.add (.add (.mul (.mul (.mul (.mul e3 e0) (.mul e3 e0)) (.mul e3 e0))
            (.mul e3 e0)) (.mul (.add
            (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one)
            .one) .one) .one) .one) .one) .one) .one) (.mul (.mul (.mul e3 e0) (.mul e3 e0)) e2)))
            (.mul (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one)
            .one) .one) .one) .one) .one) .one) .one) .one) .one) (.mul e2 e2)))
            (.mul (.add (.mul (.add (.add (.add .one .one) .one) .one) (.mul (.mul (.mul e3 e0)
            (.mul e3 e0)) (.mul e3 e0)))
            (.mul (.mul (.add (.add (.add
            (.add (.add (.add (.add (.add
            (.add (.add (.add (.add (.add
            (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one)
            .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one)
            .one) .one) .one) .one) .one) (.mul e3 e0)) e2)) (.neg e0)))
            (.mul (.add (.mul (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one)
            (.mul (.mul e3 e0) (.mul e3 e0)))
            (.mul (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one)
            .one) .one) .one) .one) .one) .one) .one) .one) .one) e2)) (.mul (.neg e0) (.neg e0))))
            (.mul (.mul (.add (.add (.add .one .one) .one) .one) (.mul e3 e0)) (.mul (.mul (.neg e0)
            (.neg e0)) (.neg e0))))) (.add (.mul (.mul (.mul (.sub (.mul e3 e0) e0) (.sub (.mul e3
            e0) e0)) (.sub (.mul e3 e0) e0)) (.sub (.mul e3 e0) e0))
            (.mul (.mul (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one)
            .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) e2) (.mul (.sub (.mul e3 e0)
            e0) (.sub (.mul e3 e0) e0))))) rfl)))
    equation := fun n _ i =>
      let x := ((FiniteRatio.ofInt i).mul h)
      let t := ((ofNat n).mul k)
      have hz : Le zero (zero.mul (h.mul h)) := le_of_equivalent (prove rationalRing
          rationalRingLaws (.cons h (Variables.nil rationalRing)) .zero (.mul .zero (.mul e0 e0))
          rfl)
      exact hz (prove rationalRing rationalRingLaws (.cons h (.cons x (.cons t (Variables.nil
          rationalRing)))) (.mul .zero (.mul e0 e0))
          (.sub (.add (.mul (.add (.add
          (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one)
          .one) .one) .one) .one) .one) .one) (.mul e1 e1))
          (.mul (.add (.add (.add (.add
          (.add (.add (.add (.add (.add
          (.add (.add (.add (.add (.add
          (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one)
          .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one)
          .one) .one) .one) e2)) (.add (.add (.add (.mul (.add (.add (.add (.add (.add .one .one)
          .one) .one) .one) .one) (.mul e1 e1))
          (.mul (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one)
          .one) .one) .one) .one) .one) .one) .one) .one) .one) e2))
          (.add (.mul (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one) (.mul e1 e1))
          (.mul (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one)
          .one) .one) .one) .one) .one) .one) .one) .one) .one) e2))) .zero)) rfl)
    third := fun _ _ i =>
      let c := ((((one.add one).add one).add one).mul ((FiniteRatio.ofInt i).mul h))
      le_of_equivalent (prove rationalRing rationalRingLaws (.cons c.abs (Variables.nil
          rationalRing)) (.mul .zero e0) .zero rfl) }

end Omega.GridScheme
