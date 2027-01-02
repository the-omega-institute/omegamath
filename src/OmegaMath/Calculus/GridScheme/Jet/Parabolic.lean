/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.GridScheme.Jet.Error

/-!
Omega original.

The error of the jet scheme for a parabolic equation `u_t = F(u, u_x, u_xx / 2)`. The rate `F`
increases in the second coefficient of the jet with a slope between `α` and `β`, and at the second
coefficient of the exact values it is Lipschitz in the other two coefficients with the constants
`Λ` and `M`. The steps satisfy `k β ≤ h²` and `h M ≤ α`. The bound of the error is attained. The
semilinear heat equation `u_t = u_xx + f(u)` is the case `α = β = 2`, `M = 0`.
-/

noncomputable section

@[expose] public section

namespace Omega.GridScheme

open Omega.Polynomial (Expr Variables prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one ofNat pow)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans add_congr mul_congr)
open FiniteRatio (le_refl le_trans le_congr add_le_add le_of_equivalent ge_of_equivalent)
open FiniteRatio (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)

variable {h k Λ M m τ α β : FiniteRatio} {F : Nat → Int → RingJet2 FiniteRatio → FiniteRatio}
  {u v : Nat → Int → FiniteRatio}

/-- The function `G` of the second coefficient increases with a slope between `α` and `β`. -/
def SlopeBetween (α β : FiniteRatio) (G : FiniteRatio → FiniteRatio) : Prop :=
  ∀ c d, Le c d → And (Le (α.mul (d.sub c)) ((G d).sub (G c))) (Le ((G d).sub (G c)) (β.mul (d.sub
      c)))

/-- The smaller slope is at most the larger one. -/
theorem SlopeBetween.le {G : FiniteRatio → FiniteRatio} (hG : SlopeBetween α β G) : Le α β :=
  have b := hG zero one FiniteRatio.zero_le_one
  (le_of_certificate (le_trans b.left b.right) (prove rationalRing rationalRingLaws (.cons α (.cons
      β (Variables.nil rationalRing))) (.add e0 (.mul e1 (.sub .one .zero))) (.add e1 (.mul e0
      (.sub .one .zero))) rfl))

/-- **Comparison of a parabolic rate.** Let `f` increase in the second coefficient with a slope
between `α` and `β`, and let `f(a₀, a₁, b₂)` and `f(b)` differ by at most
`Λ |a₀ - b₀| + M |a₁ - b₁|`. If `h M ≤ α` and `k β ≤ h²`, the rates at `a` and `b` satisfy the
comparison in both directions. -/
theorem SlopeBetween.rateBelow {f : RingJet2 FiniteRatio → FiniteRatio}
    {a b : RingJet2 FiniteRatio} (hM : Le zero M) (transport : Le (h.mul M) α)
    (steps : Le (k.mul β) (h.mul h)) (hk : Le zero k)
    (slope : SlopeBetween α β (fun c => f ⟨a.j0, a.j1, c⟩))
    (lipschitz : Le ((f ⟨a.j0, a.j1, b.j2⟩).sub (f b)).abs
      ((Λ.mul (a.j0.sub b.j0).abs).add (M.mul (a.j1.sub b.j1).abs))) :
    And (RateBelow h k Λ ((f a).sub (f b)) a b) (RateBelow h k Λ ((f b).sub (f a)) b a) :=
  let p := f ⟨a.j0, a.j1, b.j2⟩
  let s := ((Λ.mul (a.j0.sub b.j0).abs).add (M.mul (a.j1.sub b.j1).abs))
  have least := slope.le
  have steps₁ : Le (k.mul α) (h.mul h) := le_trans (mul_le_mul_of_nonneg_left hk least) steps
  have transport₁ : Le (h.mul M) β := le_trans transport least
  have flip : Equivalent s ((Λ.mul (b.j0.sub a.j0).abs).add (M.mul (b.j1.sub a.j1).abs)) :=
    add_congr (mul_congr (equivalent_refl Λ) (FiniteRatio.abs_sub_comm _ _))
      (mul_congr (equivalent_refl M) (FiniteRatio.abs_sub_comm _ _))
  have up := le_of_abs_le lipschitz
  have down := neg_le_of_abs_le lipschitz
  have first {ν : FiniteRatio} (ht : Le (h.mul M) ν) (hs : Le (k.mul ν) (h.mul h))
      (g : Le ((f a).sub p) (ν.mul (a.j2.sub b.j2))) : RateBelow h k Λ ((f a).sub (f b)) a b :=
    Exists.intro M (Exists.intro ν (And.intro hM (And.intro ht (And.intro hs
      (le_of_certificate (add_le_add g up) (prove rationalRing rationalRingLaws (.cons (f a) (.cons
          (f b) (.cons ν (.cons a.j2 (.cons b.j2 (.cons Λ (.cons (a.j0.sub b.j0).abs (.cons M (.cons
          (a.j1.sub b.j1).abs (.cons p (Variables.nil rationalRing))))))))))) (.add (.sub e0 e1)
          (.add (.mul e2 (.sub e3 e4)) (.add (.mul e5 e6) (.mul e7
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))
          (.add (.add (.add (.mul e5 e6) (.mul e7
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))) (.mul e2
          (.sub e3 e4))) (.add (.sub e0
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
          (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
          e1))) rfl))))))
  have second {ν : FiniteRatio} (ht : Le (h.mul M) ν) (hs : Le (k.mul ν) (h.mul h))
      (g : Le (ν.mul (a.j2.sub b.j2)) ((f a).sub p)) : RateBelow h k Λ ((f b).sub (f a)) b a :=
    Exists.intro M (Exists.intro ν (And.intro hM (And.intro ht (And.intro hs
      (le_of_certificate (add_le_add g (le_trans down (le_of_equivalent flip))) (prove rationalRing
          rationalRingLaws (.cons (f b) (.cons (f a) (.cons p (.cons Λ (.cons (b.j0.sub a.j0).abs
          (.cons M (.cons (b.j1.sub a.j1).abs (.cons ν (.cons b.j2 (.cons a.j2 (Variables.nil
          rationalRing))))))))))) (.add (.sub e0 e1) (.add (.sub e1 e2) (.add (.mul e3 e4) (.mul e5
          e6)))) (.add (.add (.add (.mul e3 e4) (.mul e5 e6)) (.mul e7
          (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))
          (.add (.mul e7 (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))))) (.neg (.sub e2 e0)))) rfl))))))
  (FiniteRatio.le_total b.j2 a.j2).elim
    (fun l =>
      have g := slope _ _ l
      And.intro (first transport₁ steps g.right) (second transport steps₁ g.left))
    (fun l =>
      have g := slope _ _ l
      And.intro
        (first transport steps₁ (le_of_certificate g.left (prove rationalRing rationalRingLaws
            (.cons (f a) (.cons p (.cons α (.cons a.j2 (.cons b.j2 (Variables.nil rationalRing))))))
            (.add (.sub e0 e1) (.sub e1 e0)) (.add (.mul e2 (.sub e3 e4)) (.mul e2 (.sub e4 e3)))
            rfl)))
        (second transport₁ steps (le_of_certificate g.right (prove rationalRing rationalRingLaws
            (.cons β (.cons a.j2 (.cons b.j2 (.cons (f a) (.cons p (Variables.nil rationalRing))))))
            (.add (.mul e0 (.sub e1 e2)) (.mul e0 (.sub e2 e1))) (.add (.sub e3 e4) (.sub e4 e3))
            rfl))))

/-- **Error of the jet scheme for a parabolic equation.** Let `F` increase in the second coefficient
with a slope between `α` and `β`. At the jets `b` of the exact values `v` let
`|F(x, y, b₂) - F(b)| ≤ Λ |x - b₀| + M |y - b₁|` for all `x`, `y` with `|x - b₀| ≤ Y(l)` and
`h |y - b₁| ≤ Y(l)`. Here `Y(0) = m` and `Y(l + 1) = (1 + k Λ) Y(l) + k τ`. Let `h M ≤ α` and
`k β ≤ h²`. Then `|u - v| ≤ Y(n)` at the time `n`, for the solution `u` of the scheme, values `v`
that satisfy it up to `k τ`, and initial errors of at most `m`. -/
theorem parabolic_error {n : Nat} (hh : Lt zero h) (hk : Le zero k) (hΛ : Le zero Λ)
    (hM : Le zero M) (transport : Le (h.mul M) α) (steps : Le (k.mul β) (h.mul h))
    (slope : ∀ l, Nat.lt l n → ∀ i x y, SlopeBetween α β (fun c => F l i ⟨x, y, c⟩))
    (lipschitz : ∀ l, Nat.lt l n → ∀ i x y,
      Le (x.sub (gridJet h v l i).j0).abs (stepMajorant (one.add (k.mul Λ)) (k.mul τ) m l) →
      Le (h.mul (y.sub (gridJet h v l i).j1).abs) (stepMajorant (one.add (k.mul Λ)) (k.mul τ) m l) →
      Le ((F l i ⟨x, y, (gridJet h v l i).j2⟩).sub (F l i (gridJet h v l i))).abs
        ((Λ.mul (x.sub (gridJet h v l i).j0).abs).add (M.mul (y.sub (gridJet h v l i).j1).abs)))
    (scheme : ∀ l, Nat.lt l n → ∀ i, JetStep h k F u l i)
    (residual : ∀ l, Nat.lt l n → ∀ i, JetResidual h k τ F v l i)
    (start : ∀ i, Le ((u Nat.zero i).sub (v Nat.zero i)).abs m) :
    ∀ j, Le ((u n j).sub (v n j)).abs (stepMajorant (one.add (k.mul Λ)) (k.mul τ) m n) :=
  jet_error hh hk hΛ scheme residual start (fun l hl small i =>
    SlopeBetween.rateBelow (f := F l i) hM transport steps hk (slope l hl i _ _)
      (lipschitz l hl i _ _ (small i) (gridJet_slope_le hh small i)))

/-! ### The semilinear heat equation -/

/-- The rate `2 a₂ + f(a₀)` of the semilinear heat equation `u_t = u_xx + f(u)`. The function `f`
may depend on the grid point. -/
def heatRate (f : Nat → Int → FiniteRatio → FiniteRatio) (n : Nat) (i : Int)
    (a : RingJet2 FiniteRatio) : FiniteRatio := ((a.j2.add a.j2).add (f n i (a.j0)))

/-- **Error for the semilinear heat equation.** Let `2 k ≤ h²`, and let `f` be Lipschitz with the
constant `Λ` between the value of `v` and any number whose distance from it is at most `Y(l)`. Then
the error at the time `n` is at most `Y(n)`, where `Y(0) = m` and `Y(l + 1) = (1 + k Λ) Y(l) + k τ`.
-/
theorem heat_error {f : Nat → Int → FiniteRatio → FiniteRatio} {n : Nat} (hh : Lt zero h)
    (hk : Le zero k) (hΛ : Le zero Λ) (steps : Le (k.mul (one.add one)) (h.mul h))
    (lipschitz : ∀ l, Nat.lt l n → ∀ i x,
      Le (x.sub (v l i)).abs (stepMajorant (one.add (k.mul Λ)) (k.mul τ) m l) →
      Le ((f l i x).sub (f l i (v l i))).abs (Λ.mul (x.sub (v l i)).abs))
    (scheme : ∀ l, Nat.lt l n → ∀ i, JetStep h k (heatRate f) u l i)
    (residual : ∀ l, Nat.lt l n → ∀ i, JetResidual h k τ (heatRate f) v l i)
    (start : ∀ i, Le ((u Nat.zero i).sub (v Nat.zero i)).abs m) :
    ∀ j, Le ((u n j).sub (v n j)).abs (stepMajorant (one.add (k.mul Λ)) (k.mul τ) m n) :=
  parabolic_error (F := heatRate f) (M := zero) (α := (one.add one)) (β := (one.add one)) hh hk hΛ
      (le_refl zero)
    (le_trans (le_of_equivalent (FiniteRatio.mul_zero h)) (ofNat_nonneg Nat.one.succ)) steps
    (fun l _ i x _ c d _ =>
      have e : Equivalent ((one.add one).mul (d.sub c)) (((d.add d).add (f l i x)).sub
          ((c.add c).add (f l i x))) :=
        prove rationalRing rationalRingLaws (.cons d (.cons c (.cons (f l i x) (Variables.nil
            rationalRing)))) (.mul (.add .one .one) (.sub e0 e1)) (.sub (.add (.add e0 e0) e2)
            (.add (.add e1 e1) e2)) rfl
      And.intro (le_of_equivalent e) (ge_of_equivalent e))
    (fun l hl i x y hx _ =>
      let b := gridJet h v l i
      le_trans (abs_le_congr (prove rationalRing rationalRingLaws (.cons (f l i x) (.cons (f l i
          (v l i)) (.cons b.j2 (Variables.nil rationalRing)))) (.sub e0 e1) (.sub (.add (.add e2 e2)
          e0) (.add (.add e2 e2) e1)) rfl) (lipschitz l hl i x hx))
        (le_of_equivalent (prove rationalRing rationalRingLaws (.cons Λ (.cons (x.sub (v l i)).abs
            (.cons (y.sub b.j1).abs (Variables.nil rationalRing)))) (.mul e0 e1) (.add (.mul e0 e1)
            (.mul .zero e2)) rfl)))
    scheme residual start

/-- **The bound is attained.** For `m, k, τ, Λ ≥ 0` and the equation `u_t = u_xx + Λ u` let `u(n)`
and `v(n)` be the functions of the time alone with `u(0) = m`, `u(n + 1) = (1 + k Λ) u(n)` and
`v(0) = 0`, `v(n + 1) = (1 + k Λ) v(n) - k τ`. Then `u` solves the scheme, `v` satisfies it up to
`k τ`, and `|u - v|` is equal to the bound `Y(n)` at every grid point. -/
theorem heat_error_attained (h : FiniteRatio) (hk : Le zero k) (hΛ : Le zero Λ) (hm : Le zero m)
    (hτ : Le zero τ) :
    let q := (one.add (k.mul Λ))
    let F := heatRate (fun _ _ x => (Λ.mul x))
    let u : Nat → Int → FiniteRatio := fun n _ => stepMajorant q zero m n
    let v : Nat → Int → FiniteRatio := fun n _ => (stepMajorant q (k.mul τ) zero n).neg
    And (∀ n i, JetStep h k F u n i) (And (∀ n i, JetResidual h k τ F v n i)
      (∀ n j, Equivalent ((u n j).sub (v n j)).abs (stepMajorant q (k.mul τ) m n))) :=
  let q := (one.add (k.mul Λ))
  let g := halfInv h
  let U := stepMajorant q zero m
  let V := stepMajorant q (k.mul τ) zero
  let Y := stepMajorant q (k.mul τ) m
  have hs : Le zero (k.mul τ) := mul_nonneg hk hτ
  have hq : Le zero q := add_nonneg FiniteRatio.zero_le_one (mul_nonneg hk hΛ)
  have hY : ∀ n, Le zero (Y n) := fun n => Nat.rec (motive := fun n => Le zero (Y n)) hm
    (fun _ ih => add_nonneg (mul_nonneg hq ih) hs) n
  have total : ∀ n, Equivalent ((U n).sub (V n).neg) (Y n) := fun n =>
    Nat.rec (motive := fun n => Equivalent ((U n).sub (V n).neg) (Y n)) (prove rationalRing
        rationalRingLaws (.cons m (Variables.nil rationalRing)) (.sub e0 (.neg .zero)) e0 rfl)
      (fun n ih => eqv_of_certificate (mul_congr (equivalent_refl q) ih) (prove rationalRing
          rationalRingLaws (.cons k (.cons Λ (.cons (U n) (.cons (V n) (.cons τ (.cons (Y n)
          (Variables.nil rationalRing))))))) (.add (.sub (.add (.mul (.add .one (.mul e0 e1)) e2)
          .zero) (.neg (.add (.mul (.add .one (.mul e0 e1)) e3) (.mul e0 e4)))) (.mul (.add .one
          (.mul e0 e1)) e5)) (.add (.add (.mul (.add .one (.mul e0 e1)) e5) (.mul e0 e4))
          (.mul (.add .one (.mul e0 e1)) (.sub e2 (.neg e3)))) rfl)) n
  And.intro
    (fun n _ => prove rationalRing rationalRingLaws (.cons k (.cons Λ (.cons (U n) (.cons g
        (Variables.nil rationalRing))))) (.add (.mul (.add .one (.mul e0 e1)) e2) .zero) (.add e2
        (.mul e0 (.add (.add (.mul (.add (.sub e2 e2) (.sub e2 e2)) (.add (.mul e3 e3) (.mul e3
        e3))) (.mul (.add (.sub e2 e2) (.sub e2 e2)) (.add (.mul e3 e3) (.mul e3 e3)))) (.mul e1
        e2)))) rfl)
    (And.intro
      (fun n _ => abs_le_congr (prove rationalRing rationalRingLaws (.cons k (.cons τ (.cons Λ
          (.cons (V n) (.cons g (Variables.nil rationalRing)))))) (.neg (.mul e0 e1))
          (.sub (.neg (.add (.mul (.add .one (.mul e0 e2)) e3) (.mul e0 e1))) (.add (.neg e3)
          (.mul e0 (.add (.add (.mul (.add (.sub (.neg e3) (.neg e3)) (.sub (.neg e3) (.neg e3)))
          (.add (.mul e4 e4) (.mul e4 e4))) (.mul (.add (.sub (.neg e3) (.neg e3)) (.sub (.neg e3)
          (.neg e3))) (.add (.mul e4 e4) (.mul e4 e4)))) (.mul e2 (.neg e3)))))) rfl)
        (abs_neg_le (le_of_equivalent (FiniteRatio.abs_of_nonneg hs))))
      (fun n _ => equivalent_trans (FiniteRatio.abs_congr (total n))
        (FiniteRatio.abs_of_nonneg (hY n))))

end Omega.GridScheme
