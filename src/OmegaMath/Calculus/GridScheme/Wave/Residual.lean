/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.GridScheme.Wave.Semilinear
public import OmegaMath.Calculus.GridScheme.TaylorBound

/-!
Omega original.

Samples of a solution of `u_tt = u_xx + f(u)` satisfy the scheme up to a residual of order `h²` if
they have Taylor bounds of fourth order in time and place. With the stability of the scheme and
the usual first step the error of the computed values is at most an explicit multiple of `h²`. The
samples may be rational approximations: their errors enter through the constants of the bounds.
-/

noncomputable section

@[expose] public section

namespace Omega.GridScheme

open Omega.Polynomial (Expr Variables prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one ofNat)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans add_congr mul_congr)
open FiniteRatio (le_refl le_trans le_congr add_le_add le_of_equivalent ge_of_equivalent)
open FiniteRatio (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)

variable {h E c₀ c₁ c₂ c₃ y z : FiniteRatio}

/-! ### The residual -/

/-- **Residual of the semilinear scheme.** At the centre `(n + 1, j)` let the values of `v` have
Taylor bounds with the errors `E` in time and `F` in place, and let the second coefficients satisfy
the differential equation `2 p₂ = 2 q₂ + f(v)` up to `κ`. Then `v` satisfies the scheme up to
`2 E + 2 F + h² κ`. -/
theorem semilinear_residual {f : Nat → Int → FiniteRatio → FiniteRatio}
    {v : Nat → Int → FiniteRatio} {n : Nat} {j : Int} {F p₁ p₂ p₃ q₁ q₂ q₃ κ τ : FiniteRatio}
    (time : TaylorPair h E (v n.succ j) p₁ p₂ p₃ (v n.succ.succ j) (v n j))
    (place : TaylorPair h F (v n.succ j) q₁ q₂ q₃ (v n.succ ((j.add Int.one))) (v n.succ
        ((j.sub Int.one))))
    (equation : Le ((p₂.add p₂).sub ((q₂.add q₂).add (f n.succ j (v n.succ j)))).abs κ)
    (small : Le (((E.add E).add (F.add F)).add ((h.mul h).mul κ)) ((h.mul h).mul τ)) (hh : Le zero
        h) :
    SemilinearResidual h τ f v n j :=
  let c := v n.succ j
  let g := f n.succ j c
  le_trans (abs_le_congr
    (prove rationalRing rationalRingLaws (.cons (v n.succ.succ j) (.cons (v n j) (.cons c (.cons h
        (.cons p₂ (.cons (v n.succ (j.add Int.one)) (.cons (v n.succ (j.sub Int.one)) (.cons q₂
        (.cons g (Variables.nil rationalRing)))))))))) (.add (.sub (.sub (.add e0 e1) (.add (.add e2
        e2) (.mul (.mul e3 e3) (.add e4 e4)))) (.sub (.add e5 e6) (.add (.add e2 e2) (.mul (.mul e3
        e3) (.add e7 e7))))) (.mul (.mul e3 e3) (.sub (.add e4 e4) (.add (.add e7 e7)
        (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))) (.sub e0
        (.add (.sub (.add e5 e6) e1) (.mul (.mul e3 e3)
        (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))) rfl)
    (abs_add_le (abs_sub_le time.second place.second)
      (abs_mul_le (mul_nonneg hh hh) equation))) small

/-- The exact samples of sums `F(j + n) + G(j - n)` of two travelling waves solve the scheme of the
wave equation without any residual, over every commutative ring. -/
theorem travelling_step {A : Type} {relation : A → A → Prop} {r : CommRingOps A relation}
    (law : r.Laws) (F G : Int → A) (n : Nat) (j : Int) :
    WaveStep r (fun n j => r.add (F (j.add (Int.ofNat n))) (G (j.sub (Int.ofNat n))))
      (fun _ _ => r.zero) n j :=
  let k := Int.ofNat n
  (eqv_of_sum law (law.add_congr (same_place law F (prove intRing intRingLaws (.cons j (.cons k
      (Variables.nil intRing))) (.add e0 (.add (.add e1 .one) .one)) (.add (.add e0 .one) (.add e1
      .one)) rfl)) (law.add_congr (same_place law F (prove intRing intRingLaws (.cons j (.cons k
      (Variables.nil intRing))) (.add e0 e1) (.add (.sub e0 .one) (.add e1 .one)) rfl))
      (law.add_congr (same_place law G (prove intRing intRingLaws (.cons j (.cons k (Variables.nil
      intRing))) (.sub e0 e1) (.sub (.add e0 .one) (.add e1 .one)) rfl)) (same_place law G (prove
      intRing intRingLaws (.cons j (.cons k (Variables.nil intRing))) (.sub e0 (.add (.add e1 .one)
      .one)) (.sub (.sub e0 .one) (.add e1 .one)) rfl))))) (prove r law (.cons
      (F (j.add ((k.add Int.one).add Int.one))) (.cons (G (j.sub ((k.add Int.one).add Int.one)))
      (.cons (F ((j.add Int.one).add (k.add Int.one))) (.cons (F ((j.sub Int.one).add (k.add
      Int.one))) (.cons (G ((j.add Int.one).sub (k.add Int.one))) (.cons (G ((j.sub Int.one).sub
      (k.add Int.one))) (.cons (F (j.add k)) (.cons (G (j.sub k)) (Variables.nil r)))))))))
      (.add (.add e0 e1) (.add e2 (.add e3 (.add e4 e5)))) (.add (.add (.sub (.add (.add e2 e4)
      (.add e3 e5)) (.add e6 e7)) .zero) (.add e0 (.add e6 (.add e7 e1)))) rfl))

/-! ### The first step -/

variable {f : Nat → Int → FiniteRatio → FiniteRatio} {u v : Nat → Int → FiniteRatio}

/-- The first step of the scheme with the initial velocity `w`: the value at time one is the mean of
the two neighbours at time zero plus `h w + h² f(u) / 2`. -/
def SemilinearStart (h : FiniteRatio) (f : Nat → Int → FiniteRatio → FiniteRatio)
    (w : Int → FiniteRatio) (u : Nat → Int → FiniteRatio) (i : Int) : Prop :=
  Equivalent (u Nat.one i) (((((u Nat.zero (i.add Int.one)).add (u Nat.zero (i.sub Int.one))).mul
      oneHalf).add (h.mul (w i))).add (((h.mul h).mul (f Nat.zero i (u Nat.zero i))).mul oneHalf))

/-- **Error of the first step.** Let the samples have Taylor bounds at time zero with the errors `E`
in time and `F` in place and the equation up to `κ`. Let the initial velocity be exact up to `δ₁`,
the initial nonlinear term up to `λ`, and let `N` bound the third coefficient in time. Then the
initial motions differ by at most `h (δ₁ + h λ / 2 + N h²) + (2 E + 2 F + h² κ) / 2`. -/
theorem start_error {w : Int → FiniteRatio} {i : Int}
    {F p₁ p₂ p₃ q₁ q₂ q₃ κ δ₁ lam N : FiniteRatio} (hh : Le zero h)
    (first : SemilinearStart h f w u i)
    (time : TaylorAhead h E (v Nat.zero i) p₁ p₂ p₃ (v Nat.one i))
    (place : TaylorPair h F (v Nat.zero i) q₁ q₂ q₃ (v Nat.zero ((i.add Int.one)))
      (v Nat.zero ((i.sub Int.one))))
    (equation : Le ((p₂.add p₂).sub ((q₂.add q₂).add (f Nat.zero i (v Nat.zero i)))).abs κ)
    (velocity : Le ((w i).sub p₁).abs δ₁)
    (force : Le ((f Nat.zero i (u Nat.zero i)).sub (f Nat.zero i (v Nat.zero i))).abs lam)
    (third : Le p₃.abs N) :
    Le ((initialMotion u i).sub (initialMotion v i)).abs
      ((h.mul ((δ₁.add ((h.mul lam).mul oneHalf)).add (N.mul (h.mul h)))).add
          ((((E.add E).add (F.add F)).add ((h.mul h).mul κ)).mul oneHalf)) :=
  let c := v Nat.zero i
  let g := f Nat.zero i c
  let g' := f Nat.zero i (u Nat.zero i)
  let y := v Nat.zero ((i.add Int.one))
  let z := v Nat.zero ((i.sub Int.one))
  let y' := u Nat.zero ((i.add Int.one))
  let z' := u Nat.zero ((i.sub Int.one))
  have half := oneHalf_pos.left
  have h2 : Le zero (h.mul h) := mul_nonneg hh hh
  have parts := abs_sub_le (abs_sub_le (abs_sub_le (abs_add_le (abs_add_le
      (abs_mul_le hh velocity) (abs_mul_le (mul_nonneg h2 half) force))
      (abs_mul_le half place.second)) time)
      (abs_mul_le (mul_nonneg h2 half) equation))
      (abs_mul_le (mul_nonneg h2 hh) third)
  le_congr (FiniteRatio.abs_congr
      (eqv_of_certificate (add_congr (equivalent_symm first) (mul_congr (equivalent_symm
          oneHalf_add) (equivalent_refl (c.add ((h.mul h).mul p₂))))) (prove rationalRing
          rationalRingLaws (.cons h (.cons (w i) (.cons p₁ (.cons oneHalf (.cons g' (.cons g (.cons
          y (.cons z (.cons c (.cons q₂ (.cons (v Nat.one i) (.cons p₂ (.cons p₃ (.cons (u Nat.one
          i) (.cons y' (.cons z' (Variables.nil rationalRing)))))))))))))))))
          (.add (.sub (.sub (.sub (.add (.add (.mul e0 (.sub e1 e2)) (.mul (.mul (.mul e0 e0) e3)
          (.sub e4 e5))) (.mul e3 (.sub (.add e6 e7)
          (.add (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
          (.mul (.mul e0 e0) (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ .zero)))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ .zero))))))))))))))))
          (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))))) (.add (.add
          (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
          (.mul e2 e0)) (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ (.succ .zero)))))))))))) (.mul e0 e0)))
          (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ .zero))))))))))))) (.mul (.mul e0 e0) e0))))) (.mul (.mul (.mul e0 e0) e3)
          (.sub (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ .zero)))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ (.succ (.succ .zero)))))))))))))
          (.add (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))))) e5)))) (.mul (.mul (.mul e0 e0) e0)
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))))))))) (.add
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ .zero)))))))))))))) (.mul (.add e3 e3)
          (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
          (.mul (.mul e0 e0) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ (.succ .zero)))))))))))))))))
          (.add (.sub (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ (.succ (.succ (.succ .zero))))))))))))))
          (.mul (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ (.succ (.succ (.succ .zero)))))))))))))))
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ (.succ (.succ .zero))))))))))))))))) e3))
          (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))))) (.mul (.add e6 e7) e3)))
          (.add (.add (.add (.mul (.add
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ (.succ .zero)))))))))))))))
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ (.succ (.succ .zero))))))))))))))))) e3) (.mul e0 e1)) (.mul (.mul (.mul e0 e0) e4)
          e3)) (.mul .one (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))) (.mul (.mul e0 e0)
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))))))))))) rfl)))
    (eqv_of_certificate (mul_congr (equivalent_symm oneHalf_add) (equivalent_refl E)) (prove
        rationalRing rationalRingLaws (.cons h (.cons δ₁ (.cons oneHalf (.cons lam (.cons F (.cons E
        (.cons κ (.cons N (Variables.nil rationalRing)))))))))
        (.add (.add (.add (.add (.add (.add (.mul e0 e1) (.mul (.mul (.mul e0 e0) e2) e3)) (.mul e2
        (.add e4 e4))) e5) (.mul (.mul (.mul e0 e0) e2) e6)) (.mul (.mul (.mul e0 e0) e0) e7))
        (.mul (.add e2 e2) e5)) (.add (.add (.mul e0 (.add (.add e1 (.mul (.mul e0 e3) e2)) (.mul e7
        (.mul e0 e0)))) (.mul (.add (.add (.add e5 e5) (.add e4 e4)) (.mul (.mul e0 e0) e6)) e2))
        (.mul .one e5)) rfl))
    parts

/-! ### Second-order accuracy -/

/-- Samples `v(n, j)` at the times `n h ≤ T` of a solution of `u_tt = u_xx + f(u)`. The numbers
`p n j k` and `q n j k` for `k = 1, 2, 3` are Taylor coefficients in time and place. The Taylor
bounds are `P h⁴` and `Q h⁴`, and the second coefficients satisfy the equation up to `K h²`. -/
structure WaveSamples (h T P Q K : FiniteRatio) (f : Nat → Int → FiniteRatio → FiniteRatio)
    (v : Nat → Int → FiniteRatio) (p q : Nat → Int → Nat → FiniteRatio) : Prop where
  /-- The value one step later. -/
  later : ∀ n : Nat, Le ((ofNat n.succ).mul h) T → ∀ i, TaylorAhead h (P.mul (((h.mul h).mul h).mul
      h)) (v n i)
    (p n i Nat.one) (p n i Nat.one.succ) (p n i Nat.one.succ.succ) (v n.succ i)
  /-- The value one step earlier. -/
  earlier : ∀ n : Nat, Le ((ofNat n.succ).mul h) T → ∀ i, TaylorAhead h.neg (P.mul (((h.mul h).mul
      h).mul h)) (v n.succ i)
    (p n.succ i Nat.one) (p n.succ i Nat.one.succ) (p n.succ i Nat.one.succ.succ) (v n i)
  /-- The values at the neighbouring places. -/
  place : ∀ n : Nat, Le ((ofNat n).mul h) T → ∀ i, TaylorPair h (Q.mul (((h.mul h).mul h).mul h))
      (v n i)
    (q n i Nat.one) (q n i Nat.one.succ) (q n i Nat.one.succ.succ)
    (v n ((i.add Int.one))) (v n ((i.sub Int.one)))
  /-- The differential equation. -/
  equation : ∀ n : Nat, Le ((ofNat n).mul h) T → ∀ i,
    Le (((p n i Nat.one.succ).add (p n i Nat.one.succ)).sub (((q n i Nat.one.succ).add (q n i
        Nat.one.succ)).add (f n i (v n i)))).abs (K.mul (h.mul h))

variable {T P Q K : FiniteRatio} {p q : Nat → Int → Nat → FiniteRatio}

/-- The residual of samples with fourth-order Taylor bounds is at most `(2 P + 2 Q + K) h²`. -/
theorem WaveSamples.residual (d : WaveSamples h T P Q K f v p q) (hh : Le zero h) {n : Nat}
    (hn : Le ((ofNat n.succ.succ).mul h) T) (j : Int) :
    SemilinearResidual h ((((P.add P).add (Q.add Q)).add K).mul (h.mul h)) f v n j :=
  have before : Le ((ofNat n.succ).mul h) T :=
    le_trans (mul_le_mul_of_nonneg_right hh (ofNat_le (Nat.le_succ n.succ))) hn
  semilinear_residual (And.intro (d.later n.succ hn j) (d.earlier n before j))
    (d.place n.succ before j) (d.equation n.succ before j)
    (le_of_equivalent (prove rationalRing rationalRingLaws (.cons P (.cons h (.cons Q (.cons K
        (Variables.nil rationalRing))))) (.add (.add (.add (.mul e0 (.mul (.mul (.mul e1 e1) e1)
        e1)) (.mul e0 (.mul (.mul (.mul e1 e1) e1) e1))) (.add (.mul e2 (.mul (.mul (.mul e1 e1) e1)
        e1)) (.mul e2 (.mul (.mul (.mul e1 e1) e1) e1)))) (.mul (.mul e1 e1) (.mul e3 (.mul e1
        e1)))) (.mul (.mul e1 e1) (.mul (.add (.add (.add e0 e0) (.add e2 e2)) e3) (.mul e1 e1)))
        rfl)) hh

/-- **Error of the semilinear scheme, in terms of the solution.** Let `v` be samples of a solution
with fourth-order Taylor bounds `P h⁴`, `Q h⁴`, the equation up to `K h²`, and the bound `N` of the
third coefficient in time at time zero. Let `u` be computed by the scheme and its first step from
initial values and velocities with errors of at most `δ₀` and `δ₁`. Then `|u(n, j) - v(n, j)|` is at
most `δ₀ g₀(t) + (δ₁ + h L δ₀ / 2 + N h²) g₁(t) + (2 P + 2 Q + K) h² g₂(t)` at the time
`t = n h ≤ T`. It is enough that `f` has the Lipschitz constant `L` at distances up to this
bound. -/
theorem semilinear_convergence {L β δ₀ δ₁ N : FiniteRatio} {M : Nat} {w : Int → FiniteRatio}
    (d : GrowthData L β M T) (hh : Le zero h) (nonneg : Le zero (((P.add P).add (Q.add Q)).add K))
    (samples : WaveSamples h T P Q K f v p q) (third : ∀ i, Le (p Nat.zero i Nat.one.succ.succ).abs
        N)
    (values : ∀ i, Le ((u Nat.zero i).sub (v Nat.zero i)).abs δ₀)
    (velocities : ∀ i, Le ((w i).sub (p Nat.zero i Nat.one)).abs δ₁)
    (lipschitz : ∀ m i x, Le (x.sub (v m i)).abs (waveGrowth L β M δ₀
        ((δ₁.add ((h.mul (L.mul δ₀)).mul oneHalf)).add (N.mul (h.mul h)))
            ((((P.add P).add (Q.add Q)).add K).mul (h.mul h)) T) →
      Le ((f m i x).sub (f m i (v m i))).abs (L.mul (x.sub (v m i)).abs))
    (first : ∀ i, SemilinearStart h f w u i)
    (scheme : ∀ m : Nat, Le ((ofNat m.succ.succ).mul h) T → ∀ i, SemilinearStep h f u m i) :
    ∀ n : Nat, Le ((ofNat n).mul h) T → ∀ j, Le ((u n j).sub (v n j)).abs (waveGrowth L β M δ₀
      ((δ₁.add ((h.mul (L.mul δ₀)).mul oneHalf)).add (N.mul (h.mul h)))
          ((((P.add P).add (Q.add Q)).add K).mul (h.mul h))
      ((ofNat n).mul h)) :=
  let b := ((δ₁.add ((h.mul (L.mul δ₀)).mul oneHalf)).add (N.mul (h.mul h)))
  let τ := ((((P.add P).add (Q.add Q)).add K).mul (h.mul h))
  let y := waveGrowth L β M δ₀ b τ
  have h2 : Le zero (h.mul h) := mul_nonneg hh hh
  have hδ : Le zero δ₀ := nonneg_of_abs_le (values Int.zero)
  have hb : Le zero b := add_nonneg (add_nonneg (nonneg_of_abs_le (velocities Int.zero))
    (mul_nonneg (mul_nonneg hh (mul_nonneg d.left.left hδ)) oneHalf_pos.left))
    (mul_nonneg (nonneg_of_abs_le (third Int.zero)) h2)
  have hτ : Le zero τ := mul_nonneg nonneg (le_trans h2 (le_of_equivalent (prove rationalRing
      rationalRingLaws (.cons h (Variables.nil rationalRing)) (.mul e0 e0) (.mul e0 e0) rfl)))
  have above {t : FiniteRatio} (ht : Le zero t) : Le δ₀ (y t) :=
    le_of_certificate (add_le_add (le_waveGrowth d hδ hb hτ ht) (add_le_add (mul_nonneg hb ht)
        (mul_nonneg hτ (mul_nonneg (mul_nonneg ht ht) oneHalf_pos.left)))) (prove rationalRing
        rationalRingLaws (.cons δ₀ (.cons (y t) (.cons b (.cons t (.cons τ (.cons oneHalf
        (Variables.nil rationalRing))))))) (.add e0 (.add e1 (.add (.mul e2 e3) (.mul e4
        (.mul (.mul e3 e3) e5))))) (.add e1 (.add (.add (.add e0 (.mul e2 e3)) (.mul e4
        (.mul (.mul e3 e3) e5))) (.add .zero .zero))) rfl)
  fun n => Nat.casesOn (motive := fun n => Le ((ofNat n).mul h) T →
      ∀ j, Le ((u n j).sub (v n j)).abs (y ((ofNat n).mul h))) n
    (fun _ j => le_trans (values j) (above (mul_nonneg (ofNat_nonneg Nat.zero) hh)))
    (fun n hn =>
      have one : Le ((ofNat Nat.one).mul h) T :=
        le_trans (mul_le_mul_of_nonneg_right hh (ofNat_le (Nat.succ_le_succ (Nat.zero_le n)))) hn
      have origin : Le ((ofNat Nat.zero).mul h) T :=
        le_trans (mul_le_mul_of_nonneg_right hh (ofNat_le (Nat.zero_le Nat.one))) one
      have hT : Le zero T := le_trans (mul_nonneg (ofNat_nonneg Nat.one) hh) one
      semilinear_error d hh hb hτ scheme (fun _ hm i => samples.residual hh hm i) lipschitz values
        (fun i => le_trans (start_error hh (first i) (samples.later Nat.zero one i)
            (samples.place Nat.zero origin i) (samples.equation Nat.zero origin i) (velocities i)
            (le_trans (lipschitz Nat.zero i (u Nat.zero i) (le_trans (values i) (above hT)))
              (mul_le_mul_of_nonneg_left d.left.left (values i))) (third i))
          (le_of_equivalent
            (prove rationalRing rationalRingLaws (.cons h (.cons δ₁ (.cons L (.cons δ₀ (.cons
                oneHalf (.cons N (.cons P (.cons Q (.cons K (Variables.nil rationalRing))))))))))
                (.add (.mul e0 (.add (.add e1 (.mul (.mul e0 (.mul e2 e3)) e4)) (.mul e5 (.mul e0
                e0)))) (.mul (.add (.add (.add (.mul e6 (.mul (.mul (.mul e0 e0) e0) e0)) (.mul e6
                (.mul (.mul (.mul e0 e0) e0) e0))) (.add (.mul e7 (.mul (.mul (.mul e0 e0) e0) e0))
                (.mul e7 (.mul (.mul (.mul e0 e0) e0) e0)))) (.mul (.mul e0 e0)
                (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
                (.mul e0 e0)))) e4)) (.add (.mul e0 (.add (.add e1 (.mul (.mul e0 (.mul e2 e3)) e4))
                (.mul e5 (.mul e0 e0)))) (.mul (.mul (.mul e0 e0) (.mul (.add (.add (.add e6 e6)
                (.add e7 e7)) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
                .zero)))))))))) (.mul e0 e0))) e4)) rfl)))
        n.succ hn)

/-- **Second-order accuracy.** With exact initial values and velocities and a function `f` that has
the Lipschitz constant `L`, the error at all grid points with `n h ≤ T` is at most
`(N g₁(T) + (2 P + 2 Q + K) g₂(T)) h²`. The factor does not depend on `h`. -/
theorem semilinear_second_order {L β N : FiniteRatio} {M : Nat} {w : Int → FiniteRatio}
    (d : GrowthData L β M T) (hh : Le zero h) (nonneg : Le zero (((P.add P).add (Q.add Q)).add K))
    (samples : WaveSamples h T P Q K f v p q) (third : ∀ i, Le (p Nat.zero i Nat.one.succ.succ).abs
        N)
    (values : ∀ i, Equivalent (u Nat.zero i) (v Nat.zero i))
    (velocities : ∀ i, Equivalent (w i) (p Nat.zero i Nat.one))
    (lipschitz : ∀ m i x y, Le ((f m i x).sub (f m i y)).abs (L.mul (x.sub y).abs))
    (first : ∀ i, SemilinearStart h f w u i)
    (scheme : ∀ m : Nat, Le ((ofNat m.succ.succ).mul h) T → ∀ i, SemilinearStep h f u m i) :
    ∀ n : Nat, Le ((ofNat n).mul h) T → ∀ j, Le ((u n j).sub (v n j)).abs
      (((N.mul (growth L β M Nat.one T)).add ((((P.add P).add (Q.add Q)).add K).mul (growth L β M
          Nat.one.succ T))).mul (h.mul h)) :=
  have exact {x y : FiniteRatio} (e : Equivalent x y) : Le (x.sub y).abs zero :=
    le_of_equivalent (equivalent_trans (FiniteRatio.abs_congr
      (eqv_of_certificate e (prove rationalRing rationalRingLaws (.cons x (.cons y (Variables.nil
          rationalRing))) (.add (.sub e0 e1) e1) (.add .zero e0) rfl))) (FiniteRatio.abs_of_nonneg
          (le_refl zero)))
  have h2 : Le zero (h.mul h) := mul_nonneg hh hh
  have hb : Le zero ((zero.add ((h.mul (L.mul zero)).mul oneHalf)).add (N.mul (h.mul h))) :=
    le_trans (mul_nonneg (nonneg_of_abs_le (third Int.zero)) h2)
      (le_of_equivalent (prove rationalRing rationalRingLaws (.cons N (.cons h (.cons L (.cons
          oneHalf (Variables.nil rationalRing))))) (.mul e0 (.mul e1 e1)) (.add (.add .zero
          (.mul (.mul e1 (.mul e2 .zero)) e3)) (.mul e0 (.mul e1 e1))) rfl))
  have hτ : Le zero ((((P.add P).add (Q.add Q)).add K).mul (h.mul h)) :=
    mul_nonneg nonneg (le_trans h2 (le_of_equivalent (prove rationalRing rationalRingLaws (.cons h
        (Variables.nil rationalRing)) (.mul e0 e0) (.mul e0 e0) rfl)))
  let g := growth L β M
  fun n hn j => le_trans
    (semilinear_convergence d hh nonneg samples third (fun i => exact (values i))
      (fun i => exact (velocities i)) (fun m i x _ => lipschitz m i x (v m i)) first scheme n hn j)
    (le_trans (waveGrowth_mono d (le_refl zero) hb hτ (mul_nonneg (ofNat_nonneg n) hh) hn)
      (le_of_equivalent
        (prove rationalRing rationalRingLaws (.cons (g Nat.zero T) (.cons h (.cons L (.cons oneHalf
            (.cons N (.cons (g Nat.one T) (.cons P (.cons Q (.cons K (.cons (g Nat.one.succ T)
            (Variables.nil rationalRing))))))))))) (.add (.add (.mul .zero e0)
            (.mul (.add (.add .zero (.mul (.mul e1 (.mul e2 .zero)) e3)) (.mul e4 (.mul e1 e1)))
            e5)) (.mul (.mul (.add (.add (.add e6 e6) (.add e7 e7))
            (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))) (.mul e1
            e1)) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
            .zero)))))))))))) (.mul (.add (.mul e4 e5) (.mul (.add (.add (.add e6 e6) (.add e7 e7))
            (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
            (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
            (.mul e1 e1)) rfl)))

/-- **Second-order accuracy with the computed constant.** With exact initial values and velocities
the error at all grid points with `n h ≤ T` is at most `C(T, L) (N + 2 P + 2 Q + K) h²`, where
`C(T, L)` is `semilinearConstant T L`. -/
theorem semilinear_second_order_constant {L N : FiniteRatio} {w : Int → FiniteRatio}
    (hL : Le zero L) (hh : Le zero h) (nonneg : Le zero (((P.add P).add (Q.add Q)).add K))
    (samples : WaveSamples h T P Q K f v p q) (third : ∀ i, Le (p Nat.zero i Nat.one.succ.succ).abs
        N)
    (values : ∀ i, Equivalent (u Nat.zero i) (v Nat.zero i))
    (velocities : ∀ i, Equivalent (w i) (p Nat.zero i Nat.one))
    (lipschitz : ∀ m i x y, Le ((f m i x).sub (f m i y)).abs (L.mul (x.sub y).abs))
    (first : ∀ i, SemilinearStart h f w u i)
    (scheme : ∀ m : Nat, Le ((ofNat m.succ.succ).mul h) T → ∀ i, SemilinearStep h f u m i) :
    ∀ n : Nat, Le ((ofNat n).mul h) T → ∀ j, Le ((u n j).sub (v n j)).abs
      (((semilinearConstant T L).mul (N.add (((P.add P).add (Q.add Q)).add K))).mul (h.mul h)) :=
  let M := wholePart (L.mul (T.mul T))
  let g := growth L two M
  let R := (((P.add P).add (Q.add Q)).add K)
  let C := semilinearConstant T L
  have h2 : Le zero (h.mul h) :=
    le_trans (mul_nonneg hh hh) (le_of_equivalent (prove rationalRing rationalRingLaws (.cons h
        (Variables.nil rationalRing)) (.mul e0 e0) (.mul e0 e0) rfl))
  have largest : Le (((zero.mul (g Nat.zero T)).add (N.mul (g Nat.one T))).add (R.mul
      (g Nat.one.succ T)))
      (C.mul ((zero.add N).add R)) :=
    waveGrowth_le (le_refl zero) (nonneg_of_abs_le (third Int.zero)) nonneg
  fun n hn j => le_trans
    (semilinear_second_order (growthData_wholePart hL T) hh nonneg samples third values velocities
      lipschitz first scheme n hn j)
    (mul_le_mul_of_nonneg_right h2 (le_of_certificate largest (prove rationalRing rationalRingLaws
        (.cons N (.cons (g Nat.one T) (.cons R (.cons (g Nat.one.succ T) (.cons C (.cons (g Nat.zero
        T) (Variables.nil rationalRing))))))) (.add (.add (.mul e0 e1) (.mul e2 e3)) (.mul e4
        (.add (.add .zero e0) e2))) (.add (.mul e4 (.add e0 e2)) (.add (.add (.mul .zero e5)
        (.mul e0 e1)) (.mul e2 e3))) rfl)))

/-! ### The linear equation -/

/-- For `L = 0` the numbers `M = 0` and `β = 1` are data of growth functions on every interval. -/
theorem growthData_zero (T : FiniteRatio) : GrowthData zero one Nat.zero T :=
  And.intro (And.intro (le_refl zero) FiniteRatio.zero_le_one)
    (Exists.intro zero (And.intro (le_refl zero) (And.intro
      (le_of_equivalent (prove rationalRing rationalRingLaws (Variables.nil rationalRing) (.add .one
          (.mul .one .zero)) .one rfl))
      (le_of_equivalent (prove rationalRing rationalRingLaws (.cons T (.cons (ofNat Nat.one) (.cons
          (ofNat Nat.one.succ) (Variables.nil rationalRing)))) (.mul .zero (.mul e0 e0)) (.mul .zero
          (.mul e1 e2)) rfl)))))

/-- For `L = 0` the growth functions combine to `a + b t + τ t² / 2`. -/
theorem waveGrowth_zero (a b τ t : FiniteRatio) :
    Equivalent (waveGrowth zero one Nat.zero a b τ t) ((a.add (b.mul t)).add (τ.mul ((t.mul t).mul
        oneHalf))) :=
  let r₀ := dividedPower t (Nat.zero.add Nat.one.succ)
  let r₁ := dividedPower t (Nat.one.add Nat.one.succ)
  let r₂ := dividedPower t (Nat.one.succ.add Nat.one.succ)
  let s₀ := dividedPower t Nat.zero
  let s₁ := dividedPower t Nat.one
  let s₂ := dividedPower t Nat.one.succ
  (eqv_of_certificate (add_congr (mul_congr (equivalent_refl b) (dividedPower_one t)) (add_congr
      (mul_congr (equivalent_refl τ) (dividedPower_two t)) (mul_congr (equivalent_refl a)
      (equivalent_refl one)))) (prove rationalRing rationalRingLaws (.cons a (.cons s₀ (.cons r₀
      (.cons b (.cons s₁ (.cons r₁ (.cons τ (.cons s₂ (.cons r₂ (.cons t (.cons oneHalf
      (Variables.nil rationalRing)))))))))))) (.add (.add (.add (.mul e0 (.add (.add .zero
      (.mul .one e1)) (.mul .one (.mul (.mul .one .zero) e2)))) (.mul e3 (.add (.add .zero
      (.mul .one e4)) (.mul .one (.mul (.mul .one .zero) e5))))) (.mul e6 (.add (.add .zero
      (.mul .one e7)) (.mul .one (.mul (.mul .one .zero)
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))
      (.add (.mul e3 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      .zero))))))))))) (.add (.mul e6
      (.mul (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      .zero)))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      .zero))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      .zero))))))))))))) (.mul e0 .one)))) (.add (.add (.add e0 (.mul e3
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
      (.mul e6 (.mul (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      .zero)))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      .zero))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      .zero)))))))))))))) (.add (.mul e3 e4) (.add (.mul e6 e7) (.mul e0 e1)))) rfl))

/-- **Error for the linear wave equation** `u_tt = u_xx + f(t, x)`. Under the hypotheses of
`semilinear_convergence` the error at the time `t = n h ≤ T` is at most
`δ₀ + (δ₁ + N h²) t + (P + Q + K / 2) h² t²`, where no constant grows exponentially. -/
theorem wave_convergence {δ₀ δ₁ N : FiniteRatio} {w : Int → FiniteRatio} {force : Nat → Int →
    FiniteRatio}
    (hh : Le zero h) (nonneg : Le zero (((P.add P).add (Q.add Q)).add K))
    (samples : WaveSamples h T P Q K (fun n i _ => force n i) v p q)
    (third : ∀ i, Le (p Nat.zero i Nat.one.succ.succ).abs N)
    (values : ∀ i, Le ((u Nat.zero i).sub (v Nat.zero i)).abs δ₀)
    (velocities : ∀ i, Le ((w i).sub (p Nat.zero i Nat.one)).abs δ₁)
    (first : ∀ i, SemilinearStart h (fun n i _ => force n i) w u i)
    (scheme : ∀ m : Nat, Le ((ofNat m.succ.succ).mul h) T → ∀ i,
      SemilinearStep h (fun n i _ => force n i) u m i) :
    ∀ n : Nat, Le ((ofNat n).mul h) T → ∀ j, Le ((u n j).sub (v n j)).abs
      ((δ₀.add ((δ₁.add (N.mul (h.mul h))).mul ((ofNat n).mul h))).add
          ((((P.add Q).add (K.mul oneHalf)).mul (h.mul h)).mul (((ofNat n).mul h).mul ((ofNat n).mul
          h)))) :=
  fun n hn j =>
    let t := ((ofNat n).mul h)
    le_trans (semilinear_convergence (growthData_zero T) hh nonneg samples third values velocities
        (fun m i x _ => le_of_equivalent (equivalent_trans (FiniteRatio.abs_congr
            (prove rationalRing rationalRingLaws (.cons (force m i) (Variables.nil rationalRing))
                (.sub e0 e0) .zero rfl)) (equivalent_trans
              (FiniteRatio.abs_of_nonneg (le_refl zero))
              (prove rationalRing rationalRingLaws (.cons (x.sub (v m i)).abs (Variables.nil
                  rationalRing)) .zero (.mul .zero e0) rfl)))) first scheme n hn j)
      (le_of_equivalent
        (eqv_of_certificate (add_congr (waveGrowth_zero δ₀ ((δ₁.add ((h.mul (zero.mul δ₀)).mul
            oneHalf)).add (N.mul (h.mul h))) ((((P.add P).add (Q.add Q)).add K).mul (h.mul h)) t)
            (mul_congr oneHalf_add (equivalent_refl (((P.add Q).mul (h.mul h)).mul (t.mul t)))))
            (prove rationalRing rationalRingLaws (.cons (waveGrowth zero one Nat.zero δ₀
            ((δ₁.add ((h.mul (zero.mul δ₀)).mul oneHalf)).add (N.mul (h.mul h)))
            ((((P.add P).add (Q.add Q)).add K).mul (h.mul h)) t) (.cons δ₀ (.cons δ₁ (.cons h (.cons
            oneHalf (.cons N (.cons t (.cons P (.cons Q (.cons K (Variables.nil
            rationalRing))))))))))) (.add e0 (.add (.add (.add e1 (.mul (.add (.add e2
            (.mul (.mul e3 (.mul .zero e1)) e4)) (.mul e5 (.mul e3 e3))) e6))
            (.mul (.mul (.add (.add (.add e7 e7)
            (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
            (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
            (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
            (.mul e3 e3)) (.mul (.mul e6 e6) e4))) (.mul .one (.mul (.mul (.add e7
            (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))) (.mul e3
            e3)) (.mul e6 e6))))) (.add (.add (.add e1 (.mul (.add e2 (.mul e5 (.mul e3 e3))) e6))
            (.mul (.mul (.add (.add e7
            (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
            (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
            .zero)))))))))) e4)) (.mul e3 e3)) (.mul e6 e6))) (.add e0 (.mul (.add e4 e4)
            (.mul (.mul (.add e7 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
            .zero)))))))))) (.mul e3 e3)) (.mul e6 e6))))) rfl)))

end Omega.GridScheme
