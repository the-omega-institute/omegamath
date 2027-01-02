/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.GridScheme.Wave.Comparison
public import OmegaMath.Calculus.GridScheme.Growth.Bound

/-!
Omega original.

Error bounds for the scheme of the semilinear wave equation `u_tt = u_xx + f(u)` with equal steps
`h` in time and place. The constants depend only on the final time `T` and the Lipschitz constant
`L` of `f`, and they are computed. The sharp bound for a given step is the solution of a recurrence
in time alone.
-/

noncomputable section

@[expose] public section

namespace Omega.GridScheme

open Omega.Polynomial (Expr Variables prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one ofNat)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans add_congr mul_congr)
open FiniteRatio (le_refl le_trans le_congr add_le_add le_of_equivalent ge_of_equivalent)
open FiniteRatio (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)

variable {L β T h a b τ : FiniteRatio} {M : Nat} {e s : Nat → Int → FiniteRatio}

/-! ### The sharp bound for one step -/

/-- Consecutive values of the sequence with `G(0) = a`, `G(1) = a + b` and
`G(n + 2) = 2 G(n + 1) - G(n) + c G(n + 1) + σ`. -/
def timeLevels (c σ a b : FiniteRatio) (n : Nat) : Prod FiniteRatio FiniteRatio :=
  Nat.rec (motive := fun _ => Prod FiniteRatio FiniteRatio) ⟨a, a.add b⟩
    (fun _ p => ⟨p.snd, (((p.snd.add p.snd).sub p.fst).add ((c.mul p.snd).add σ))⟩) n

/-- The sequence with `G(0) = a`, `G(1) = a + b` and
`G(n + 2) = 2 G(n + 1) - G(n) + c G(n + 1) + σ`. -/
def timeMajorant (c σ a b : FiniteRatio) (n : Nat) : FiniteRatio := (timeLevels c σ a b n).fst

/-- The sequence, as a function that does not depend on the place, solves the scheme with the
source `c G + σ`. -/
theorem timeMajorant_step (c σ a b : FiniteRatio) (n : Nat) (i : Int) :
    WaveStep rationalRing (fun n _ => timeMajorant c σ a b n)
      (fun n _ => ((c.mul (timeMajorant c σ a b n)).add σ)) n i := equivalent_refl _

/-- **The sharp bound for sources that grow with the solution.** If the absolute values of the
initial values, of the initial motions and of the sources `s(m, i)` are at most `a`, `b` and
`c |e(m, i)| + σ`, then `|e(n, j)|` is at most the sequence `G(n)`. -/
theorem wave_bound_majorant {c σ : FiniteRatio} {N : Nat} (hc : Le zero c)
    (step : ∀ m : Nat, Nat.lt m N → ∀ i, WaveStep rationalRing e s m i)
    (start : ∀ i, Le (e Nat.zero i).abs a) (motion : ∀ i, Le (initialMotion e i).abs b)
    (source : ∀ m : Nat, Nat.lt m N → ∀ i, Le (s m.succ i).abs ((c.mul (e m.succ i).abs).add σ)) :
    ∀ n, Nat.le n N.succ → ∀ j, Le (e n j).abs (timeMajorant c σ a b n) :=
  let G := timeMajorant c σ a b
  wave_comparison (N := N) (G := G) step start
    (fun i => le_trans (motion i) (le_of_equivalent (prove rationalRing rationalRingLaws (.cons b
        (.cons a (Variables.nil rationalRing))) e0 (.sub (.add e1 e0) e1) rfl)))
    (fun (m : Nat) hm small i => le_trans (source m hm i)
      ((le_of_certificate (mul_le_mul_of_nonneg_left hc (small m.succ (Nat.le_refl _) i)) (prove
          rationalRing rationalRingLaws (.cons c (.cons (e m.succ i).abs (.cons σ (.cons (G m.succ)
          (.cons (G m) (Variables.nil rationalRing)))))) (.add (.add (.mul e0 e1) e2) (.mul e0 e3))
          (.add (.add (.sub (.add (.sub (.add e3 e3) e4) (.add (.mul e0 e3) e2)) (.add e3 e3)) e4)
          (.mul e0 e1)) rfl))))

/-- For `a, b, c, σ ≥ 0` the sequence `G` is nonnegative. As a function that does not depend on the
place it has the initial values `a`, the initial motions `b` and sources of absolute value
`c |G(m)| + σ`, so that `wave_bound_majorant` holds for it with equality everywhere. -/
theorem wave_bound_majorant_attained {c σ : FiniteRatio} (ha : Le zero a) (hb : Le zero b)
    (hc : Le zero c) (hσ : Le zero σ) :
    let G : Nat → Int → FiniteRatio := fun n _ => timeMajorant c σ a b n
    And (And (∀ i, Equivalent (G Nat.zero i).abs a) (∀ i, Equivalent (initialMotion G i).abs b))
      (∀ n i, And (WaveStep rationalRing G (fun n i => ((c.mul (G n i)).add σ)) n i)
        (And (Equivalent ((c.mul (G n i)).add σ).abs ((c.mul (G n i).abs).add σ))
          (Equivalent (G n i).abs (timeMajorant c σ a b n)))) :=
  let G := timeMajorant c σ a b
  let null : Nat → Int → FiniteRatio := fun _ _ => zero
  have nothing {x m : FiniteRatio} (hm : Le zero m) (hx : Equivalent x zero) : Le x.abs m :=
    le_trans (le_of_equivalent (equivalent_trans (FiniteRatio.abs_congr hx)
      (FiniteRatio.abs_of_nonneg (le_refl zero)))) hm
  have nonneg (n : Nat) : Le zero (G n) :=
    nonneg_of_abs_le (wave_bound_majorant (e := null) (s := null) (N := n) hc
      (fun _ _ _ => prove rationalRing rationalRingLaws (Variables.nil rationalRing) .zero
          (.add (.sub (.add .zero .zero) .zero) .zero) rfl)
      (fun _ => nothing ha (equivalent_refl zero))
      (fun _ => nothing hb (prove rationalRing rationalRingLaws (.cons oneHalf (Variables.nil
          rationalRing)) (.sub .zero (.mul (.add .zero .zero) e0)) .zero rfl))
      (fun _ _ _ => nothing (add_nonneg (mul_nonneg hc (FiniteRatio.abs_nonneg _)) hσ)
        (equivalent_refl zero)) n (Nat.le_succ n) Int.zero)
  And.intro (And.intro (fun _ => FiniteRatio.abs_of_nonneg ha)
      (fun _ => equivalent_trans (FiniteRatio.abs_congr
        (eqv_of_certificate (equivalent_symm (mul_congr (equivalent_refl a) oneHalf_add)) (prove
            rationalRing rationalRingLaws (.cons a (.cons b (.cons oneHalf (Variables.nil
            rationalRing)))) (.add (.sub (.add e0 e1) (.mul (.add e0 e0) e2)) (.mul e0 (.add e2
            e2))) (.add e1 (.mul e0 .one)) rfl))) (FiniteRatio.abs_of_nonneg hb)))
    (fun n i => And.intro (timeMajorant_step c σ a b n i)
      (And.intro (equivalent_trans
          (FiniteRatio.abs_of_nonneg (add_nonneg (mul_nonneg hc (nonneg n)) hσ))
          (add_congr (mul_congr (equivalent_refl c)
            (equivalent_symm (FiniteRatio.abs_of_nonneg (nonneg n)))) (equivalent_refl σ)))
        (FiniteRatio.abs_of_nonneg (nonneg n))))

/-! ### The bound up to a fixed time -/

/-- **Bound up to the time `T`.** Let `G(t) = a g₀(t) + b g₁(t) + τ g₂(t)` with the growth functions
for `L` on `[0, T]`. Suppose that `|e(0, i)| ≤ a`, that the initial motions are at most
`h b + h² τ / 2`, and that the sources satisfy `|s(m, i)| ≤ h² (L |e(m, i)| + τ)` wherever
`|e(m, i)| ≤ G(T)`. Then `|e(n, j)| ≤ G(n h)` for all grid points with `n h ≤ T`. -/
theorem wave_growth_bound (d : GrowthData L β M T) (hh : Le zero h) (hb : Le zero b)
    (hτ : Le zero τ)
    (step : ∀ m : Nat, Le ((ofNat m.succ.succ).mul h) T → ∀ i, WaveStep rationalRing e s m i)
    (start : ∀ i, Le (e Nat.zero i).abs a)
    (motion : ∀ i, Le (initialMotion e i).abs ((h.mul b).add (((h.mul h).mul τ).mul oneHalf)))
    (source : ∀ m : Nat, Le ((ofNat m.succ.succ).mul h) T → ∀ i,
      Le (e m.succ i).abs (waveGrowth L β M a b τ T) →
      Le (s m.succ i).abs ((h.mul h).mul ((L.mul (e m.succ i).abs).add τ))) :
    ∀ n, Le ((ofNat n).mul h) T → ∀ j, Le (e n j).abs (waveGrowth L β M a b τ ((ofNat n).mul h)) :=
  let y := waveGrowth L β M a b τ
  let time := fun n => ((ofNat n).mul h)
  let G := fun n => y (time n)
  have ha : Le zero a := nonneg_of_abs_le (start Int.zero)
  have nonneg (n : Nat) : Le zero (time n) := mul_nonneg (ofNat_nonneg n) hh
  have mono {m n : Nat} (l : Nat.le m n) : Le (time m) (time n) :=
    mul_le_mul_of_nonneg_right hh (ofNat_le l)
  have next (n : Nat) : Equivalent (time n.succ) ((time n).add h) :=
    eqv_of_certificate (mul_congr (ofNat_succ n) (equivalent_refl h)) (prove rationalRing
        rationalRingLaws (.cons (ofNat n.succ) (.cons h (.cons (ofNat n) (Variables.nil
        rationalRing)))) (.add (.mul e0 e1) (.mul (.add e2 .one) e1)) (.add (.add (.mul e2 e1) e1)
        (.mul e0 e1)) rfl)
  have prev (n : Nat) : Equivalent (time n) ((time n.succ).sub h) :=
    eqv_of_certificate (equivalent_symm (next n)) (prove rationalRing rationalRingLaws (.cons
        (time n) (.cons (time n.succ) (.cons h (Variables.nil rationalRing)))) (.add e0 e1)
        (.add (.sub e1 e2) (.add e0 e2)) rfl)
  have origin : Equivalent (time Nat.zero) zero := prove rationalRing rationalRingLaws (.cons h
      (Variables.nil rationalRing)) (.mul .zero e0) .zero rfl
  have unit : Equivalent (time Nat.one) h := prove rationalRing rationalRingLaws (.cons h
      (Variables.nil rationalRing)) (.mul .one e0) e0 rfl
  have first : Le a (G Nat.zero) :=
    le_of_certificate (add_le_add (le_waveGrowth d ha hb hτ (nonneg Nat.zero)) (add_le_add
        (mul_nonneg hb (nonneg Nat.zero)) (mul_nonneg hτ (mul_nonneg (mul_nonneg (nonneg Nat.zero)
        (nonneg Nat.zero)) oneHalf_pos.left)))) (prove rationalRing rationalRingLaws (.cons a (.cons
        (G Nat.zero) (.cons b (.cons (time Nat.zero) (.cons τ (.cons oneHalf (Variables.nil
        rationalRing))))))) (.add e0 (.add e1 (.add (.mul e2 e3) (.mul e4 (.mul (.mul e3 e3) e5)))))
        (.add e1 (.add (.add (.add e0 (.mul e2 e3)) (.mul e4 (.mul (.mul e3 e3) e5))) (.add .zero
        .zero))) rfl)
  have second : Le ((h.mul b).add (((h.mul h).mul τ).mul oneHalf)) ((G Nat.one).sub (G Nat.zero)) :=
    le_of_certificate (add_le_add (waveGrowth_rise d ha hb hτ hh) (add_le_add (ge_of_equivalent
        (waveGrowth_congr unit)) (le_of_equivalent (waveGrowth_congr origin)))) (prove rationalRing
        rationalRingLaws (.cons h (.cons b (.cons τ (.cons oneHalf (.cons (y h) (.cons (y zero)
        (.cons (G Nat.one) (.cons (G Nat.zero) (Variables.nil rationalRing)))))))))
        (.add (.add (.mul e0 e1) (.mul (.mul (.mul e0 e0) e2) e3)) (.add (.sub e4 e5) (.add e6 e5)))
        (.add (.sub e6 e7) (.add (.add (.mul e0 e1) (.mul (.mul (.mul e0 e0) e2) e3)) (.add e4 e7)))
        rfl)
  have curve (m : Nat) (hm : Le (time m.succ.succ) T) :
      Le ((h.mul h).mul ((L.mul (G m.succ)).add τ)) (timeCurvature G m.succ) :=
    le_of_certificate (add_le_add (waveGrowth_second d ha hb hτ (nonneg m.succ) (le_trans
        (mono (Nat.le_succ m.succ)) hm) hh) (add_le_add (ge_of_equivalent (waveGrowth_congr
        (next m.succ))) (ge_of_equivalent (waveGrowth_congr (prev m))))) (prove rationalRing
        rationalRingLaws (.cons h (.cons L (.cons (G m.succ) (.cons τ (.cons (y ((time m.succ).add
        h)) (.cons (y ((time m.succ).sub h)) (.cons (G m.succ.succ) (.cons (G m) (Variables.nil
        rationalRing))))))))) (.add (.mul (.mul e0 e0) (.add (.mul e1 e2) e3)) (.add (.add (.sub e4
        (.add e2 e2)) e5) (.add e6 e7))) (.add (.add (.sub e6 (.add e2 e2)) e7) (.add (.mul (.mul e0
        e0) (.add (.mul e1 e2) e3)) (.add e4 e5))) rfl)
  have square : Le zero (h.mul h) := mul_nonneg hh hh
  fun n => Nat.casesOn (motive := fun n => Le (time n) T → ∀ j, Le (e n j).abs (G n)) n
    (fun _ j => le_trans (start j) first)
    (fun N hN j =>
      have inside {m : Nat} (hm : Nat.lt m N) : Le (time m.succ.succ) T :=
        le_trans (mono (Nat.succ_le_succ hm)) hN
      wave_comparison (N := N) (fun m hm => step m (inside hm))
        (fun i => le_trans (start i) first) (fun i => le_trans (motion i) second)
        (fun m hm small i =>
          have here : Le (e m.succ i).abs (G m.succ) := small m.succ (Nat.le_refl _) i
          have final : Le (G m.succ) (y T) := waveGrowth_mono d ha hb hτ (nonneg m.succ)
            (le_trans (mono (Nat.le_succ m.succ)) (inside hm))
          le_trans (source m (inside hm) i (le_trans here final))
            (le_trans (mul_le_mul_of_nonneg_left square
              (add_le_add (mul_le_mul_of_nonneg_left d.left.left here) (le_refl τ)))
              (curve m (inside hm))))
        N.succ (Nat.le_refl _) j)

/-! ### The semilinear equation -/

/-- The equation of the scheme for `u_tt = u_xx + f(u)` with centre `(n + 1, j)`: the new value is
the sum of the two neighbours minus the old value plus `h² f(u(n + 1, j))`. The function `f` may
depend on the grid point. -/
def SemilinearStep (h : FiniteRatio) (f : Nat → Int → FiniteRatio → FiniteRatio)
    (u : Nat → Int → FiniteRatio) (n : Nat) (j : Int) : Prop :=
  WaveStep rationalRing u (fun n j => ((h.mul h).mul (f n j (u n j)))) n j

/-- The values `v` satisfy the equation with centre `(n + 1, j)` up to `h² τ`. -/
def SemilinearResidual (h τ : FiniteRatio) (f : Nat → Int → FiniteRatio → FiniteRatio)
    (v : Nat → Int → FiniteRatio) (n : Nat) (j : Int) : Prop :=
  Le ((v n.succ.succ j).sub ((((v n.succ (j.add Int.one)).add (v n.succ (j.sub Int.one))).sub
      (v n j)).add ((h.mul h).mul (f n.succ j (v n.succ j))))).abs ((h.mul h).mul τ)

/-- **Error of the semilinear scheme.** Let `u` solve the scheme and let `v` satisfy it up to
`h² τ`. Let `a` bound the errors at time zero and `h b + h² τ / 2` the errors of the initial motion.
Let `f` be Lipschitz with the constant `L` between a value of `v` and any number whose distance from
it is at most `G(T)`. Then `|u(n, j) - v(n, j)|` is at most
`G(n h) = a g₀(n h) + b g₁(n h) + τ g₂(n h)` for all grid points with `n h ≤ T`. -/
theorem semilinear_error {f : Nat → Int → FiniteRatio → FiniteRatio}
    {u v : Nat → Int → FiniteRatio} (d : GrowthData L β M T) (hh : Le zero h) (hb : Le zero b)
    (hτ : Le zero τ)
    (scheme : ∀ m : Nat, Le ((ofNat m.succ.succ).mul h) T → ∀ i, SemilinearStep h f u m i)
    (residual : ∀ m : Nat, Le ((ofNat m.succ.succ).mul h) T → ∀ i, SemilinearResidual h τ f v m i)
    (lipschitz : ∀ m i x, Le (x.sub (v m i)).abs (waveGrowth L β M a b τ T) →
      Le ((f m i x).sub (f m i (v m i))).abs (L.mul (x.sub (v m i)).abs))
    (start : ∀ i, Le ((u Nat.zero i).sub (v Nat.zero i)).abs a)
    (motion : ∀ i, Le ((initialMotion u i).sub (initialMotion v i)).abs
      ((h.mul b).add (((h.mul h).mul τ).mul oneHalf))) :
    ∀ n, Le ((ofNat n).mul h) T → ∀ j,
      Le ((u n j).sub (v n j)).abs (waveGrowth L β M a b τ ((ofNat n).mul h)) :=
  let defect := fun (n : Nat) (j : Int) =>
    ((v n.succ j).sub ((((v n (j.add Int.one)).add (v n (j.sub Int.one))).sub (v n.pred j)).add
        ((h.mul h).mul (f n j (v n j)))))
  let source := fun (n : Nat) (j : Int) =>
    (((h.mul h).mul ((f n j (u n j)).sub (f n j (v n j)))).sub (defect n j))
  have square : Le zero (h.mul h) := mul_nonneg hh hh
  wave_growth_bound (e := fun n j => (u n j).sub (v n j)) (s := source) d hh hb hτ
    (fun m hm i =>
      eqv_of_certificate (scheme m hm i) (prove rationalRing rationalRingLaws (.cons (u m.succ.succ
          i) (.cons (v m.succ.succ i) (.cons (u m.succ (i.add Int.one)) (.cons (u m.succ (i.sub
          Int.one)) (.cons (u m i) (.cons h (.cons (f m.succ i (u m.succ i)) (.cons (v m.succ (i.add
          Int.one)) (.cons (v m.succ (i.sub Int.one)) (.cons (v m i) (.cons (f m.succ i (v m.succ
          i)) (Variables.nil rationalRing)))))))))))) (.add (.sub e0 e1) (.add (.sub (.add e2 e3)
          e4) (.mul (.mul e5 e5) e6))) (.add (.add (.sub (.add (.sub e2 e7) (.sub e3
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))) (.sub e4
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
          (.sub (.mul (.mul e5 e5) (.sub e6
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))))))) (.sub e1 (.add (.sub (.add e7
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
          (.mul (.mul e5 e5) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ .zero)))))))))))))))) e0) rfl))
    start
    (fun i => abs_le_congr (equivalent_symm (initialMotion_sub i)) (motion i))
    (fun m hm i small => le_trans
      (abs_sub_le (abs_mul_le square (lipschitz m.succ i (u m.succ i) small)) (residual m hm i))
      (le_of_equivalent (prove rationalRing rationalRingLaws (.cons h (.cons L (.cons
          ((u m.succ i).sub (v m.succ i)).abs (.cons τ (Variables.nil rationalRing)))))
          (.add (.mul (.mul e0 e0) (.mul e1 e2)) (.mul (.mul e0 e0) e3)) (.mul (.mul e0 e0)
          (.add (.mul e1 e2) e3)) rfl)))

/-- The constant `C(T, L)` of the error bound: the largest of the three growth functions at `T`,
with the integer part of `L T²` as their order. -/
def semilinearConstant (T L : FiniteRatio) : FiniteRatio :=
  let M := wholePart (L.mul (T.mul T))
  FiniteRatio.max (growth L two M Nat.zero T)
    (FiniteRatio.max (growth L two M Nat.one T) (growth L two M Nat.one.succ T))

/-- **Error of the semilinear scheme with one constant.** Under the same hypotheses with a function
`f` that is Lipschitz with the constant `L` everywhere, the error is at most
`C(T, L) (a + b + τ)` at all grid points with `n h ≤ T`. The constant does not depend on `h`. -/
theorem semilinear_error_constant {f : Nat → Int → FiniteRatio → FiniteRatio}
    {u v : Nat → Int → FiniteRatio} (hL : Le zero L) (hh : Le zero h) (hb : Le zero b)
    (hτ : Le zero τ)
    (scheme : ∀ m : Nat, Le ((ofNat m.succ.succ).mul h) T → ∀ i, SemilinearStep h f u m i)
    (residual : ∀ m : Nat, Le ((ofNat m.succ.succ).mul h) T → ∀ i, SemilinearResidual h τ f v m i)
    (lipschitz : ∀ m i x y, Le ((f m i x).sub (f m i y)).abs (L.mul (x.sub y).abs))
    (start : ∀ i, Le ((u Nat.zero i).sub (v Nat.zero i)).abs a)
    (motion : ∀ i, Le ((initialMotion u i).sub (initialMotion v i)).abs
      ((h.mul b).add (((h.mul h).mul τ).mul oneHalf))) :
    ∀ n, Le ((ofNat n).mul h) T → ∀ j,
      Le ((u n j).sub (v n j)).abs ((semilinearConstant T L).mul ((a.add b).add τ)) :=
  have d := growthData_wholePart hL T
  have ha : Le zero a := nonneg_of_abs_le (start Int.zero)
  fun n hn j => le_trans
    (semilinear_error d hh hb hτ scheme residual (fun m i x _ => lipschitz m i x (v m i)) start
      motion n hn j)
    (le_trans (waveGrowth_mono d ha hb hτ (mul_nonneg (ofNat_nonneg n) hh) hn)
      (waveGrowth_le ha hb hτ))

end Omega.GridScheme
