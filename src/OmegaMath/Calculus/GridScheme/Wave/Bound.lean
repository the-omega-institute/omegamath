/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.GridScheme.Bounds
public import OmegaMath.Calculus.GridScheme.Wave.Cone

/-!
Omega original.

Bounds in the maximum norm for the scheme of the wave equation with equal steps, read off the
formula over the backward cone. They are linear in the errors of the initial data and quadratic in
the number of steps times the source, they use only values inside the cone, and explicit solutions
attain them with equality at every time. With bounded initial velocities the bound has no factor
that grows when the step becomes small.
-/

noncomputable section

@[expose] public section

namespace Omega.GridScheme

open Omega.Polynomial (Expr Variables prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one ofNat half)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans add_congr)
open FiniteRatio (le_refl le_trans le_congr add_le_add le_of_equivalent ge_of_equivalent)

variable {e s : Nat → Int → FiniteRatio}

/-- The number `n (n + 1) / 2`, the sum of `1, 2, ..., n`. -/
def triangle (n : Nat) : FiniteRatio := ((ofNat n).mul (ofNat n.succ)).half

/-- The sum `n (n + 1) / 2` grows by `n + 1`. -/
theorem triangle_succ (n : Nat) :
    Equivalent (triangle n.succ) ((triangle n).add (ofNat n.succ)) :=
  let c := oneHalf
  let x := ofNat n.succ
  have halves : Equivalent ((x.mul c).add (x.mul c)) x := FiniteRatio.half_add_half x
  (eqv_of_certificate (add_congr (FiniteRatio.mul_congr (equivalent_refl (x.mul c)) (ofNat_succ
      n.succ)) (add_congr (FiniteRatio.mul_congr (equivalent_refl (x.mul c)) (ofNat_succ n))
      halves)) (prove rationalRing rationalRingLaws (.cons x (.cons (ofNat n.succ.succ) (.cons c
      (.cons (ofNat n) (Variables.nil rationalRing))))) (.add (.mul (.mul e0 e1) e2)
      (.add (.mul (.mul e0 e2) (.add e0 .one)) (.add (.mul (.mul e0 e2) (.add e3 .one)) e0)))
      (.add (.add (.mul (.mul e3 e0) e2) e0) (.add (.mul (.mul e0 e2) e1) (.add (.mul (.mul e0 e2)
      e0) (.add (.mul e0 e2) (.mul e0 e2))))) rfl))

/-- The number `n (n + 1) / 2` is nonnegative. -/
theorem triangle_nonneg (n : Nat) : Le zero (triangle n) :=
  FiniteRatio.mul_nonneg (FiniteRatio.mul_nonneg (ofNat_nonneg n) (ofNat_nonneg n.succ))
    oneHalf_pos.left

/-- The sum of `(l + 1) c` over `l < n` is `n (n + 1) / 2` times `c`. -/
theorem sum_weighted_const (c : FiniteRatio) (n : Nat) :
    Equivalent (sum (fun l => ((ofNat l.succ).mul c)) n) ((triangle n).mul c) :=
  Nat.rec (motive := fun n =>
      Equivalent (sum (fun l => ((ofNat l.succ).mul c)) n) ((triangle n).mul c))
    (prove rationalRing rationalRingLaws (.cons (ofNat Nat.zero.succ) (.cons oneHalf (.cons c
        (Variables.nil rationalRing)))) .zero (.mul (.mul (.mul .zero e0) e1) e2) rfl)
    (fun n ih => eqv_of_certificate (add_congr ih (FiniteRatio.mul_congr (equivalent_symm
        (triangle_succ n)) (equivalent_refl c))) (prove rationalRing rationalRingLaws (.cons
        (sum (fun l => (ofNat l.succ).mul c) n) (.cons (ofNat n.succ) (.cons c (.cons (triangle n)
        (.cons (triangle n.succ) (Variables.nil rationalRing)))))) (.add (.add e0 (.mul e1 e2))
        (.add (.mul e3 e2) (.mul e4 e2))) (.add (.mul e4 e2) (.add e0 (.mul (.add e3 e1) e2))) rfl))
        n

/-! ### The bound over the backward cone -/

/-- A row of `l` values with absolute values at most `m` has absolute value at most `l m`. -/
theorem abs_row_le {f : Int → FiniteRatio} {j : Int} {l : Nat} {m : FiniteRatio}
    (h : ∀ k, Nat.lt k l → Le (f (conePlace j l k)).abs m) :
    Le (row rationalRing f j l).abs ((ofNat l).mul m) :=
  le_trans (abs_sum_le (g := fun _ => m) h) (le_of_equivalent (sum_const m l))

/-- The sources in the backward cone with bounds `σ l` at the time `l` steps before the last centre
have a sum with absolute value at most the sum of `(l + 1) σ l`. -/
theorem abs_sources_le {n : Nat} {j : Int} {σ : Nat → FiniteRatio}
    (h : ∀ l, Nat.lt l n → ∀ k, Nat.lt k l.succ →
      Le (s (n.sub l) (conePlace j l.succ k)).abs (σ l)) :
    Le (sum (fun l => row rationalRing (s (n.sub l)) j l.succ) n).abs
      (sum (fun l => ((ofNat l.succ).mul (σ l))) n) :=
  abs_sum_le (fun l hl => abs_row_le (h l hl))

/-- **Maximum norm bound, two initial levels.** Let `a` bound the `n` values at time zero strictly
inside the backward cone of `(n + 1, j)`, `b` the `n + 1` values at time one in the cone, and `σ l`
the `l + 1` sources at time `n - l` in the cone. Then `|e(n + 1, j)|` is at most
`(n + 1) b + n a` plus the sum of `(l + 1) σ l` over `l < n`. -/
theorem wave_bound {n : Nat} {j : Int} {a b : FiniteRatio} {σ : Nat → FiniteRatio}
    (h : ∀ m, Nat.lt m n → ∀ i, WaveStep rationalRing e s m i)
    (h0 : ∀ k, Nat.lt k n → Le (e Nat.zero (conePlace j n k)).abs a)
    (h1 : ∀ k, Nat.lt k n.succ → Le (e Nat.one (conePlace j n.succ k)).abs b)
    (hs : ∀ l, Nat.lt l n → ∀ k, Nat.lt k l.succ →
      Le (s (n.sub l) (conePlace j l.succ k)).abs (σ l)) :
    Le (e n.succ j).abs
      ((((ofNat n.succ).mul b).add ((ofNat n).mul a)).add (sum (fun l => (ofNat l.succ).mul (σ l))
          n)) :=
  abs_le_congr (equivalent_symm (cone_formula rationalRingLaws n h j))
    (abs_add_le (abs_sub_le (abs_row_le h1) (abs_row_le h0)) (abs_sources_le hs))

/-- What holds at the times `1, 2, ..., n` holds at the time `n - l` for `l < n`. -/
theorem at_earlier_time {P : Nat → Prop} {n l : Nat} (h : ∀ m, Nat.lt m n → P m.succ)
    (hl : Nat.lt l n) : P (n.sub l) :=
  have pos : Nat.lt Nat.zero (n.sub l) := Nat.sub_pos_of_lt hl
  Eq.subst (motive := P) (Nat.succ_pred_eq_of_pos pos)
    (h (n.sub l).pred (Nat.lt_of_lt_of_le (Nat.pred_lt (Nat.ne_of_gt pos)) (Nat.sub_le n _)))

/-- **Maximum norm bound, uniform form.** If `|e(0, i)| ≤ a`, `|e(1, i)| ≤ b` and `|s(m, i)| ≤ σ`
everywhere, then `|e(n + 1, j)| ≤ (n + 1) b + n a + σ n (n + 1) / 2`. -/
theorem wave_bound_uniform {n : Nat} {a b σ : FiniteRatio}
    (h : ∀ m, Nat.lt m n → ∀ i, WaveStep rationalRing e s m i)
    (h0 : ∀ i, Le (e Nat.zero i).abs a) (h1 : ∀ i, Le (e Nat.one i).abs b)
    (hs : ∀ m, Nat.lt m n → ∀ i, Le (s m.succ i).abs σ) (j : Int) :
    Le (e n.succ j).abs ((((ofNat n.succ).mul b).add ((ofNat n).mul a)).add ((triangle n).mul σ)) :=
  le_trans (wave_bound (σ := fun _ => σ) h (fun _ _ => h0 _) (fun _ _ => h1 _)
      (fun _ hl _ _ => at_earlier_time (P := fun m => ∀ i, Le (s m i).abs σ) hs hl _))
    (FiniteRatio.add_le_add_left (le_of_equivalent (sum_weighted_const σ n)) _)

/-! ### Solutions that attain the bound -/

/-- The row of a constant is the number of its places times the constant. -/
theorem row_const (c : FiniteRatio) (j : Int) (l : Nat) :
    Equivalent (row rationalRing (fun _ => c) j l) ((ofNat l).mul c) := sum_const c l

/-- The solution with the value `-a` at time zero, `b` at time one and the constant source `σ`. -/
def extremalWave (a b σ : FiniteRatio) : Nat → Int → FiniteRatio :=
  waveSolution rationalRing (fun _ => a.neg) (fun _ => b) (fun _ _ => σ)

/-- The value of this solution at time `n + 1` is `(n + 1) b + n a + σ n (n + 1) / 2`. -/
theorem extremalWave_value (a b σ : FiniteRatio) (n : Nat) (j : Int) :
    Equivalent (extremalWave a b σ n.succ j)
      ((((ofNat n.succ).mul b).add ((ofNat n).mul a)).add ((triangle n).mul σ)) :=
  let e := extremalWave a b σ
  have formula := cone_formula rationalRingLaws n
    (fun m _ i => waveSolution_step rationalRingLaws (fun _ => a.neg) (fun _ => b) (fun _ _ => σ)
      m i) j
  have sources : Equivalent (sum (fun l => row rationalRing (fun _ => σ) j l.succ) n)
      ((triangle n).mul σ) :=
    equivalent_trans (sum_congr (fun l _ => row_const σ j l.succ)) (sum_weighted_const σ n)
  (eqv_of_certificate (add_congr formula (add_congr (row_const b j n.succ) (add_congr
      (equivalent_symm (row_const a.neg j n)) sources))) (prove rationalRing rationalRingLaws (.cons
      (e n.succ j) (.cons (row rationalRing (e Nat.one) j n.succ) (.cons (row rationalRing
      (e Nat.zero) j n) (.cons (sum (fun l => row rationalRing (fun _ => σ) j l.succ) n) (.cons
      (ofNat n.succ) (.cons b (.cons (triangle n) (.cons σ (.cons (ofNat n) (.cons a (Variables.nil
      rationalRing))))))))))) (.add e0 (.add (.add (.sub e1 e2) e3) (.add (.mul e4 e5) (.add e2
      (.mul e6 e7))))) (.add (.add (.add (.mul e4 e5)
      (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
      (.mul e6 e7)) (.add e0 (.add e1
      (.add (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
      (.neg (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
      e3)))) rfl))

/-- **The bound is attained.** For all `a`, `b`, `σ ≥ 0` one solution has `|e(0, i)| = a`,
`|e(1, i)| = b`, sources of absolute value `σ` and, at every time `n + 1` and every place, the
absolute value `(n + 1) b + n a + σ n (n + 1) / 2`. -/
theorem wave_bound_attained {a b σ : FiniteRatio} (ha : Le zero a) (hb : Le zero b)
    (hσ : Le zero σ) :
    let e := extremalWave a b σ
    And (∀ n i, WaveStep rationalRing e (fun _ _ => σ) n i)
      (And (And (∀ i, Equivalent (e Nat.zero i).abs a) (∀ i, Equivalent (e Nat.one i).abs b))
        (∀ n j, Equivalent (e n.succ j).abs
          ((((ofNat n.succ).mul b).add ((ofNat n).mul a)).add ((triangle n).mul σ)))) :=
  And.intro (fun n i => waveSolution_step rationalRingLaws _ _ _ n i)
    (And.intro
      (And.intro (fun _ => equivalent_trans (FiniteRatio.abs_neg a) (FiniteRatio.abs_of_nonneg ha))
        (fun _ => FiniteRatio.abs_of_nonneg hb))
      (fun n j => equivalent_trans (FiniteRatio.abs_congr (extremalWave_value a b σ n j))
        (FiniteRatio.abs_of_nonneg (add_nonneg
          (add_nonneg (FiniteRatio.mul_nonneg (ofNat_nonneg n.succ) hb)
            (FiniteRatio.mul_nonneg (ofNat_nonneg n) ha))
          (FiniteRatio.mul_nonneg (triangle_nonneg n) hσ)))))

/-! ### Initial velocities -/

/-- The initial velocity at `i` times the step: the value at time one minus the mean of the two
neighbours at time zero. -/
def initialMotion (e : Nat → Int → FiniteRatio) (i : Int) : FiniteRatio :=
  ((e Nat.one i).sub (((e Nat.zero (i.add Int.one)).add (e Nat.zero (i.sub Int.one))).mul oneHalf))

/-- The doubled velocity is twice the initial motion. -/
theorem doubledVelocity_eq (e : Nat → Int → FiniteRatio) (i : Int) :
    Equivalent (doubledVelocity rationalRing e i) ((initialMotion e i).add (initialMotion e i)) :=
  let c := ((e Nat.zero (i.add Int.one)).add (e Nat.zero (i.sub Int.one)))
  (eqv_of_certificate (FiniteRatio.mul_congr (equivalent_refl c) oneHalf_add) (prove rationalRing
      rationalRingLaws (.cons (e Nat.one i) (.cons c (.cons oneHalf (Variables.nil rationalRing))))
      (.add (.sub (.add e0 e0) e1) (.mul e1 .one)) (.add (.add (.sub e0 (.mul e1 e2)) (.sub e0
      (.mul e1 e2))) (.mul e1 (.add e2 e2))) rfl))

/-- **Maximum norm bound with initial velocities.** Let `a` bound the two initial values at the
outer places `j + n + 1` and `j - n - 1`, `w` the initial motions at the places in the cone at time
one, and `σ l` the `l + 1` sources at time `n - l` in the cone. Then `|e(n + 1, j)|` is at most
`a + (n + 1) w` plus the sum of `(l + 1) σ l` over `l < n`. -/
theorem wave_bound_motion {n : Nat} {j : Int} {a w : FiniteRatio} {σ : Nat → FiniteRatio}
    (h : ∀ m, Nat.lt m n → ∀ i, WaveStep rationalRing e s m i)
    (right : Le (e Nat.zero ((j.add (Int.ofNat n.succ)))).abs a)
    (left : Le (e Nat.zero ((j.sub (Int.ofNat n.succ)))).abs a)
    (motion : ∀ k, Nat.lt k n.succ → Le (initialMotion e (conePlace j n.succ k)).abs w)
    (hs : ∀ l, Nat.lt l n → ∀ k, Nat.lt k l.succ →
      Le (s (n.sub l) (conePlace j l.succ k)).abs (σ l)) :
    Le (e n.succ j).abs
      ((a.add ((ofNat n.succ).mul w)).add (sum (fun l => (ofNat l.succ).mul (σ l)) n)) :=
  let S := sum (fun l => ((ofNat l.succ).mul (σ l))) n
  have sources : Le (sum (fun l => row rationalRing (s (n.sub l)) j l.succ) n).abs S :=
    abs_sources_le hs
  have velocities : Le (row rationalRing (doubledVelocity rationalRing e) j n.succ).abs
      ((ofNat n.succ).mul (w.add w)) :=
    abs_row_le (fun k hk => abs_le_congr
      (equivalent_symm (doubledVelocity_eq e (conePlace j n.succ k)))
      (abs_add_le (motion k hk) (motion k hk)))
  abs_le_of_add_self (le_congr (FiniteRatio.abs_congr
      (equivalent_symm (dAlembert_formula rationalRingLaws n h j)))
    (prove rationalRing rationalRingLaws (.cons a (.cons (ofNat n.succ) (.cons w (.cons S
        (Variables.nil rationalRing))))) (.add (.add (.add e0 e0) (.mul e1 (.add e2 e2))) (.add e3
        e3)) (.add (.add (.add e0 (.mul e1 e2)) e3) (.add (.add e0 (.mul e1 e2)) e3)) rfl)
    (abs_add_le (abs_add_le (abs_add_le right left) velocities) (abs_add_le sources sources)))

end Omega.GridScheme
