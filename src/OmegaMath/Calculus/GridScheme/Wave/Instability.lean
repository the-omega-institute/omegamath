/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.GridScheme.Sawtooth
public import OmegaMath.Calculus.GridScheme.Growth.Bound
public import OmegaMath.Calculus.GridScheme.Wave.EnergyBound

/-!
Omega original.

The sawtooth shows that the bounds of the discrete energy are sharp, and that the energy bounds the
solution for all times only if the step ratio is less than one. Let `ρ` be the square of the step
ratio. For `ρ ≥ 1` a solution with initial values `0` and `±1` has absolute value at least `n` at
the time `n` and at least `(4 ρ - 3)^n` at the time `n + 1`, at every place. On a grid of even
period the sizes of the levels are bounded for all solutions and all times by a multiple of the
initial size exactly when `ρ < 1`.

For `ρ = 1` the sawtooth grows linearly in the number of steps. This is no obstacle to convergence:
the bound of `wave_bound_uniform` and the error bounds of second order hold for equal steps.
-/

noncomputable section

@[expose] public section

namespace Omega.GridScheme

open Omega.Polynomial (Expr Variables prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one ofNat pow)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans add_congr mul_congr)
open FiniteRatio (le_refl le_trans le_congr add_le_add le_of_equivalent ge_of_equivalent)
open FiniteRatio (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)

/-! ### The energy bounds are sharp -/

/-- Equal terms have equal sums over a period. -/
theorem gridSum_congr {f g : Int → FiniteRatio} (h : ∀ j, Equivalent (f j) (g j)) (N : Nat) :
    Equivalent (gridSum f N) (gridSum g N) :=
  sum_congr (fun j _ => h (Int.ofNat j))

/-- For levels that do not depend on the place the energy is equal to its upper bound `V + ρ W`. -/
theorem energy_le_attained (ρ : FiniteRatio) (g : Nat → FiniteRatio) (N n : Nat) :
    let u : Nat → Int → FiniteRatio := fun n _ => g n
    Equivalent (energy rationalRing ρ u N n) (levelSize ρ u N n) :=
  let u : Nat → Int → FiniteRatio := fun n _ => g n
  equivalent_trans (gridSum_congr (f := energyDensity rationalRing ρ u n)
      (g := fun j => (((timeDifference u n j).mul (timeDifference u n j)).add (ρ.mul ((meanGradient
          u n j).mul (meanGradient u n j))))) (fun _ =>
      let a := g n
      let b := g n.succ
      (prove rationalRing rationalRingLaws (.cons b (.cons a (.cons ρ (.cons oneHalf (Variables.nil
          rationalRing))))) (.add (.mul (.sub e0 e1) (.sub e0 e1)) (.mul e2 (.mul (.sub e0 e0)
          (.sub e1 e1)))) (.add (.mul (.sub e0 e1) (.sub e0 e1)) (.mul e2
          (.mul (.mul (.add (.sub e0 e0) (.sub e1 e1)) e3) (.mul (.add (.sub e0 e0) (.sub e1 e1))
          e3)))) rfl)) N)
    (equivalent_trans (gridSum_add _ _ N) (add_congr (equivalent_refl _) (gridSum_mul ρ _ N)))

/-- The squares of the differences in time of sawtooth levels. -/
theorem sawtooth_time (g : Nat → FiniteRatio) (n : Nat) (j : Int) :
    let u : Nat → Int → FiniteRatio := fun n j => (g n).mul (sawtooth j)
    Equivalent ((timeDifference u n j).mul (timeDifference u n j))
      (((g n.succ).sub (g n)).mul ((g n.succ).sub (g n))) :=
  let s := sawtooth j
  let a := g n
  let b := g n.succ
  (eqv_of_certificate (mul_congr (equivalent_refl ((b.sub a).mul (b.sub a))) (sawtooth_square j))
      (prove rationalRing rationalRingLaws (.cons b (.cons s (.cons a (Variables.nil
      rationalRing)))) (.add (.mul (.sub (.mul e0 e1) (.mul e2 e1)) (.sub (.mul e0 e1) (.mul e2
      e1))) (.mul (.mul (.sub e0 e2) (.sub e0 e2)) .one)) (.add (.mul (.sub e0 e2) (.sub e0 e2))
      (.mul (.mul (.sub e0 e2) (.sub e0 e2)) (.mul e1 e1))) rfl))

/-- The gradient of the mean of two sawtooth levels. -/
theorem sawtooth_gradient (g : Nat → FiniteRatio) (n : Nat) (j : Int) :
    let u : Nat → Int → FiniteRatio := fun n j => (g n).mul (sawtooth j)
    Equivalent (meanGradient u n j) (((g n.succ).add (g n)).mul (sawtooth j)).neg :=
  let s := sawtooth j
  let s' := sawtooth (j.add Int.one)
  let a := g n
  let b := g n.succ
  (eqv_of_certificate (add_congr (mul_congr (equivalent_refl ((b.add a).mul oneHalf))
      (sawtooth_right j)) (mul_congr (equivalent_symm oneHalf_add) (equivalent_refl ((b.add a).mul
      s)))) (prove rationalRing rationalRingLaws (.cons b (.cons s' (.cons s (.cons a (.cons oneHalf
      (Variables.nil rationalRing)))))) (.add (.mul (.add (.sub (.mul e0 e1) (.mul e0 e2))
      (.sub (.mul e3 e1) (.mul e3 e2))) e4) (.add (.mul (.mul (.add e0 e3) e4) (.neg e2))
      (.mul (.add e4 e4) (.mul (.add e0 e3) e2)))) (.add (.neg (.mul (.add e0 e3) e2))
      (.add (.mul (.mul (.add e0 e3) e4) e1) (.mul .one (.mul (.add e0 e3) e2)))) rfl))

/-- The squares of the gradients of sawtooth levels. -/
theorem sawtooth_place (g : Nat → FiniteRatio) (n : Nat) (j : Int) :
    let u : Nat → Int → FiniteRatio := fun n j => (g n).mul (sawtooth j)
    Equivalent ((meanGradient u n j).mul (meanGradient u n j))
      (((g n.succ).add (g n)).mul ((g n.succ).add (g n))) :=
  let s := sawtooth j
  let c := ((g n.succ).add (g n))
  equivalent_trans (mul_congr (sawtooth_gradient g n j) (sawtooth_gradient g n j))
    (eqv_of_certificate (mul_congr (equivalent_refl (c.mul c)) (sawtooth_square j)) (prove
        rationalRing rationalRingLaws (.cons c (.cons s (Variables.nil rationalRing)))
        (.add (.mul (.neg (.mul e0 e1)) (.neg (.mul e0 e1))) (.mul (.mul e0 e0) .one))
        (.add (.mul e0 e0) (.mul (.mul e0 e0) (.mul e1 e1))) rfl))

/-- The mixed product of sawtooth levels. -/
theorem sawtooth_density (ρ : FiniteRatio) (g : Nat → FiniteRatio) (n : Nat) (j : Int) :
    let u : Nat → Int → FiniteRatio := fun n j => (g n).mul (sawtooth j)
    Equivalent (energyDensity rationalRing ρ u n j)
      (((one.sub ρ).mul (((g n.succ).sub (g n)).mul ((g n.succ).sub (g n)))).add (ρ.mul
          (((g n.succ).add (g n)).mul ((g n.succ).add (g n))))) :=
  let s := sawtooth j
  let s' := sawtooth (j.add Int.one)
  let a := g n
  let b := g n.succ
  have gap : Equivalent ((s'.sub s).mul (s'.sub s)) ((((one.add one).add one).add one).mul (s.mul
      s)) :=
    have e : Equivalent (s'.sub s) (s.neg.sub s) :=
      add_congr (sawtooth_right j) (equivalent_refl _)
    equivalent_trans (mul_congr e e) (prove rationalRing rationalRingLaws (.cons s (Variables.nil
        rationalRing)) (.mul (.sub (.neg e0) e0) (.sub (.neg e0) e0)) (.mul (.add (.add (.add .one
        .one) .one) .one) (.mul e0 e0)) rfl)
  (eqv_of_certificate (add_congr (mul_congr (equivalent_refl (ρ.mul (a.mul b))) gap) (mul_congr
      (equivalent_refl (((b.sub a).mul (b.sub a)).add ((((one.add one).add one).add one).mul (ρ.mul
      (a.mul b))))) (sawtooth_square j))) (prove rationalRing rationalRingLaws (.cons b (.cons s
      (.cons a (.cons ρ (.cons s' (Variables.nil rationalRing))))))
      (.add (.add (.mul (.sub (.mul e0 e1) (.mul e2 e1)) (.sub (.mul e0 e1) (.mul e2 e1))) (.mul e3
      (.mul (.sub (.mul e0 e4) (.mul e0 e1)) (.sub (.mul e2 e4) (.mul e2 e1)))))
      (.add (.mul (.mul e3 (.mul e2 e0)) (.mul (.add (.add (.add .one .one) .one) .one) (.mul e1
      e1))) (.mul (.add (.mul (.sub e0 e2) (.sub e0 e2)) (.mul (.add (.add (.add .one .one) .one)
      .one) (.mul e3 (.mul e2 e0)))) .one))) (.add (.add (.mul (.sub .one e3) (.mul (.sub e0 e2)
      (.sub e0 e2))) (.mul e3 (.mul (.add e0 e2) (.add e0 e2)))) (.add (.mul (.mul e3 (.mul e2 e0))
      (.mul (.sub e4 e1) (.sub e4 e1))) (.mul (.add (.mul (.sub e0 e2) (.sub e0 e2))
      (.mul (.add (.add (.add .one .one) .one) .one) (.mul e3 (.mul e2 e0)))) (.mul e1 e1)))) rfl))

/-- For sawtooth levels the energy is equal to its lower bound `(1 - ρ) V + ρ W`. -/
theorem le_energy_attained (ρ : FiniteRatio) (g : Nat → FiniteRatio) (N n : Nat) :
    let u : Nat → Int → FiniteRatio := fun n j => (g n).mul (sawtooth j)
    Equivalent (((one.sub ρ).mul (timePart u N n)).add (ρ.mul (placePart u N n))) (energy
        rationalRing ρ u N n) :=
  let u : Nat → Int → FiniteRatio := fun n j => (g n).mul (sawtooth j)
  let V := fun j => ((timeDifference u n j).mul (timeDifference u n j))
  let W := fun j => ((meanGradient u n j).mul (meanGradient u n j))
  equivalent_trans
    (equivalent_symm (equivalent_trans (gridSum_add _ _ N)
      (add_congr (gridSum_mul (one.sub ρ) V N) (gridSum_mul ρ W N))))
    (gridSum_congr (fun j => equivalent_trans
      (add_congr (mul_congr (equivalent_refl (one.sub ρ)) (sawtooth_time g n j))
        (mul_congr (equivalent_refl ρ) (sawtooth_place g n j)))
      (equivalent_symm (sawtooth_density ρ g n j))) N)

/-! ### Growth of the sawtooth -/

/-- Consecutive values of the sequence with `γ(0) = 0`, `γ(1) = 1` and
`γ(n + 2) = (4 ρ - 2) γ(n + 1) - γ(n)`. -/
def amplitudeLevels (ρ : FiniteRatio) (n : Nat) : Prod FiniteRatio FiniteRatio :=
  Nat.rec (motive := fun _ => Prod FiniteRatio FiniteRatio) ⟨zero, one⟩
    (fun _ p => ⟨p.snd, (((((((one.add one).add one).add one).mul ρ).sub (one.add one)).mul
        p.snd).sub p.fst)⟩) n

/-- The sequence with `γ(0) = 0`, `γ(1) = 1` and `γ(n + 2) = (4 ρ - 2) γ(n + 1) - γ(n)`. -/
def amplitude (ρ : FiniteRatio) (n : Nat) : FiniteRatio := (amplitudeLevels ρ n).fst

/-- The sawtooth solution `(-1)^(n + j) γ(n)`. -/
def sawtoothWave (ρ : FiniteRatio) (n : Nat) (j : Int) : FiniteRatio :=
  ((alternating n).mul (amplitude ρ n)).mul (sawtooth j)

/-- The sawtooth solution satisfies the scheme with the squared step ratio `ρ` everywhere. -/
theorem sawtoothWave_step (ρ : FiniteRatio) (n : Nat) (j : Int) :
    RatioStep rationalRing ρ (sawtoothWave ρ) n j :=
  let s := sawtooth j
  let t := alternating n
  let a := amplitude ρ n
  let b := amplitude ρ n.succ
  (eqv_of_certificate (add_congr (mul_congr (equivalent_refl (ρ.mul (t.neg.mul b))) (equivalent_symm
      (sawtooth_right j))) (mul_congr (equivalent_refl (ρ.mul (t.neg.mul b))) (equivalent_symm
      (sawtooth_left j)))) (prove rationalRing rationalRingLaws (.cons t (.cons ρ (.cons b (.cons a
      (.cons s (.cons (sawtooth (j.add Int.one)) (.cons (sawtooth (j.sub Int.one)) (Variables.nil
      rationalRing)))))))) (.add (.add (.mul (.mul (.neg (.neg e0))
      (.sub (.mul (.sub (.mul (.add (.add (.add .one .one) .one) .one) e1) (.add .one .one)) e2)
      e3)) e4) (.mul (.mul e0 e3) e4)) (.add (.mul (.mul e1 (.mul (.neg e0) e2)) e5) (.mul (.mul e1
      (.mul (.neg e0) e2)) e6))) (.add (.add (.add (.mul (.mul (.neg e0) e2) e4)
      (.mul (.mul (.neg e0) e2) e4)) (.mul e1 (.sub (.add (.mul (.mul (.neg e0) e2) e5)
      (.mul (.mul (.neg e0) e2) e6)) (.add (.mul (.mul (.neg e0) e2) e4) (.mul (.mul (.neg e0) e2)
      e4))))) (.add (.mul (.mul e1 (.mul (.neg e0) e2)) (.neg e4)) (.mul (.mul e1 (.mul (.neg e0)
      e2)) (.neg e4)))) rfl))

/-- All levels of the sawtooth solution have every even period. -/
theorem sawtoothWave_periodic (ρ : FiniteRatio) (m n : Nat) :
    Periodic rationalRing (m.add m) (sawtoothWave ρ n) :=
  fun j => mul_congr (equivalent_refl _) (sawtooth_periodic m j)

variable {ρ : FiniteRatio}

/-- For `ρ ≥ 1` the amplitude is nonnegative and grows from `n` to `n + 1` by at least one and by at
least `(4 ρ - 3)^n`. -/
theorem amplitude_growth (hρ : Le one ρ) (n : Nat) :
    And (Le zero (amplitude ρ n))
      (And (Le ((amplitude ρ n).add one) (amplitude ρ n.succ))
        (Le ((amplitude ρ n).add (pow (((((one.add one).add one).add one).mul ρ).sub
            ((one.add one).add one)) n)) (amplitude ρ n.succ))) :=
  let γ := amplitude ρ
  let q := (((((one.add one).add one).add one).mul ρ).sub ((one.add one).add one))
  have hq : Le one q := le_of_certificate (add_le_add hρ (add_le_add hρ (add_le_add hρ hρ))) (prove
      rationalRing rationalRingLaws (.cons ρ (Variables.nil rationalRing)) (.add .one (.add e0
      (.add e0 (.add e0 e0)))) (.add (.sub (.mul (.add (.add (.add .one .one) .one) .one) e0)
      (.add (.add .one .one) .one)) (.add .one (.add .one (.add .one .one)))) rfl)
  have hq0 : Le zero q := le_trans FiniteRatio.zero_le_one hq
  have hr : Le zero (q.sub one) := FiniteRatio.sub_nonneg_iff.mpr hq
  Nat.rec (motive := fun n => And (Le zero (γ n))
      (And (Le ((γ n).add one) (γ n.succ)) (Le ((γ n).add (pow q n)) (γ n.succ))))
    (And.intro (le_refl zero) (And.intro (le_of_equivalent (prove rationalRing rationalRingLaws
        (Variables.nil rationalRing) (.add .zero .one) .one rfl))
      (le_of_equivalent (prove rationalRing rationalRingLaws (Variables.nil rationalRing)
          (.add .zero .one) .one rfl))))
    (fun n ih =>
      let a := γ n
      let b := γ n.succ
      have up : Le zero (b.sub a) := le_of_certificate (add_le_add ih.right.left
          FiniteRatio.zero_le_one) (prove rationalRing rationalRingLaws (.cons b (.cons a
          (Variables.nil rationalRing))) (.add .zero (.add e0 .one)) (.add (.sub e0 e1)
          (.add (.add e1 .one) .zero)) rfl)
      And.intro ((le_of_certificate (add_le_add ih.left (add_le_add ih.right.left
          FiniteRatio.zero_le_one)) (prove rationalRing rationalRingLaws (.cons a (.cons b
          (Variables.nil rationalRing))) (.add .zero (.add e0 (.add e1 .one))) (.add e1 (.add .zero
          (.add (.add e0 .one) .zero))) rfl)))
        (And.intro
          (le_of_certificate (add_le_add ih.right.left (add_le_add (mul_nonneg hr up) (mul_nonneg hr
              ih.left))) (prove rationalRing rationalRingLaws (.cons b (.cons ρ (.cons a
              (Variables.nil rationalRing)))) (.add (.add e0 .one) (.add e0
              (.add (.mul (.sub (.sub (.mul (.add (.add (.add .one .one) .one) .one) e1)
              (.add (.add .one .one) .one)) .one) (.sub e0 e2))
              (.mul (.sub (.sub (.mul (.add (.add (.add .one .one) .one) .one) e1) (.add (.add .one
              .one) .one)) .one) e2)))) (.add (.sub (.mul (.sub (.mul (.add (.add (.add .one .one)
              .one) .one) e1) (.add .one .one)) e0) e2) (.add (.add e2 .one) (.add .zero .zero)))
              rfl))
          (le_of_certificate (add_le_add (mul_le_mul_of_nonneg_left hq0 ih.right.right) (mul_nonneg
              hr ih.left)) (prove rationalRing rationalRingLaws (.cons b (.cons (pow q n) (.cons ρ
              (.cons a (Variables.nil rationalRing))))) (.add (.add e0 (.mul e1
              (.sub (.mul (.add (.add (.add .one .one) .one) .one) e2) (.add (.add .one .one)
              .one)))) (.add (.mul (.sub (.mul (.add (.add (.add .one .one) .one) .one) e2)
              (.add (.add .one .one) .one)) e0) (.mul (.sub (.sub (.mul (.add (.add (.add .one .one)
              .one) .one) e2) (.add (.add .one .one) .one)) .one) e3)))
              (.add (.sub (.mul (.sub (.mul (.add (.add (.add .one .one) .one) .one) e2) (.add .one
              .one)) e0) e3) (.add (.mul (.sub (.mul (.add (.add (.add .one .one) .one) .one) e2)
              (.add (.add .one .one) .one)) (.add e3 e1)) .zero)) rfl)))) n

/-- For `ρ ≥ 1` the amplitude at the time `n` is at least `n`. -/
theorem le_amplitude (hρ : Le one ρ) (n : Nat) : Le (ofNat n) (amplitude ρ n) :=
  Nat.rec (motive := fun n => Le (ofNat n) (amplitude ρ n)) (le_refl zero)
    (fun n ih => le_of_certificate (add_le_add (le_of_equivalent (ofNat_succ n)) (add_le_add ih
        (amplitude_growth hρ n).right.left)) (prove rationalRing rationalRingLaws (.cons (ofNat
        n.succ) (.cons (ofNat n) (.cons (amplitude ρ n) (.cons (amplitude ρ n.succ) (Variables.nil
        rationalRing))))) (.add e0 (.add (.add e1 .one) (.add e2 e3))) (.add e3 (.add e0 (.add e1
        (.add e2 .one)))) rfl)) n

/-- The absolute value of the sawtooth solution is the amplitude. -/
theorem abs_sawtoothWave (hρ : Le one ρ) (n : Nat) (j : Int) :
    Equivalent (sawtoothWave ρ n j).abs (amplitude ρ n) :=
  let a := amplitude ρ n
  have outer := FiniteRatio.abs_mul ((alternating n).mul a) (sawtooth j)
  have inner := FiniteRatio.abs_mul (alternating n) a
  equivalent_trans outer (equivalent_trans
    (mul_congr (equivalent_trans inner (mul_congr (abs_alternating n)
      (FiniteRatio.abs_of_nonneg (amplitude_growth hρ n).left))) (abs_sawtooth j))
    (prove rationalRing rationalRingLaws (.cons a (Variables.nil rationalRing)) (.mul (.mul .one e0)
        .one) e0 rfl))

/-- **Growth of the sawtooth.** Let the square `ρ` of the step ratio be at least one. The sawtooth
solution has the initial values zero, absolute value one at time one, and at every place an absolute
value of at least `n` at the time `n` and at least `(4 ρ - 3)^n` at the time `n + 1`. For `ρ > 1`
this growth is exponential. -/
theorem sawtoothWave_growth (hρ : Le one ρ) :
    And (∀ n j, RatioStep rationalRing ρ (sawtoothWave ρ) n j)
      (And (And (∀ j, Equivalent (sawtoothWave ρ Nat.zero j) zero)
          (∀ j, Equivalent (sawtoothWave ρ Nat.one j).abs one))
        (∀ n j, And (Le (ofNat n) (sawtoothWave ρ n j).abs)
          (Le (pow (((((one.add one).add one).add one).mul ρ).sub ((one.add one).add one)) n)
              (sawtoothWave ρ n.succ j).abs))) :=
  And.intro (sawtoothWave_step ρ) (And.intro
    (And.intro (fun j => prove rationalRing rationalRingLaws (.cons (sawtooth j) (Variables.nil
        rationalRing)) (.mul (.mul .one .zero) e0) .zero rfl) (abs_sawtoothWave hρ Nat.one))
    (fun n j => And.intro
      (le_trans (le_amplitude hρ n) (ge_of_equivalent (abs_sawtoothWave hρ n j)))
      (le_trans (le_of_certificate (add_le_add (amplitude_growth hρ n).right.right (amplitude_growth
          hρ n).left) (prove rationalRing rationalRingLaws (.cons
          (pow (((((one.add one).add one).add one).mul ρ).sub ((one.add one).add one)) n) (.cons
          (amplitude ρ n.succ) (.cons (amplitude ρ n) (Variables.nil rationalRing)))) (.add e0
          (.add e1 e2)) (.add e1 (.add (.add e2 e0) .zero)) rfl))
        (ge_of_equivalent (abs_sawtoothWave hρ n.succ j)))))

/-- **Linear growth for equal steps.** For `ρ = 1` the sawtooth solution has the absolute value `n`
at the time `n`. -/
theorem abs_sawtoothWave_one (n : Nat) (j : Int) :
    Equivalent (sawtoothWave one n j).abs (ofNat n) :=
  let γ := amplitude one
  have both : And (Equivalent (γ n) (ofNat n)) (Equivalent (γ n.succ) (ofNat n.succ)) :=
    Nat.rec (motive := fun n => And (Equivalent (γ n) (ofNat n)) (Equivalent (γ n.succ)
        (ofNat n.succ))) (And.intro (equivalent_refl _) (equivalent_refl _))
      (fun n ih => And.intro ih.right
        (eqv_of_certificate (add_congr ih.right (add_congr ih.right (add_congr (equivalent_symm
            ih.left) (add_congr (ofNat_succ n) (equivalent_symm (ofNat_succ n.succ)))))) (prove
            rationalRing rationalRingLaws (.cons (γ n.succ) (.cons (γ n) (.cons (ofNat n.succ)
            (.cons (ofNat n) (.cons (ofNat n.succ.succ) (Variables.nil rationalRing))))))
            (.add (.sub (.mul (.sub (.mul (.add (.add (.add .one .one) .one) .one) .one) (.add .one
            .one)) e0) e1) (.add e2 (.add e2 (.add e1 (.add (.add e3 .one) e4))))) (.add e4 (.add e0
            (.add e0 (.add e3 (.add e2 (.add e2 .one)))))) rfl))) n
  equivalent_trans (abs_sawtoothWave (le_refl one) n j) both.left

/-! ### One constant for all times -/

/-- The sizes of the levels of the sawtooth solution are at least `n + 1` times the number of places
of a period. -/
theorem le_levelSize_sawtooth (hρ : Le one ρ) (N n : Nat) :
    Le ((ofNat n.succ).mul (ofNat N)) (levelSize ρ (sawtoothWave ρ) N n) :=
  let g := fun (n : Nat) => (alternating n).mul (amplitude ρ n)
  let a := amplitude ρ n
  let b := amplitude ρ n.succ
  let t := alternating n
  have ha : Le zero a := (amplitude_growth hρ n).left
  have hb : Le (ofNat n.succ) b := le_amplitude hρ n.succ
  have hn : Le one (ofNat n.succ) := ofNat_le (Nat.succ_le_succ (Nat.zero_le n))
  have h1 : Le one b := le_trans hn hb
  have big : Le (ofNat n.succ) (((g n.succ).sub (g n)).mul ((g n.succ).sub (g n))) :=
    le_trans (le_of_certificate (add_le_add hb (add_le_add (mul_le_mul_of_nonneg_left (le_trans
        FiniteRatio.zero_le_one h1) h1) (add_le_add (mul_nonneg (le_trans FiniteRatio.zero_le_one
        h1) ha) (add_le_add (mul_nonneg (le_trans FiniteRatio.zero_le_one h1) ha) (mul_nonneg ha
        ha))))) (prove rationalRing rationalRingLaws (.cons (ofNat n.succ) (.cons b (.cons a
        (Variables.nil rationalRing)))) (.add e0 (.add e1 (.add (.mul e1 e1) (.add (.mul e1 e2)
        (.add (.mul e1 e2) (.mul e2 e2)))))) (.add (.mul (.add e1 e2) (.add e1 e2)) (.add e0
        (.add (.mul e1 .one) (.add .zero (.add .zero .zero))))) rfl))
      (le_of_equivalent (eqv_of_certificate (mul_congr (equivalent_symm (alternating_square n))
          (equivalent_refl ((b.add a).mul (b.add a)))) (prove rationalRing rationalRingLaws (.cons b
          (.cons a (.cons t (Variables.nil rationalRing)))) (.add (.mul (.add e0 e1) (.add e0 e1))
          (.mul (.mul e2 e2) (.mul (.add e0 e1) (.add e0 e1)))) (.add (.mul (.sub (.mul (.neg e2)
          e0) (.mul e2 e1)) (.sub (.mul (.neg e2) e0) (.mul e2 e1))) (.mul .one (.mul (.add e0 e1)
          (.add e0 e1)))) rfl)))
  have sum : Le ((ofNat n.succ).mul (ofNat N)) (timePart (sawtoothWave ρ) N n) :=
    le_congr (equivalent_trans (gridSum_mul (ofNat n.succ) (fun _ => one) N)
        (mul_congr (equivalent_refl _) (equivalent_trans (sum_const one N)
          (rationalRingLaws.mul_one _)))) (equivalent_refl _)
      (gridSum_le (fun j => le_trans (le_of_equivalent (rationalRingLaws.mul_one _))
        (le_trans big (ge_of_equivalent (sawtooth_time g n j)))) N)
  (le_of_certificate (add_le_add sum (mul_nonneg (le_trans FiniteRatio.zero_le_one hρ)
      (placePart_nonneg (sawtoothWave ρ) N n))) (prove rationalRing rationalRingLaws (.cons (ofNat
      n.succ) (.cons (ofNat N) (.cons (timePart (sawtoothWave ρ) N n) (.cons ρ (.cons (placePart
      (sawtoothWave ρ) N n) (Variables.nil rationalRing)))))) (.add (.mul e0 e1) (.add e2 (.mul e3
      e4))) (.add (.add e2 (.mul e3 e4)) (.add (.mul e0 e1) .zero)) rfl))

/-- **One constant for all times exists exactly for a step ratio below one.** Let `ρ ≥ 0` be the
square of the step ratio, and let the period `2 m` be positive. There is a constant `C` such that
for all solutions of this period and all times the size of the levels is at most `C` times the
initial size if and only if `ρ < 1`. For `ρ = 1` the energy is still conserved, but it no longer
bounds the differences in time: the sawtooth grows linearly. The bound of `wave_bound_uniform`
remains, and with it the convergence for equal steps. -/
theorem levelSize_bounded_iff (hρ : Le zero ρ) {m : Nat} (hm : Nat.lt Nat.zero m) :
    Iff (Exists (fun C : FiniteRatio => ∀ u : Nat → Int → FiniteRatio,
        (∀ n j, RatioStep rationalRing ρ u n j) →
        Periodic rationalRing (m.add m) (u Nat.zero) →
        Periodic rationalRing (m.add m) (u Nat.one) →
        ∀ n, Le (levelSize ρ u (m.add m) n) (C.mul (levelSize ρ u (m.add m) Nat.zero))))
      (Lt ρ one) :=
  Iff.intro
    (fun e => e.elim (fun (C : FiniteRatio) h => FiniteRatio.lt_iff_not_le.mpr (fun hρ' =>
      let N := m.add m
      let K := (C.mul (levelSize ρ (sawtoothWave ρ) N Nat.zero))
      let n := (wholePart K).succ
      have hN : Le one (ofNat N) :=
        ofNat_le (Nat.lt_of_lt_of_le hm (Nat.le_add_left m m))
      have bound := le_trans (le_levelSize_sawtooth hρ' N n)
        (h (sawtoothWave ρ) (sawtoothWave_step ρ) (sawtoothWave_periodic ρ m Nat.zero)
          (sawtoothWave_periodic ρ m Nat.one) n)
      FiniteRatio.lt_iff_not_le.mp FiniteRatio.zero_lt_one
        (le_of_certificate (add_le_add (le_wholePart_succ K) (add_le_add bound (add_le_add
            (mul_le_mul_of_nonneg_left (ofNat_nonneg n.succ) hN) (ge_of_equivalent (ofNat_succ
            n))))) (prove rationalRing rationalRingLaws (.cons (ofNat n) (.cons K (.cons (ofNat
            n.succ) (.cons (ofNat N) (Variables.nil rationalRing))))) (.add .one (.add e0 (.add e1
            (.add (.mul e2 e3) e2)))) (.add .zero (.add e1 (.add (.mul e2 e3) (.add (.mul e2 .one)
            (.add e0 .one))))) rfl)))))
    (fun l =>
      let c := (one.sub ρ)
      have hc : Lt zero c := FiniteRatio.sub_pos_iff.mpr l
      Exists.intro (c).inv (fun u h p₀ p₁ n =>
        let X := levelSize ρ u (m.add m)
        FiniteRatio.le_of_mul_le_mul_left hc
          (le_trans (levelSize_stable hρ h p₀ p₁ Nat.zero n)
            (le_of_equivalent (eqv_of_certificate (mul_congr (equivalent_symm
                (FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos hc))) (equivalent_refl
                (X Nat.zero))) (prove rationalRing rationalRingLaws (.cons (X Nat.zero) (.cons c
                (.cons c.inv (Variables.nil rationalRing)))) (.add e0 (.mul (.mul e1 e2) e0))
                (.add (.mul e1 (.mul e2 e0)) (.mul .one e0)) rfl))))))

end Omega.GridScheme
