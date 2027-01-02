/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.BigOperators.RangeBilinear
public import OmegaMath.Calculus.GridScheme.Bounds
public import OmegaMath.Calculus.GridScheme.Wave.Energy

/-!
Omega original.

The discrete energy of the wave scheme on a periodic grid bounds the solution from above and from
below. Let `V` be the sum of the squares of the differences in time and `W` the sum of the squares
of the gradients of the mean of two neighbouring levels. Then `(1 - ρ) V + ρ W ≤ E ≤ V + ρ W`, where
`ρ` is the square of the ratio of the steps. For `ρ < 1` the differences therefore stay bounded for
all times by the initial ones, and the solution grows at most linearly in time.
-/

noncomputable section

@[expose] public section

namespace Omega.GridScheme

open Omega.Polynomial (Expr Variables prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one ofNat)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans add_congr mul_congr)
open FiniteRatio (le_refl le_trans le_congr add_le_add le_of_equivalent ge_of_equivalent)
open FiniteRatio (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)

/-! ### Sums over a period -/

/-- The sum of a rational function over the places `0, 1, ..., N - 1`. -/
def gridSum (f : Int → FiniteRatio) (N : Nat) : FiniteRatio := placeSum rationalRing f N

/-- Sums of two functions add up. -/
theorem gridSum_add (f g : Int → FiniteRatio) (N : Nat) :
    Equivalent (gridSum (fun j => (f j).add (g j)) N) ((gridSum f N).add (gridSum g N)) :=
  RangeRing.sum_add rationalRing rationalRingLaws _ _ N

/-- A factor moves out of a sum. -/
theorem gridSum_mul (c : FiniteRatio) (f : Int → FiniteRatio) (N : Nat) :
    Equivalent (gridSum (fun j => c.mul (f j)) N) (c.mul (gridSum f N)) :=
  RangeBilinear.sum_mul_left rationalRing rationalRingLaws c _ N

/-- Sums keep bounds. -/
theorem gridSum_le {f g : Int → FiniteRatio} (h : ∀ j, Le (f j) (g j)) (N : Nat) :
    Le (gridSum f N) (gridSum g N) :=
  sum_le_sum (fun j _ => h (Int.ofNat j))

/-- Sums of nonnegative terms are nonnegative. -/
theorem gridSum_nonneg {f : Int → FiniteRatio} (h : ∀ j, Le zero (f j)) (N : Nat) :
    Le zero (gridSum f N) :=
  sum_nonneg (fun j _ => h (Int.ofNat j))

/-- The sum of a function with the period `N` does not change when the places are shifted. -/
theorem gridSum_shift {f : Int → FiniteRatio} {N : Nat}
    (p : Equivalent (f (Int.ofNat N)) (f Int.zero)) :
    Equivalent (gridSum (fun j => f (j.add Int.one)) N) (gridSum f N) :=
  eqv_of_certificate (add_congr (placeSum_shift rationalRingLaws f N) p) (prove rationalRing
      rationalRingLaws (.cons (gridSum (fun j => f ((j.add Int.one))) N) (.cons (gridSum f N) (.cons
      (f (Int.ofNat N)) (.cons (f (Int.zero)) (Variables.nil rationalRing))))) (.add e0
      (.add (.add e1 e2) e3)) (.add e1 (.add (.add e0 e3) e2)) rfl)

/-! ### The two parts of the energy -/

variable {ρ : FiniteRatio} {u : Nat → Int → FiniteRatio} {N : Nat}

/-- The difference `u(n + 1, j) - u(n, j)` in time. -/
def timeDifference (u : Nat → Int → FiniteRatio) (n : Nat) (j : Int) : FiniteRatio :=
  ((u n.succ j).sub (u n j))

/-- The difference in place of the mean of the levels `n` and `n + 1`. -/
def meanGradient (u : Nat → Int → FiniteRatio) (n : Nat) (j : Int) : FiniteRatio :=
  ((((u n.succ (j.add Int.one)).sub (u n.succ j)).add ((u n (j.add Int.one)).sub (u n j))).mul
      oneHalf)

/-- The sum of the squares of the differences in time over a period. -/
def timePart (u : Nat → Int → FiniteRatio) (N n : Nat) : FiniteRatio :=
  gridSum (fun j => (timeDifference u n j).mul (timeDifference u n j)) N

/-- The sum of the squares of the gradients of the mean of two levels over a period. -/
def placePart (u : Nat → Int → FiniteRatio) (N n : Nat) : FiniteRatio :=
  gridSum (fun j => (meanGradient u n j).mul (meanGradient u n j)) N

/-- The size `V + ρ W` of the levels `n` and `n + 1`. It is a sum of squares for `ρ ≥ 0`. -/
def levelSize (ρ : FiniteRatio) (u : Nat → Int → FiniteRatio) (N n : Nat) : FiniteRatio :=
  ((timePart u N n).add (ρ.mul (placePart u N n)))

/-- The sum of the squares of the differences in time is nonnegative. -/
theorem timePart_nonneg (u : Nat → Int → FiniteRatio) (N n : Nat) : Le zero (timePart u N n) :=
  gridSum_nonneg (fun _ => square_nonneg _) N

/-- The sum of the squares of the gradients is nonnegative. -/
theorem placePart_nonneg (u : Nat → Int → FiniteRatio) (N n : Nat) : Le zero (placePart u N n) :=
  gridSum_nonneg (fun _ => square_nonneg _) N

/-- The energy at a place is the sum of the two squares minus `ρ` times the square of half the
mixed difference. -/
theorem energyDensity_eq (ρ : FiniteRatio) (u : Nat → Int → FiniteRatio) (n : Nat) (j : Int) :
    let m := (((timeDifference u n (j.add Int.one)).sub (timeDifference u n j)).mul oneHalf)
    Equivalent (energyDensity rationalRing ρ u n j)
      ((((timeDifference u n j).mul (timeDifference u n j)).add (ρ.mul ((meanGradient u n j).mul
          (meanGradient u n j)))).sub (ρ.mul (m.mul m))) :=
  let a := u n j
  let b := u n.succ j
  let a' := u n (j.add Int.one)
  let b' := u n.succ (j.add Int.one)
  let q := (ρ.mul ((b'.sub b).mul (a'.sub a)))
  have quarters : Equivalent ((oneHalf.add oneHalf).mul (oneHalf.add oneHalf)) (one.mul one) :=
    mul_congr oneHalf_add oneHalf_add
  (eqv_of_certificate (mul_congr (equivalent_symm quarters) (equivalent_refl q)) (prove rationalRing
      rationalRingLaws (.cons b (.cons a (.cons ρ (.cons b' (.cons a' (.cons oneHalf (Variables.nil
      rationalRing))))))) (.add (.add (.mul (.sub e0 e1) (.sub e0 e1)) (.mul e2 (.mul (.sub e3 e0)
      (.sub e4 e1)))) (.mul (.mul (.add e5 e5) (.add e5 e5)) (.mul e2 (.mul (.sub e3 e0) (.sub e4
      e1))))) (.add (.sub (.add (.mul (.sub e0 e1) (.sub e0 e1)) (.mul e2
      (.mul (.mul (.add (.sub e3 e0) (.sub e4 e1)) e5) (.mul (.add (.sub e3 e0) (.sub e4 e1)) e5))))
      (.mul e2 (.mul (.mul (.sub (.sub e3 e4) (.sub e0 e1)) e5) (.mul (.sub (.sub e3 e4) (.sub e0
      e1)) e5)))) (.mul (.mul .one .one) (.mul e2 (.mul (.sub e3 e0) (.sub e4 e1))))) rfl))

/-- **The energy from above.** For `ρ ≥ 0` the energy is at most `V + ρ W`. -/
theorem energy_le (hρ : Le zero ρ) (u : Nat → Int → FiniteRatio) (N n : Nat) :
    Le (energy rationalRing ρ u N n) (levelSize ρ u N n) :=
  let d := timeDifference u n
  let m := meanGradient u n
  le_trans (gridSum_le (g := fun j => (((d j).mul (d j)).add (ρ.mul ((m j).mul (m j))))) (fun j =>
      let k := (((d (j.add Int.one)).sub (d j)).mul oneHalf)
      (le_of_certificate (add_le_add (le_of_equivalent (energyDensity_eq ρ u n j)) (mul_nonneg hρ
          (square_nonneg k))) (prove rationalRing rationalRingLaws (.cons (energyDensity
          rationalRing ρ u n j) (.cons (d j) (.cons ρ (.cons (m j) (.cons k (Variables.nil
          rationalRing)))))) (.add e0 (.add (.sub (.add (.mul e1 e1) (.mul e2 (.mul e3 e3)))
          (.mul e2 (.mul e4 e4))) (.mul e2 (.mul e4 e4)))) (.add (.add (.mul e1 e1) (.mul e2
          (.mul e3 e3))) (.add e0 .zero)) rfl))) N)
    (le_of_equivalent (equivalent_trans (gridSum_add _ _ N)
      (add_congr (equivalent_refl _) (gridSum_mul ρ _ N))))

/-- **The energy from below.** On a grid of period `N` and for `ρ ≥ 0` the energy is at least
`(1 - ρ) V + ρ W`. -/
theorem le_energy (hρ : Le zero ρ) (p : ∀ n, Periodic rationalRing N (u n)) (n : Nat) :
    Le (((one.sub ρ).mul (timePart u N n)).add (ρ.mul (placePart u N n))) (energy rationalRing ρ u N
        n) :=
  let d := timeDifference u n
  let m := meanGradient u n
  let D := energyDensity rationalRing ρ u n
  let s := fun (j : Int) => ((d j).mul (d j))
  let c := (ρ.mul oneHalf)
  have ends : Equivalent (d (Int.ofNat N)) (d Int.zero) :=
    have here (n : Nat) : Equivalent (u n (Int.ofNat N)) (u n Int.zero) :=
      equivalent_trans (same_place rationalRingLaws (u n) (prove intRing intRingLaws (.cons
          (Int.ofNat N) (Variables.nil intRing)) e0 (.add .zero e0) rfl))
        (p n Int.zero)
    rationalRingLaws.sub_congr (here n.succ) (here n)
  have shift : Equivalent (gridSum (fun j => s (j.add Int.one)) N) (timePart u N n) :=
    gridSum_shift (f := s) (mul_congr ends ends)
  have point (j : Int) : Le (((d j).mul (d j)).add (ρ.mul ((m j).mul (m j)))) ((D j).add (c.mul
      ((s (j.add Int.one)).add (s j)))) :=
    let x := d (j.add Int.one)
    let y := d j
    have half := oneHalf_add
    (le_of_certificate (add_le_add (ge_of_equivalent (energyDensity_eq ρ u n j)) (add_le_add
        (mul_nonneg hρ (square_nonneg ((x.add y).mul oneHalf))) (le_of_equivalent (mul_congr half
        (equivalent_refl (c.mul ((x.mul x).add (y.mul y)))))))) (prove rationalRing rationalRingLaws
        (.cons y (.cons ρ (.cons (m j) (.cons (D j) (.cons x (.cons oneHalf (Variables.nil
        rationalRing))))))) (.add (.add (.mul e0 e0) (.mul e1 (.mul e2 e2))) (.add e3 (.add (.mul e1
        (.mul (.mul (.add e4 e0) e5) (.mul (.add e4 e0) e5))) (.mul .one (.mul (.mul e1 e5)
        (.add (.mul e4 e4) (.mul e0 e0))))))) (.add (.add e3 (.mul (.mul e1 e5) (.add (.mul e4 e4)
        (.mul e0 e0)))) (.add (.sub (.add (.mul e0 e0) (.mul e1 (.mul e2 e2))) (.mul e1
        (.mul (.mul (.sub e4 e0) e5) (.mul (.sub e4 e0) e5)))) (.add .zero (.mul (.add e5 e5)
        (.mul (.mul e1 e5) (.add (.mul e4 e4) (.mul e0 e0))))))) rfl))
  have total := gridSum_le point N
  have left : Equivalent (gridSum (fun j => (((d j).mul (d j)).add (ρ.mul ((m j).mul (m j))))) N)
      ((timePart u N n).add (ρ.mul (placePart u N n))) :=
    equivalent_trans (gridSum_add _ _ N) (add_congr (equivalent_refl _) (gridSum_mul ρ _ N))
  have right : Equivalent (gridSum (fun j => ((D j).add (c.mul ((s (j.add Int.one)).add (s j))))) N)
      ((energy rationalRing ρ u N n).add (c.mul ((timePart u N n).add (timePart u N n)))) :=
    equivalent_trans (gridSum_add _ _ N) (add_congr (equivalent_refl _)
      (equivalent_trans (gridSum_mul c _ N) (mul_congr (equivalent_refl c)
        (equivalent_trans (gridSum_add _ _ N) (add_congr shift (equivalent_refl _))))))
  let V := timePart u N n
  let W := placePart u N n
  let E := energy rationalRing ρ u N n
  (le_of_certificate (add_le_add (le_congr left right total) (le_of_equivalent (mul_congr
      oneHalf_add (equivalent_refl (ρ.mul V))))) (prove rationalRing rationalRingLaws (.cons ρ
      (.cons V (.cons W (.cons E (.cons oneHalf (Variables.nil rationalRing))))))
      (.add (.add (.mul (.sub .one e0) e1) (.mul e0 e2)) (.add (.add e3 (.mul (.mul e0 e4) (.add e1
      e1))) (.mul .one (.mul e0 e1)))) (.add e3 (.add (.add e1 (.mul e0 e2)) (.mul (.add e4 e4)
      (.mul e0 e1)))) rfl))

/-- On a periodic grid and for `ρ ≥ 0` the energy lies between `1 - ρ` times the size of the levels
and the size. -/
theorem levelSize_le_energy (hρ : Le zero ρ) (p : ∀ n, Periodic rationalRing N (u n)) (n : Nat) :
    Le ((one.sub ρ).mul (levelSize ρ u N n)) (energy rationalRing ρ u N n) :=
  let V := timePart u N n
  let W := placePart u N n
  (le_of_certificate (add_le_add (le_energy hρ p n) (mul_nonneg (mul_nonneg hρ hρ) (placePart_nonneg
      u N n))) (prove rationalRing rationalRingLaws (.cons ρ (.cons V (.cons W (.cons (energy
      rationalRing ρ u N n) (Variables.nil rationalRing))))) (.add (.mul (.sub .one e0) (.add e1
      (.mul e0 e2))) (.add e3 (.mul (.mul e0 e0) e2))) (.add e3 (.add (.add (.mul (.sub .one e0) e1)
      (.mul e0 e2)) .zero)) rfl))

/-! ### Bounds for all times -/

section Solution

variable (hρ : Le zero ρ) (h : ∀ n j, RatioStep rationalRing ρ u n j)
  (p₀ : Periodic rationalRing N (u Nat.zero)) (p₁ : Periodic rationalRing N (u Nat.one))
include hρ h p₀ p₁

/-- **The sizes at two times.** For a solution on a periodic grid the sizes of the levels at any two
times `m` and `n` satisfy `(1 - ρ) size(n) ≤ size(m)`. For `ρ < 1` they are comparable at all times,
and for `ρ ≥ 1` this says nothing. -/
theorem levelSize_stable (m n : Nat) :
    Le ((one.sub ρ).mul (levelSize ρ u N n)) (levelSize ρ u N m) :=
  le_trans (levelSize_le_energy hρ (periodic_levels rationalRingLaws h p₀ p₁) n)
    (le_trans (le_of_equivalent (equivalent_trans (energy_conserved rationalRingLaws h p₀ p₁ n)
      (equivalent_symm (energy_conserved rationalRingLaws h p₀ p₁ m)))) (energy_le hρ u N m))

/-- The initial energy bounds both parts at all times: `(1 - ρ) V(n) + ρ W(n) ≤ E(0)`. -/
theorem parts_le_energy (n : Nat) :
    Le (((one.sub ρ).mul (timePart u N n)).add (ρ.mul (placePart u N n)))
      (energy rationalRing ρ u N Nat.zero) :=
  le_trans (le_energy hρ (periodic_levels rationalRingLaws h p₀ p₁) n)
    (le_of_equivalent (energy_conserved rationalRingLaws h p₀ p₁ n))

/-- **The energy bounds the solution.** For `ρ ≤ 1` the sum over a period of
`(u(n, j) - u(0, j))²`, multiplied by `1 - ρ`, is at most `n²` times the initial energy. -/
theorem displacement_le (hρ' : Le ρ one) (n : Nat) :
    Le ((one.sub ρ).mul (gridSum (fun j => (((u n j).sub (u Nat.zero j)).mul ((u n j).sub
        (u Nat.zero j)))) N))
      (((ofNat n).mul (ofNat n)).mul (energy rationalRing ρ u N Nat.zero)) :=
  let E := energy rationalRing ρ u N Nat.zero
  let x := fun (n : Nat) (j : Int) => ((u n j).sub (u Nat.zero j))
  let X := fun (n : Nat) => gridSum (fun j => ((x n j).mul (x n j))) N
  let V := timePart u N
  let c := (one.sub ρ)
  have hc : Le zero c := FiniteRatio.sub_nonneg_iff.mpr hρ'
  have speed (n : Nat) : Le (c.mul (V n)) E :=
    le_of_certificate (add_le_add (parts_le_energy hρ h p₀ p₁ n) (mul_nonneg hρ (placePart_nonneg u
        N n))) (prove rationalRing rationalRingLaws (.cons c (.cons (V n) (.cons E (.cons ρ (.cons
        (placePart u N n) (Variables.nil rationalRing)))))) (.add (.mul e0 e1) (.add e2 (.mul e3
        e4))) (.add e2 (.add (.add (.mul e0 e1) (.mul e3 e4)) .zero)) rfl)
  have grow (n : Nat) : Le ((ofNat n).mul (X n.succ))
      ((((ofNat n).add one).mul (X n)).add ((((ofNat n).add one).mul (ofNat n)).mul (V n))) :=
    let k := ofNat n
    let a := (k.add one)
    have point (j : Int) : Le (k.mul ((x n.succ j).mul (x n.succ j)))
        ((a.mul ((x n j).mul (x n j))).add ((a.mul k).mul ((timeDifference u n j).mul
            (timeDifference u n j)))) :=
      let y := ((u n j).sub (u Nat.zero j))
      let d := ((u n.succ j).sub (u n j))
      (le_of_certificate (square_nonneg (y.sub (k.mul d))) (prove rationalRing rationalRingLaws
          (.cons k (.cons (u n.succ j) (.cons (u Nat.zero j) (.cons (u n j) (Variables.nil
          rationalRing))))) (.add (.mul e0 (.mul (.sub e1 e2) (.sub e1 e2))) (.mul (.sub (.sub e3
          e2) (.mul e0 (.sub e1 e3))) (.sub (.sub e3 e2) (.mul e0 (.sub e1 e3)))))
          (.add (.add (.mul (.add e0 .one) (.mul (.sub e3 e2) (.sub e3 e2))) (.mul (.mul (.add e0
          .one) e0) (.mul (.sub e1 e3) (.sub e1 e3)))) .zero) rfl))
    le_congr (gridSum_mul k _ N) (equivalent_trans (gridSum_add _ _ N)
      (add_congr (gridSum_mul a _ N) (gridSum_mul (a.mul k) _ N))) (gridSum_le point N)
  Nat.rec (motive := fun n => Le (c.mul (X n)) (((ofNat n).mul (ofNat n)).mul E))
    (have null : Le (X Nat.zero) zero :=
      le_congr (equivalent_refl _) (equivalent_trans (gridSum_mul zero (fun _ => zero) N)
          (FiniteRatio.zero_mul _))
        (gridSum_le (g := fun _ => (zero.mul zero)) (fun j => le_of_equivalent
          (prove rationalRing rationalRingLaws (.cons (u Nat.zero j) (Variables.nil rationalRing))
              (.mul (.sub e0 e0) (.sub e0 e0)) (.mul .zero .zero) rfl)) N)
    (le_of_certificate (mul_le_mul_of_nonneg_left hc null) (prove rationalRing rationalRingLaws
        (.cons c (.cons (X Nat.zero) (.cons E (Variables.nil rationalRing)))) (.add (.mul e0 e1)
        (.mul e0 .zero)) (.add (.mul (.mul .zero .zero) e2) (.mul e0 e1)) rfl)))
    (fun n => Nat.casesOn (motive := fun n => Le (c.mul (X n)) (((ofNat n).mul (ofNat n)).mul E) →
        Le (c.mul (X n.succ)) (((ofNat n.succ).mul (ofNat n.succ)).mul E)) n
      (fun _ => le_trans (speed Nat.zero)
        (le_of_equivalent (prove rationalRing rationalRingLaws (.cons E (Variables.nil
            rationalRing)) e0 (.mul (.mul .one .one) e0) rfl)))
      (fun n ih =>
        let k := ofNat n.succ
        have hk : Le zero (k.add one) := add_nonneg (ofNat_nonneg _) FiniteRatio.zero_le_one
        have next : Equivalent (k.add one) (ofNat n.succ.succ) := equivalent_symm (ofNat_succ
            n.succ)
        le_trans (FiniteRatio.le_of_mul_le_mul_left (ofNat_succ_pos n)
          (le_of_certificate (add_le_add (mul_le_mul_of_nonneg_left hc (grow n.succ)) (add_le_add
              (mul_le_mul_of_nonneg_left hk ih) (mul_le_mul_of_nonneg_left (mul_nonneg hk
              (ofNat_nonneg n.succ)) (speed n.succ)))) (prove rationalRing rationalRingLaws (.cons k
              (.cons c (.cons (X n.succ.succ) (.cons (X n.succ) (.cons (V n.succ) (.cons E
              (Variables.nil rationalRing))))))) (.add (.mul e0 (.mul e1 e2)) (.add (.mul e1
              (.add (.mul (.add e0 .one) e3) (.mul (.mul (.add e0 .one) e0) e4)))
              (.add (.mul (.add e0 .one) (.mul (.mul e0 e0) e5)) (.mul (.mul (.add e0 .one) e0)
              e5)))) (.add (.mul e0 (.mul (.mul (.add e0 .one) (.add e0 .one)) e5)) (.add (.mul e1
              (.mul e0 e2)) (.add (.mul (.add e0 .one) (.mul e1 e3)) (.mul (.mul (.add e0 .one) e0)
              (.mul e1 e4))))) rfl)))
          (le_of_equivalent (mul_congr (mul_congr next next) (equivalent_refl E))))) n

end Solution

end Omega.GridScheme
