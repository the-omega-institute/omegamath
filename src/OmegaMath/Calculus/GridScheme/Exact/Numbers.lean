/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.GridScheme.Exact.Example
public import OmegaMath.Data.FiniteRatio.Comparison

/-!
Omega original.

Explicit numbers for the worked example up to the time one. The constant `C(1, L)` is the sum of a
series whose terms have rational quotients. Bounds for the quotients give `C(1, 12) ≤ 16` and
`C(1, 17) ≤ 32`. The scheme with the value cut off at zero and one has an error of at most `96 h²`
for every step `h > 0`, and the scheme itself has an error of at most `192 h²` for every step
`h ≤ 1/32`.
-/

noncomputable section

@[expose] public section

namespace Omega.GridScheme

open Omega.Polynomial (Variables prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one ofNat ofInt)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans add_congr mul_congr)
open FiniteRatio (le_refl le_trans le_congr add_le_add le_of_equivalent ge_of_equivalent)
open FiniteRatio (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)

variable {h t T L H H' γ : FiniteRatio} {k i : Nat}

/-- The product `(2 k + 1) (2 k + 2)`. -/
def quotientWeight (k : Nat) : FiniteRatio :=
  ((ofNat (Nat.one.succ.mul k).succ).mul (ofNat (Nat.one.succ.mul k).succ.succ))

/-- One step of the bound for the sum of the series from the front: the next term is at most `γ`
times the last one, and `1 + H' γ ≤ H`. -/
theorem growth_front (hL : Le zero L) (hγ : Le zero γ) (ht : Le zero t) (hT : Le t T)
    (bound : Le (L.mul (T.mul T)) (γ.mul (quotientWeight k))) (hH : Le zero H')
    (closing : Le (one.add (H'.mul γ)) H) :
    Le ((sum (growthTerm L i t) k.succ).add (H'.mul (growthTerm L i t k.succ)))
      ((sum (growthTerm L i t) k).add (H.mul (growthTerm L i t k))) :=
  let S := sum (growthTerm L i t) k
  let x := growthTerm L i t k
  let y := growthTerm L i t k.succ
  (le_of_certificate (add_le_add (mul_le_mul_of_nonneg_left hH (growthTerm_ratio hL hγ ht hT bound
      i)) (mul_le_mul_of_nonneg_right (growthTerm_nonneg hL ht i k) closing)) (prove rationalRing
      rationalRingLaws (.cons S (.cons x (.cons H' (.cons y (.cons γ (.cons H (Variables.nil
      rationalRing))))))) (.add (.add (.add e0 e1) (.mul e2 e3)) (.add (.mul e2 (.mul e4 e1))
      (.mul e5 e1))) (.add (.add e0 (.mul e5 e1)) (.add (.mul e2 e3) (.mul (.add .one (.mul e2 e4))
      e1))) rfl))

/-- If the quotients are at most `1/2` from the index `k` on, the partial sums with twice the last
term decrease. -/
theorem growth_tail (hL : Le zero L) (ht : Le zero t) (hT : Le t T)
    (bound : Le (L.mul (T.mul T)) (oneHalf.mul (quotientWeight k))) (d : Nat) :
    Le ((sum (growthTerm L i t) (k.add d)).add ((one.add one).mul (growthTerm L i t (k.add d))))
      ((sum (growthTerm L i t) k).add ((one.add one).mul (growthTerm L i t k))) :=
  have two : Le zero (one.add one) := ofNat_nonneg Nat.one.succ
  Nat.rec (motive := fun d => Le
      ((sum (growthTerm L i t) (k.add d)).add ((one.add one).mul (growthTerm L i t (k.add d))))
      ((sum (growthTerm L i t) k).add ((one.add one).mul (growthTerm L i t k)))) (le_refl _)
    (fun d ih =>
      have index : Nat.le (Nat.one.succ.mul k) (Nat.one.succ.mul (k.add d)) :=
        Nat.mul_le_mul_left Nat.one.succ (Nat.le_add_right k d)
      have larger : Le (quotientWeight k) (quotientWeight (k.add d)) :=
        FiniteRatio.mul_le_mul (ofNat_le (Nat.succ_le_succ index))
          (ofNat_le (Nat.succ_le_succ (Nat.succ_le_succ index))) (ofNat_nonneg _) (ofNat_nonneg _)
      le_trans (growth_front (k := k.add d) hL oneHalf_pos.left ht hT
        (le_trans bound (mul_le_mul_of_nonneg_left oneHalf_pos.left larger)) two
        (le_of_certificate (le_of_equivalent oneHalf_add) (prove rationalRing rationalRingLaws
            (.cons oneHalf (Variables.nil rationalRing)) (.add (.add .one (.mul (.add .one .one)
            e0)) .one) (.add (.add .one .one) (.add e0 e0)) rfl))) ih) d

/-- The start of the series: for `0 ≤ t ≤ 1` the first term is at most one. -/
theorem growth_start (ht : Le zero t) (h₁ : Le t one) (hH : Le zero H) (i : Nat) :
    Le ((sum (growthTerm L i t) Nat.zero).add (H.mul (growthTerm L i t Nat.zero))) H :=
  have small : Le (dividedPower t i) one :=
    Nat.rec (motive := fun i => Le (dividedPower t i) one) (le_refl one) (fun i ih =>
      let y := dividedPower t i.succ
      have hy : Le zero y := dividedPower_nonneg ht i.succ
      have hi : Le zero (ofNat i) := ofNat_nonneg i
      le_trans
        ((le_of_certificate (add_le_add (le_of_equivalent (equivalent_trans (equivalent_symm
            (mul_congr (ofNat_succ i) (equivalent_refl y))) (dividedPower_succ t i))) (mul_nonneg hi
            hy)) (prove rationalRing rationalRingLaws (.cons y (.cons t (.cons (dividedPower t i)
            (.cons (ofNat i) (Variables.nil rationalRing))))) (.add e0 (.add (.mul e1 e2) (.mul e3
            e0))) (.add (.mul e1 e2) (.add (.mul (.add e3 .one) e0) .zero)) rfl)))
        (le_trans (FiniteRatio.mul_le_mul h₁ ih (dividedPower_nonneg ht i) FiniteRatio.zero_le_one)
          (le_of_equivalent (prove rationalRing rationalRingLaws (Variables.nil rationalRing)
              (.mul .one .one) .one rfl)))) i
  (le_of_certificate (mul_le_mul_of_nonneg_left hH small) (prove rationalRing rationalRingLaws
      (.cons H (.cons (dividedPower t i) (Variables.nil rationalRing))) (.add (.add .zero (.mul e0
      (.mul .one e1))) (.mul e0 .one)) (.add e0 (.mul e0 e1)) rfl))

/-- The fraction `p / (q + 1)`. -/
def fraction (p q : Nat) : FiniteRatio := ⟨Int.ofNat p, q⟩

/-- For `L = 12` and `0 ≤ t ≤ 1` the sums of the series are at most `16`. -/
theorem growth_twelve (i M : Nat) (hM : Nat.le 6 M) (ht : Le zero t) (h₁ : Le t one) :
    Le ((sum (growthTerm (((((((((((one.add one).add one).add one).add one).add one).add one).add
        one).add one).add one).add one).add one) i t) M).add ((one.add one).mul (growthTerm
        (((((((((((one.add one).add one).add one).add one).add one).add one).add one).add one).add
        one).add one).add one) i t M))) (ofNat 16) :=
  have hL : Le zero (((((((((((one.add one).add one).add one).add one).add one).add one).add
      one).add one).add one).add one).add one) := FiniteRatio.ble_iff.mp rfl
  have step {H H' γ : FiniteRatio} (k : Nat) (x : Eq (FiniteRatio.ble zero γ) Bool.true)
      (y : Eq (FiniteRatio.ble ((((((((((((one.add one).add one).add one).add one).add one).add
          one).add one).add one).add one).add one).add one).mul (one.mul one)) (γ.mul
          (quotientWeight k))) Bool.true)
      (z : Eq (FiniteRatio.ble zero H') Bool.true)
      (w : Eq (FiniteRatio.ble (one.add (H'.mul γ)) H) Bool.true) :
      Le ((sum (growthTerm (((((((((((one.add one).add one).add one).add one).add one).add one).add
          one).add one).add one).add one).add one) i t) k.succ).add (H'.mul (growthTerm
          (((((((((((one.add one).add one).add one).add one).add one).add one).add one).add one).add
          one).add one).add one) i t k.succ)))
        ((sum (growthTerm (((((((((((one.add one).add one).add one).add one).add one).add one).add
            one).add one).add one).add one).add one) i t) k).add (H.mul (growthTerm
            (((((((((((one.add one).add one).add one).add one).add one).add one).add one).add
            one).add one).add one).add one) i t k))) :=
    growth_front hL (FiniteRatio.ble_iff.mp x) ht h₁ (FiniteRatio.ble_iff.mp y)
      (FiniteRatio.ble_iff.mp z) (FiniteRatio.ble_iff.mp w)
  have s0 := step (H := (ofNat 16)) (H' := (fraction 5 1)) (γ := (fraction 6 0)) 0 rfl rfl rfl rfl
  have s1 := step (H := (fraction 5 1)) (H' := (fraction 3 1)) (γ := (fraction 1 0)) 1 rfl rfl rfl
      rfl
  have s2 := step (H := (fraction 3 1)) (H' := (fraction 5 3)) (γ := (fraction 2 4)) 2 rfl rfl rfl
      rfl
  have s3 := step (H := (fraction 5 3)) (H' := (fraction 7 5)) (γ := (fraction 3 13)) 3 rfl rfl rfl
      rfl
  have s4 := step (H := (fraction 7 5)) (H' := (fraction 6 4)) (γ := (fraction 2 14)) 4 rfl rfl rfl
      rfl
  have s5 := step (H := (fraction 6 4)) (H' := (one.add one)) (γ := (fraction 1 10)) 5 rfl rfl rfl
      rfl
  have rest : Le ((sum (growthTerm (((((((((((one.add one).add one).add one).add one).add one).add
      one).add one).add one).add one).add one).add one) i t) M).add ((one.add one).mul (growthTerm
      (((((((((((one.add one).add one).add one).add one).add one).add one).add one).add one).add
      one).add one).add one) i t M))) (ofNat 16) :=
    (fun d e =>
      Eq.rec (motive := fun M _ => Le
          ((sum (growthTerm (((((((((((one.add one).add one).add one).add one).add one).add one).add
              one).add one).add one).add one).add one) i t) M).add ((one.add one).mul (growthTerm
              (((((((((((one.add one).add one).add one).add one).add one).add one).add one).add
              one).add one).add one).add one) i t M))) (ofNat 16))
        (le_trans (growth_tail (k := 6) hL ht h₁ (FiniteRatio.ble_iff.mp rfl) d)
          (le_trans s5 (le_trans s4 (le_trans s3 (le_trans s2 (le_trans s1 (le_trans s0
            (growth_start ht h₁ (FiniteRatio.ble_iff.mp rfl) i)))))))) e) (M.sub 6)
                (Nat.add_sub_of_le hM)
  rest

/-- The constant `C(1, 12)` is at most `16`. -/
theorem semilinearConstant_twelve : Le (semilinearConstant one
    (((((((((((one.add one).add one).add one).add one).add one).add one).add one).add one).add
    one).add one).add one)) (ofNat 16) :=
  have size : Nat.le 6 (wholePart ((((((((((((one.add one).add one).add one).add one).add one).add
      one).add one).add one).add one).add one).add one).mul (one.mul one))).succ :=
      Nat.le_of_ble_eq_true rfl
  have all (i : Nat) := growth_twelve i _ size FiniteRatio.zero_le_one (le_refl one)
  FiniteRatio.max_le (all Nat.zero) (FiniteRatio.max_le (all Nat.one) (all Nat.one.succ))

/-- For `L = 17` and `0 ≤ t ≤ 1` the sums of the series are at most `32`. -/
theorem growth_seventeen (i M : Nat) (hM : Nat.le 6 M) (ht : Le zero t) (h₁ : Le t one) :
    Le ((sum (growthTerm ((((((((((((((((one.add one).add one).add one).add one).add one).add
        one).add one).add one).add one).add one).add one).add one).add one).add one).add one).add
        one) i t) M).add ((one.add one).mul (growthTerm
        ((((((((((((((((one.add one).add one).add one).add one).add one).add one).add one).add
        one).add one).add one).add one).add one).add one).add one).add one).add one) i t M))) (ofNat
        32) :=
  have hL : Le zero ((((((((((((((((one.add one).add one).add one).add one).add one).add one).add
      one).add one).add one).add one).add one).add one).add one).add one).add one).add one) :=
      FiniteRatio.ble_iff.mp rfl
  have step {H H' γ : FiniteRatio} (k : Nat) (x : Eq (FiniteRatio.ble zero γ) Bool.true)
      (y : Eq (FiniteRatio.ble (((((((((((((((((one.add one).add one).add one).add one).add one).add
          one).add one).add one).add one).add one).add one).add one).add one).add one).add one).add
          one).mul (one.mul one)) (γ.mul (quotientWeight k))) Bool.true)
      (z : Eq (FiniteRatio.ble zero H') Bool.true)
      (w : Eq (FiniteRatio.ble (one.add (H'.mul γ)) H) Bool.true) :
      Le ((sum (growthTerm ((((((((((((((((one.add one).add one).add one).add one).add one).add
          one).add one).add one).add one).add one).add one).add one).add one).add one).add one).add
          one) i t) k.succ).add (H'.mul (growthTerm
          ((((((((((((((((one.add one).add one).add one).add one).add one).add one).add one).add
          one).add one).add one).add one).add one).add one).add one).add one).add one) i t k.succ)))
        ((sum (growthTerm ((((((((((((((((one.add one).add one).add one).add one).add one).add
            one).add one).add one).add one).add one).add one).add one).add one).add one).add
            one).add one) i t) k).add (H.mul (growthTerm
            ((((((((((((((((one.add one).add one).add one).add one).add one).add one).add one).add
            one).add one).add one).add one).add one).add one).add one).add one).add one) i t k))) :=
    growth_front hL (FiniteRatio.ble_iff.mp x) ht h₁ (FiniteRatio.ble_iff.mp y)
      (FiniteRatio.ble_iff.mp z) (FiniteRatio.ble_iff.mp w)
  have s0 := step (H := (ofNat 32)) (H' := (fraction 18 4)) (γ := (fraction 17 1)) 0 rfl rfl rfl rfl
  have s1 := step (H := (fraction 18 4)) (H' := (fraction 9 4)) (γ := (fraction 17 11)) 1 rfl rfl
      rfl rfl
  have s2 := step (H := (fraction 9 4)) (H' := (fraction 7 4)) (γ := (fraction 17 29)) 2 rfl rfl rfl
      rfl
  have s3 := step (H := (fraction 7 4)) (H' := (fraction 5 3)) (γ := (fraction 17 55)) 3 rfl rfl rfl
      rfl
  have s4 := step (H := (fraction 5 3)) (H' := (fraction 9 6)) (γ := (fraction 17 89)) 4 rfl rfl rfl
      rfl
  have s5 := step (H := (fraction 9 6)) (H' := (one.add one)) (γ := (fraction 17 131)) 5 rfl rfl rfl
      rfl
  have rest : Le ((sum (growthTerm
      ((((((((((((((((one.add one).add one).add one).add one).add one).add one).add one).add
      one).add one).add one).add one).add one).add one).add one).add one).add one) i t) M).add
      ((one.add one).mul (growthTerm
      ((((((((((((((((one.add one).add one).add one).add one).add one).add one).add one).add
      one).add one).add one).add one).add one).add one).add one).add one).add one) i t M))) (ofNat
      32) :=
    (fun d e =>
      Eq.rec (motive := fun M _ => Le
          ((sum (growthTerm ((((((((((((((((one.add one).add one).add one).add one).add one).add
              one).add one).add one).add one).add one).add one).add one).add one).add one).add
              one).add one) i t) M).add ((one.add one).mul (growthTerm
              ((((((((((((((((one.add one).add one).add one).add one).add one).add one).add one).add
              one).add one).add one).add one).add one).add one).add one).add one).add one) i t M)))
              (ofNat 32))
        (le_trans (growth_tail (k := 6) hL ht h₁ (FiniteRatio.ble_iff.mp rfl) d)
          (le_trans s5 (le_trans s4 (le_trans s3 (le_trans s2 (le_trans s1 (le_trans s0
            (growth_start ht h₁ (FiniteRatio.ble_iff.mp rfl) i)))))))) e) (M.sub 6)
                (Nat.add_sub_of_le hM)
  rest

/-- The constant `C(1, 17)` is at most `32`. -/
theorem semilinearConstant_seventeen : Le (semilinearConstant one
    ((((((((((((((((one.add one).add one).add one).add one).add one).add one).add one).add one).add
    one).add one).add one).add one).add one).add one).add one).add one)) (ofNat 32) :=
  have size : Nat.le 6 (wholePart
      (((((((((((((((((one.add one).add one).add one).add one).add one).add one).add one).add
      one).add one).add one).add one).add one).add one).add one).add one).add one).mul (one.mul
      one))).succ := Nat.le_of_ble_eq_true rfl
  have all (i : Nat) := growth_seventeen i _ size FiniteRatio.zero_le_one (le_refl one)
  FiniteRatio.max_le (all Nat.zero) (FiniteRatio.max_le (all Nat.one) (all Nat.one.succ))

/-- **The worked example up to the time one.** For every step `h > 0` and all grid points with
`t = n h ≤ 1` the numbers computed by the scheme for `v_tt = v_xx + 8 v³ - 6 v²` with the nonlinear
term of the value cut off at zero and one differ from `1 / (1 + ((5 x - 3 t) / 4)²)` by at most
`96 h²`. -/
theorem example_error_explicit (hh : Lt zero h) (n : Nat) (hn : Le ((ofNat n).mul h) one) (j : Int)
    :
    Le ((movingPeak placeFactor timeFactor h n j).sub (movingPeakScheme placeFactor timeFactor
        unitClamp h n j)).abs
      ((ofNat 96).mul (h.mul h)) :=
  have number : Equivalent ((ofNat 16).mul (((((one.add one).add one).add one).add one).add one))
      (ofNat 96) := Omega.rfl
  le_trans (example_error_clamped hh n hn j) (le_trans
    (mul_le_mul_of_nonneg_right (mul_nonneg (ofNat_nonneg 6) (square_nonneg h))
      semilinearConstant_twelve)
    (le_of_equivalent (equivalent_trans (prove rationalRing rationalRingLaws (.cons (ofNat 16)
        (.cons h (Variables.nil rationalRing))) (.mul e0
        (.mul (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one) (.mul e1 e1)))
        (.mul (.mul e0 (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one)) (.mul e1
        e1)) rfl)
      (mul_congr number (equivalent_refl _)))))

/-- **The worked example with the nonlinear term of the value itself.** For every step
`0 < h ≤ 1/32` and all grid points with `t = n h ≤ 1` the numbers computed by the scheme for
`v_tt = v_xx + 8 v³ - 6 v²` differ from `1 / (1 + ((5 x - 3 t) / 4)²)` by at most `192 h²`. -/
theorem example_error_explicit_plain (hh : Lt zero h)
    (small : Le h (fraction Nat.one 31)) (n : Nat)
    (hn : Le ((ofNat n).mul h) one) (j : Int) :
    Le ((movingPeak placeFactor timeFactor h n j).sub (movingPeakScheme placeFactor timeFactor
        (fun x => x) h n j)).abs
      ((ofNat 192).mul (h.mul h)) :=
  let q := oneQuarter
  have number : Equivalent ((ofNat 32).mul (((((one.add one).add one).add one).add one).add one))
      (ofNat 192) := Omega.rfl
  have split : Equivalent ((ofNat 32).mul (((((one.add one).add one).add one).add one).add one))
      (((one.add one).add one).mul ((((((((one.add one).add one).add one).add one).add one).add
      one).add one).mul (((((((one.add one).add one).add one).add one).add one).add one).add one)))
      := Omega.rfl
  have bound : Le ((semilinearConstant one
      ((((((((((((((((one.add one).add one).add one).add one).add one).add one).add one).add
      one).add one).add one).add one).add one).add one).add one).add one).add one)).mul
      ((((((one.add one).add one).add one).add one).add one).mul (h.mul h)))
      ((ofNat 32).mul ((((((one.add one).add one).add one).add one).add one).mul (h.mul h))) :=
    mul_le_mul_of_nonneg_right (mul_nonneg (ofNat_nonneg 6) (square_nonneg h))
      semilinearConstant_seventeen
  have eight : Le ((((((((one.add one).add one).add one).add one).add one).add one).add one).mul h)
      q :=
    le_trans (mul_le_mul_of_nonneg_left (ofNat_nonneg 8) small) (FiniteRatio.ble_iff.mp rfl)
  have square : Le (((((((((one.add one).add one).add one).add one).add one).add one).add one).mul
      h).mul ((((((((one.add one).add one).add one).add one).add one).add one).add one).mul h))
      (q.mul q) :=
    FiniteRatio.mul_le_mul eight eight (mul_nonneg (ofNat_nonneg 8) hh.left)
      (FiniteRatio.ble_iff.mp rfl)
  have room : Lt ((semilinearConstant one
      ((((((((((((((((one.add one).add one).add one).add one).add one).add one).add one).add
      one).add one).add one).add one).add one).add one).add one).add one).add one)).mul
      ((((((one.add one).add one).add one).add one).add one).mul (h.mul h))) q :=
    FiniteRatio.lt_of_le_of_lt (le_trans bound
      (le_of_certificate (add_le_add (le_of_equivalent (mul_congr split (equivalent_refl (h.mul
          h)))) (add_le_add square (add_le_add square square))) (prove rationalRing rationalRingLaws
          (.cons (ofNat 32) (.cons h (.cons q (Variables.nil rationalRing)))) (.add (.mul e0
          (.mul (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one) (.mul e1 e1)))
          (.add (.mul (.mul (.add (.add .one .one) .one)
          (.mul (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one) .one)
          .one) (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one) .one)
          .one))) (.mul e1 e1)) (.add (.mul e2 e2) (.add (.mul e2 e2) (.mul e2 e2)))))
          (.add (.mul (.add (.add .one .one) .one) (.mul e2 e2)) (.add (.mul (.mul e0
          (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one)) (.mul e1 e1))
          (.add (.mul (.mul (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one)
          .one) .one) .one) e1) (.mul (.add (.add (.add (.add (.add (.add (.add .one .one) .one)
          .one) .one) .one) .one) .one) e1))
          (.add (.mul (.mul (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one)
          .one) .one) .one) e1) (.mul (.add (.add (.add (.add (.add (.add (.add .one .one) .one)
          .one) .one) .one) .one) .one) e1))
          (.mul (.mul (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one)
          .one) .one) e1) (.mul (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one)
          .one) .one) .one) .one) e1)))))) rfl)))
      (FiniteRatio.lt_iff_not_le.mpr (fun l => Bool.noConfusion (FiniteRatio.ble_iff.mpr l)))
  le_trans (example_error_plain hh room n hn j) (le_trans bound
    (le_of_equivalent (equivalent_trans (prove rationalRing rationalRingLaws (.cons (ofNat 32)
        (.cons h (Variables.nil rationalRing))) (.mul e0
        (.mul (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one) (.mul e1 e1)))
        (.mul (.mul e0 (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one)) (.mul e1
        e1)) rfl)
      (mul_congr number (equivalent_refl _)))))

end Omega.GridScheme
