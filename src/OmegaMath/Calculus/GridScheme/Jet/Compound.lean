/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.GridScheme.Growth.DividedPower
public import OmegaMath.Calculus.GridScheme.WholePart
public import OmegaMath.Calculus.GridScheme.Jet.Error

/-!
Omega original.

An explicit rational bound of `(1 + x) ^ n` by a number that depends only on an upper bound `X` of
`n x`. The bound is the sum of `t ^ j / j!` for `j ≤ M` plus twice the next term, where `M` is the
integer part of `2 X`. With it the error of a scheme with a Lipschitz constant `Λ` has a bound that
does not depend on the number of time steps.
-/

noncomputable section

@[expose] public section

namespace Omega.GridScheme

open Omega.Polynomial (Expr Variables prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one ofNat pow)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans add_congr mul_congr)
open FiniteRatio (le_refl le_trans le_congr add_le_add le_of_equivalent ge_of_equivalent)
open FiniteRatio (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)

variable {t x X : FiniteRatio}

/-- **The first-order growth of a divided power.** For `t, x ≥ 0` the value of `t^(p+1) / (p+1)!` at
`t + x` is at least its value at `t` plus `x` times `t^p / p!`. -/
theorem dividedPower_add_le (ht : Le zero t) (hx : Le zero x) (p : Nat) :
    Le ((dividedPower t p.succ).add (x.mul (dividedPower t p))) (dividedPower (t.add x) p.succ) :=
  let Q := dividedPower t
  let A := dividedPower (t.add x)
  Nat.rec (motive := fun p => Le ((Q p.succ).add (x.mul (Q p))) (A p.succ))
    (let c := (ofNat Nat.one).inv
      have unit : Equivalent c one := Omega.rfl
      le_of_equivalent (eqv_of_certificate (equivalent_symm (mul_congr (equivalent_refl x) unit))
          (prove rationalRing rationalRingLaws (.cons t (.cons c (.cons x (Variables.nil
          rationalRing)))) (.add (.add (.mul .one (.mul e0 e1)) (.mul e2 .one)) (.mul e2 e1))
          (.add (.mul .one (.mul (.add e0 e2) e1)) (.mul e2 .one)) rfl)))
    (fun p ih =>
      let d := ofNat p.succ.succ
      let c := ofNat p.succ
      have step : Equivalent (d.mul (A p.succ.succ)) ((t.add x).mul (A p.succ)) := dividedPower_succ
          _ p.succ
      have here : Equivalent (d.mul (Q p.succ.succ)) (t.mul (Q p.succ)) := dividedPower_succ t
          p.succ
      have before : Equivalent (c.mul (Q p.succ)) (t.mul (Q p)) := dividedPower_succ t p
      have count : Equivalent d (c.add one) := ofNat_succ p.succ
      FiniteRatio.le_of_mul_le_mul_left (ofNat_succ_pos p.succ)
        (le_of_certificate (add_le_add (ge_of_equivalent step) (add_le_add
            (mul_le_mul_of_nonneg_left (add_nonneg ht hx) ih) (add_le_add (le_of_equivalent here)
            (add_le_add (le_of_equivalent (mul_congr count (equivalent_refl (x.mul (Q p.succ)))))
            (add_le_add (le_of_equivalent (mul_congr (equivalent_refl x) before)) (mul_nonneg
            (mul_nonneg hx hx) (dividedPower_nonneg ht p))))))) (prove rationalRing rationalRingLaws
            (.cons d (.cons (Q p.succ.succ) (.cons x (.cons (Q p.succ) (.cons (A p.succ.succ) (.cons
            t (.cons (A p.succ) (.cons c (.cons (Q p) (Variables.nil rationalRing))))))))))
            (.add (.mul e0 (.add e1 (.mul e2 e3))) (.add (.mul e0 e4) (.add (.mul (.add e5 e2) e6)
            (.add (.mul e5 e3) (.add (.mul (.add e7 .one) (.mul e2 e3)) (.add (.mul e2 (.mul e5
            (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
            (.mul (.mul e2 e2) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
            .zero)))))))))))))))) (.add (.mul e0 e4) (.add (.mul (.add e5 e2) e6)
            (.add (.mul (.add e5 e2) (.add e3 (.mul e2
            (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
            (.add (.mul e0 e1) (.add (.mul e0 (.mul e2 e3)) (.add (.mul e2 (.mul e7 e3)) .zero))))))
            rfl))) p

/-- The sum of `t ^ j / j!` for `j ≤ M` plus twice the next term. -/
def compoundSum (M : Nat) (t : FiniteRatio) : FiniteRatio :=
  ((sum (fun j => dividedPower t j) M.succ).add ((one.add one).mul (dividedPower t M.succ)))

/-- The number `compoundSum M X` with the integer part `M` of `2 X`. -/
def compoundBound (X : FiniteRatio) : FiniteRatio := compoundSum (wholePart (X.add X)) X

/-- The sums grow at least as fast as a solution of `y' = y`, as long as `2 t ≤ M + 1`. -/
theorem compoundSum_step {M : Nat} (ht : Le zero t) (hx : Le zero x)
    (small : Le (t.add t) (ofNat M.succ)) :
    Le ((one.add x).mul (compoundSum M t)) (compoundSum M (t.add x)) :=
  let Q := dividedPower t
  let A := dividedPower (t.add x)
  let S := fun n => sum (fun j => dividedPower t j) n
  let S' := fun n => sum (fun j => dividedPower (t.add x) j) n
  have sums : Le ((S M.succ).add (x.mul (S M))) (S' M.succ) :=
    Nat.rec (motive := fun M => Le ((S M.succ).add (x.mul (S M))) (S' M.succ))
      (le_of_equivalent (prove rationalRing rationalRingLaws (.cons x (Variables.nil rationalRing))
          (.add (.add .zero .one) (.mul e0 .zero)) (.add .zero .one) rfl))
      (fun M ih => le_of_certificate (add_le_add ih (dividedPower_add_le ht hx M)) (prove
          rationalRing rationalRingLaws (.cons (S M.succ) (.cons (Q M.succ) (.cons x (.cons (S M)
          (.cons (Q M) (.cons (S' M.succ) (.cons (A M.succ) (Variables.nil rationalRing))))))))
          (.add (.add (.add e0 e1) (.mul e2 (.add e3 e4))) (.add e5 e6)) (.add (.add e5 e6)
          (.add (.add e0 (.mul e2 e3)) (.add e1 (.mul e2 e4)))) rfl)) M
  have next := dividedPower_add_le ht hx M
  have last : Le ((one.add one).mul (Q M.succ)) (Q M) :=
    let c := ofNat M.succ
    FiniteRatio.le_of_mul_le_mul_left (ofNat_succ_pos M)
      (le_of_certificate (add_le_add (le_of_equivalent (dividedPower_succ t M)) (add_le_add
          (le_of_equivalent (dividedPower_succ t M)) (mul_le_mul_of_nonneg_right
          (dividedPower_nonneg ht M) small))) (prove rationalRing rationalRingLaws (.cons c (.cons
          (Q M.succ) (.cons t (.cons (Q M) (Variables.nil rationalRing))))) (.add (.mul e0
          (.mul (.add .one .one) e1)) (.add (.mul e2 e3) (.add (.mul e2 e3) (.mul e0 e3))))
          (.add (.mul e0 e3) (.add (.mul e0 e1) (.add (.mul e0 e1) (.mul (.add e2 e2) e3)))) rfl))
  (le_of_certificate (add_le_add sums (add_le_add next (add_le_add next (mul_le_mul_of_nonneg_left
      hx last)))) (prove rationalRing rationalRingLaws (.cons x (.cons (S M) (.cons (Q M) (.cons
      (Q M.succ) (.cons (S' M.succ) (.cons (A M.succ) (Variables.nil rationalRing)))))))
      (.add (.mul (.add .one e0) (.add (.add e1 e2) (.mul (.add .one .one) e3))) (.add e4 (.add e5
      (.add e5 (.mul e0 e2))))) (.add (.add e4 (.mul (.add .one .one) e5)) (.add (.add (.add e1 e2)
      (.mul e0 e1)) (.add (.add e3 (.mul e0 e2)) (.add (.add e3 (.mul e0 e2)) (.mul e0
      (.mul (.add .one .one) e3)))))) rfl))

/-- The sums increase on the nonnegative numbers. -/
theorem compoundSum_mono {s : FiniteRatio} (M : Nat) (hs : Le zero s) (h : Le s t) :
    Le (compoundSum M s) (compoundSum M t) :=
  add_le_add (sum_le_sum (fun j _ => dividedPower_mono hs h j))
    (mul_le_mul_of_nonneg_left (ofNat_nonneg Nat.one.succ) (dividedPower_mono hs h M.succ))

/-- The sums are at least one on the nonnegative numbers. -/
theorem one_le_compoundSum (M : Nat) (ht : Le zero t) : Le one (compoundSum M t) :=
  let Q := dividedPower t
  have first : Le one (sum (fun j => dividedPower t j) M.succ) :=
    Nat.rec (motive := fun M => Le one (sum (fun j => dividedPower t j) M.succ))
      (le_of_equivalent (prove rationalRing rationalRingLaws (Variables.nil rationalRing) .one
          (.add .zero .one) rfl))
      (fun M ih =>
        let S := sum (fun j => dividedPower t j) M.succ
        (le_of_certificate (add_le_add ih (dividedPower_nonneg ht M.succ)) (prove rationalRing
            rationalRingLaws (.cons S (.cons (Q M.succ) (Variables.nil rationalRing))) (.add .one
            (.add e0 e1)) (.add (.add e0 e1) (.add .one .zero)) rfl))) M
  le_trans first (le_trans (le_of_equivalent (equivalent_symm (rationalRingLaws.add_zero _)))
    (add_le_add (le_refl _) (mul_nonneg (ofNat_nonneg Nat.one.succ) (dividedPower_nonneg ht
        M.succ))))

/-- **Compound growth has a bound that does not depend on the number of steps.** For `x ≥ 0` and
`n x ≤ X` the number `(1 + x) ^ n` is at most `compoundBound X`. -/
theorem pow_one_add_le (hx : Le zero x) {n : Nat} (hn : Le ((ofNat n).mul x) X) :
    Le (pow (one.add x) n) (compoundBound X) :=
  let M := wholePart (X.add X)
  let E := compoundSum M
  have factor : Le zero (one.add x) := add_nonneg FiniteRatio.zero_le_one hx
  have time (l : Nat) : Le zero ((ofNat l).mul x) := mul_nonneg (ofNat_nonneg l) hx
  have bound : ∀ l, Nat.le l n → Le (pow (one.add x) l) (E ((ofNat l).mul x)) := fun l =>
    Nat.rec (motive := fun l => Nat.le l n → Le (pow (one.add x) l) (E ((ofNat l).mul x)))
      (fun _ => one_le_compoundSum M (time Nat.zero))
      (fun l ih hl =>
        have inside : Le ((ofNat l).mul x) X :=
          le_trans (mul_le_mul_of_nonneg_right hx (ofNat_le (Nat.le_of_succ_le hl))) hn
        have small : Le (((ofNat l).mul x).add ((ofNat l).mul x)) (ofNat M.succ) :=
          le_trans (add_le_add inside inside) (le_wholePart_succ (X.add X))
        have next : Le (((ofNat l).mul x).add x) ((ofNat l.succ).mul x) := ge_of_equivalent
          (eqv_of_certificate (mul_congr (ofNat_succ l) (equivalent_refl x)) (prove rationalRing
              rationalRingLaws (.cons (ofNat l.succ) (.cons x (.cons (ofNat l) (Variables.nil
              rationalRing)))) (.add (.mul e0 e1) (.mul (.add e2 .one) e1)) (.add (.add (.mul e2 e1)
              e1) (.mul e0 e1)) rfl))
        le_trans (le_trans (le_of_equivalent (FiniteRatio.mul_comm _ _))
            (mul_le_mul_of_nonneg_left factor (ih (Nat.le_of_succ_le hl))))
          (le_trans (compoundSum_step (time l) hx small)
            (compoundSum_mono M (add_nonneg (time l) hx) next))) l
  le_trans (bound n (Nat.le_refl n)) (compoundSum_mono M (time n) hn)

/-- **The bound of the error without the number of steps.** For `k, Λ, τ, m ≥ 0` and `n k ≤ T` the
sequence with `Y(0) = m` and `Y(l + 1) = (1 + k Λ) Y(l) + k τ` is at most
`compoundBound (Λ T) (m + T τ)` at `n`. -/
theorem stepMajorant_le_compound {k Λ τ m T : FiniteRatio} (hk : Le zero k) (hΛ : Le zero Λ)
    (hτ : Le zero τ) (hm : Le zero m) {n : Nat} (hn : Le ((ofNat n).mul k) T) :
    Le (stepMajorant (one.add (k.mul Λ)) (k.mul τ) m n)
      ((compoundBound (Λ.mul T)).mul (m.add (T.mul τ))) :=
  let x := (k.mul Λ)
  have hx : Le zero x := mul_nonneg hk hΛ
  have hq : Le one (one.add (k.mul Λ)) := le_of_certificate hx (prove rationalRing rationalRingLaws
      (.cons k (.cons Λ (Variables.nil rationalRing))) (.add .one (.mul e0 e1)) (.add (.add .one
      (.mul e0 e1)) .zero) rfl)
  have exponent : Le ((ofNat n).mul x) (Λ.mul T) := le_of_certificate (mul_le_mul_of_nonneg_left hΛ
      hn) (prove rationalRing rationalRingLaws (.cons (ofNat n) (.cons k (.cons Λ (.cons T
      (Variables.nil rationalRing))))) (.add (.mul e0 (.mul e1 e2)) (.mul e2 e3)) (.add (.mul e2 e3)
      (.mul e2 (.mul e0 e1))) rfl)
  have time : Le (m.add ((ofNat n).mul (k.mul τ))) (m.add (T.mul τ)) :=
    le_of_certificate (mul_le_mul_of_nonneg_right hτ hn) (prove rationalRing rationalRingLaws (.cons
        m (.cons (ofNat n) (.cons k (.cons τ (.cons T (Variables.nil rationalRing))))))
        (.add (.add e0 (.mul e1 (.mul e2 e3))) (.mul e4 e3)) (.add (.add e0 (.mul e4 e3))
        (.mul (.mul e1 e2) e3)) rfl)
  have hn₀ : Le zero (m.add ((ofNat n).mul (k.mul τ))) :=
    add_nonneg hm (mul_nonneg (ofNat_nonneg n) (mul_nonneg hk hτ))
  le_trans (stepMajorant_le hq (mul_nonneg hk hτ) n)
    (FiniteRatio.mul_le_mul (pow_one_add_le hx exponent) time hn₀
      (le_trans FiniteRatio.zero_le_one (one_le_compoundSum _
        (le_trans (mul_nonneg (ofNat_nonneg n) hx) exponent))))

end Omega.GridScheme
