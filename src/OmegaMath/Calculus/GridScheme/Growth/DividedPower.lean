/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Data.FiniteRatio.NatDiv
public import OmegaMath.Calculus.GridScheme.Bounds

/-!
Omega original.

The divided powers `t^p / p!` of rational numbers on a grid. Their centred second difference with
step `h` is at least `h²` times the divided power of degree `p - 2`, exactly as the second
derivative. This is the only fact about exponential growth that the error bounds need.
-/

noncomputable section

@[expose] public section

namespace Omega.GridScheme

open Omega.Polynomial (Expr Variables prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one ofNat)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans add_congr mul_congr)
open FiniteRatio (le_refl le_trans le_congr add_le_add le_of_equivalent ge_of_equivalent)
open FiniteRatio (mul_nonneg mul_le_mul_of_nonneg_left le_of_mul_le_mul_left)

/-- The divided power `t^p / p!`, computed by `t^(p+1) / (p+1)! = (t^p / p!) (t / (p + 1))`. -/
def dividedPower (t : FiniteRatio) (p : Nat) : FiniteRatio :=
  Nat.rec (motive := fun _ => FiniteRatio) one
    (fun p y => y.mul (t.mul (ofNat p.succ).inv)) p

/-- `(p + 1) t^(p+1) / (p+1)! = t (t^p / p!)`. -/
theorem dividedPower_succ (t : FiniteRatio) (p : Nat) :
    Equivalent ((ofNat p.succ).mul (dividedPower t p.succ)) (t.mul (dividedPower t p)) :=
  let c := ofNat p.succ
  (eqv_of_certificate (mul_congr (equivalent_refl (t.mul (dividedPower t p)))
      (FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos (ofNat_succ_pos p)))) (prove
      rationalRing rationalRingLaws (.cons c (.cons (dividedPower t p) (.cons t (.cons c.inv
      (Variables.nil rationalRing))))) (.add (.mul e0 (.mul e1 (.mul e2 e3))) (.mul (.mul e2 e1)
      .one)) (.add (.mul e2 e1) (.mul (.mul e2 e1) (.mul e0 e3))) rfl))

/-- Divided powers depend only on the value of the base. -/
theorem dividedPower_congr {s t : FiniteRatio} (h : Equivalent s t) (p : Nat) :
    Equivalent (dividedPower s p) (dividedPower t p) :=
  Nat.rec (motive := fun p => Equivalent (dividedPower s p) (dividedPower t p))
    (equivalent_refl one) (fun _ ih => mul_congr ih (mul_congr h (equivalent_refl _))) p

/-- Divided powers of nonnegative numbers are nonnegative. -/
theorem dividedPower_nonneg {t : FiniteRatio} (h : Le zero t) (p : Nat) :
    Le zero (dividedPower t p) :=
  Nat.rec (motive := fun p => Le zero (dividedPower t p)) FiniteRatio.zero_le_one
    (fun p ih => mul_nonneg ih (mul_nonneg h (FiniteRatio.inv_nonneg (ofNat_nonneg p.succ)))) p

/-- Divided powers increase with a nonnegative base. -/
theorem dividedPower_mono {s t : FiniteRatio} (hs : Le zero s) (h : Le s t) (p : Nat) :
    Le (dividedPower s p) (dividedPower t p) :=
  Nat.rec (motive := fun p => Le (dividedPower s p) (dividedPower t p)) (le_refl one)
    (fun p ih => FiniteRatio.mul_le_mul ih
      (FiniteRatio.mul_le_mul_of_nonneg_right (FiniteRatio.inv_nonneg (ofNat_nonneg p.succ)) h)
      (mul_nonneg hs (FiniteRatio.inv_nonneg (ofNat_nonneg p.succ)))
      (dividedPower_nonneg (le_trans hs h) p)) p

/-- For `t, h ≥ 0` the divided powers at `t + h` and `t - h` have a sum of at least twice the
divided power at `t`, a nonnegative difference, and in the next degree a difference of at least
`2 h` times the divided power at `t`. -/
theorem dividedPower_first {t h : FiniteRatio} (ht : Le zero t) (hh : Le zero h) (p : Nat) :
    And (Le ((dividedPower t p).add (dividedPower t p))
        ((dividedPower (t.add h) p).add (dividedPower (t.sub h) p)))
      (And (Le zero ((dividedPower (t.add h) p).sub (dividedPower (t.sub h) p)))
        (Le ((h.add h).mul (dividedPower t p))
          ((dividedPower (t.add h) p.succ).sub (dividedPower (t.sub h) p.succ)))) :=
  let Q := dividedPower t
  let A := dividedPower (t.add h)
  let B := dividedPower (t.sub h)
  Nat.rec (motive := fun p => And (Le ((Q p).add (Q p)) ((A p).add (B p)))
      (And (Le zero ((A p).sub (B p))) (Le ((h.add h).mul (Q p)) ((A p.succ).sub (B p.succ)))))
    (And.intro (le_refl _) (And.intro (ge_of_equivalent (FiniteRatio.sub_self one))
      (le_of_mul_le_mul_left (ofNat_succ_pos Nat.zero)
        (le_of_certificate (add_le_add (ge_of_equivalent (dividedPower_succ (t.add h) Nat.zero))
            (add_le_add (le_of_equivalent (dividedPower_succ (t.sub h) Nat.zero)) (le_of_equivalent
            (FiniteRatio.one_mul (h.add h))))) (prove rationalRing rationalRingLaws (.cons (ofNat
            Nat.one) (.cons h (.cons (A Nat.one) (.cons t (.cons (B Nat.one) (Variables.nil
            rationalRing)))))) (.add (.mul e0 (.mul (.add e1 e1) .one)) (.add (.mul e0 e2)
            (.add (.mul (.sub e3 e1) .one) (.add e1 e1)))) (.add (.mul e0 (.sub e2 e4))
            (.add (.mul (.add e3 e1) .one) (.add (.mul e0 e4) (.mul e0 (.add e1 e1))))) rfl)))))
    (fun p ih =>
      let c := ofNat p.succ
      let d := ofNat p.succ.succ
      have mean : Le ((Q p.succ).add (Q p.succ)) ((A p.succ).add (B p.succ)) :=
        le_of_mul_le_mul_left (ofNat_succ_pos p)
          (le_of_certificate (add_le_add (le_of_equivalent (dividedPower_succ t p)) (add_le_add
              (le_of_equivalent (dividedPower_succ t p)) (add_le_add (ge_of_equivalent
              (dividedPower_succ (t.add h) p)) (add_le_add (ge_of_equivalent (dividedPower_succ
              (t.sub h) p)) (add_le_add (mul_le_mul_of_nonneg_left ht ih.left)
              (mul_le_mul_of_nonneg_left hh ih.right.left)))))) (prove rationalRing rationalRingLaws
              (.cons c (.cons (Q p.succ) (.cons t (.cons (Q p) (.cons (A p.succ) (.cons (B p.succ)
              (.cons (A p) (.cons (B p) (.cons h (Variables.nil rationalRing))))))))))
              (.add (.mul e0 (.add e1 e1)) (.add (.mul e2 e3) (.add (.mul e2 e3) (.add (.mul e0 e4)
              (.add (.mul e0 e5) (.add (.mul e2 (.add e6 e7))
              (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
              (.sub e6 e7)))))))) (.add (.mul e0 (.add e4 e5)) (.add (.mul e0 e1) (.add (.mul e0 e1)
              (.add (.mul (.add e2 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
              .zero)))))))))) e6) (.add (.mul (.sub e2
              (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))) e7)
              (.add (.mul e2 (.add e3 e3))
              (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
              .zero))))))) rfl))
      And.intro mean (And.intro
        (le_trans (mul_nonneg (add_nonneg hh hh) (dividedPower_nonneg ht p)) ih.right.right)
        (le_of_mul_le_mul_left (ofNat_succ_pos p.succ)
          (le_of_certificate (add_le_add (ge_of_equivalent (dividedPower_succ (t.add h) p.succ))
              (add_le_add (le_of_equivalent (dividedPower_succ (t.sub h) p.succ)) (add_le_add
              (mul_le_mul_of_nonneg_left ht ih.right.right) (add_le_add (mul_le_mul_of_nonneg_left
              hh mean) (add_le_add (le_of_equivalent (mul_congr (equivalent_refl (h.add h))
              (dividedPower_succ t p))) (le_of_equivalent (mul_congr (ofNat_succ p.succ)
              (equivalent_refl ((h.add h).mul (Q p.succ)))))))))) (prove rationalRing
              rationalRingLaws (.cons d (.cons h (.cons (Q p.succ) (.cons (A p.succ.succ) (.cons t
              (.cons (B p.succ) (.cons (A p.succ) (.cons (Q p) (.cons c (.cons (B p.succ.succ)
              (Variables.nil rationalRing))))))))))) (.add (.mul e0 (.mul (.add e1 e1) e2))
              (.add (.mul e0 e3) (.add (.mul (.sub e4 e1) e5) (.add (.mul e4 (.sub e6 e5))
              (.add (.mul e1 (.add e6 e5)) (.add (.mul (.add e1 e1) (.mul e4 e7))
              (.mul (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
              .zero))))))))) .one) (.mul (.add e1 e1) e2)))))))) (.add (.mul e0 (.sub e3
              (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
              (.add (.mul (.add e4 e1) e6) (.add (.mul e0
              (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
              (.add (.mul e4 (.mul (.add e1 e1) e7)) (.add (.mul e1 (.add e2 e2))
              (.add (.mul (.add e1 e1) (.mul
              (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) e2))
              (.mul e0 (.mul (.add e1 e1) e2)))))))) rfl))))) p

/-- **The second difference of a divided power.** For `t, h ≥ 0` the values of `t^(p+2) / (p+2)!`
at `t + h` and `t - h` add up to at least twice the value at `t` plus `h² t^p / p!`. -/
theorem dividedPower_second {t h : FiniteRatio} (ht : Le zero t) (hh : Le zero h) (p : Nat) :
    Le (((dividedPower t p.succ.succ).add (dividedPower t p.succ.succ)).add ((h.mul h).mul
        (dividedPower t p)))
      ((dividedPower (t.add h) p.succ.succ).add (dividedPower (t.sub h) p.succ.succ)) :=
  let Q := dividedPower t
  let A := dividedPower (t.add h)
  let B := dividedPower (t.sub h)
  Nat.rec (motive := fun p => Le (((Q p.succ.succ).add (Q p.succ.succ)).add ((h.mul h).mul (Q p)))
      ((A p.succ.succ).add (B p.succ.succ)))
    (le_of_mul_le_mul_left (ofNat_succ_pos Nat.one)
      (let d := ofNat Nat.one.succ
      have first := dividedPower_first ht hh Nat.zero
      have next := dividedPower_first ht hh Nat.one
      (le_of_certificate (add_le_add (ge_of_equivalent (dividedPower_succ (t.add h) Nat.one))
          (add_le_add (ge_of_equivalent (dividedPower_succ (t.sub h) Nat.one)) (add_le_add
          (le_of_equivalent (dividedPower_succ t Nat.one)) (add_le_add (le_of_equivalent
          (dividedPower_succ t Nat.one)) (add_le_add (mul_le_mul_of_nonneg_left ht next.left)
          (add_le_add (mul_le_mul_of_nonneg_left hh first.right.right) (le_of_equivalent (mul_congr
          (ofNat_succ Nat.one) (equivalent_refl (h.mul h)))))))))) (prove rationalRing
          rationalRingLaws (.cons d (.cons (Q Nat.one.succ) (.cons h (.cons (A Nat.one.succ) (.cons
          (B Nat.one.succ) (.cons t (.cons (Q Nat.one) (.cons (A Nat.one) (.cons (B Nat.one)
          (Variables.nil rationalRing)))))))))) (.add (.mul e0 (.add (.add e1 e1) (.mul (.mul e2 e2)
          .one))) (.add (.mul e0 e3) (.add (.mul e0 e4) (.add (.mul e5 e6) (.add (.mul e5 e6)
          (.add (.mul e5 (.add e7 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))))) (.add (.mul e2 (.sub e7
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
          (.mul (.add .one .one) (.mul e2 e2))))))))) (.add (.mul e0 (.add e3 e4))
          (.add (.mul (.add e5 e2) e7) (.add (.mul (.sub e5 e2)
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
          (.add (.mul e0 e1) (.add (.mul e0 e1) (.add (.mul e5 (.add e6 e6)) (.add (.mul e2
          (.mul (.add e2 e2) .one)) (.mul e0 (.mul e2 e2))))))))) rfl))))
    (fun p ih =>
      let c := ofNat p.succ
      let f := ofNat p.succ.succ.succ
      have next := dividedPower_first ht hh p.succ
      le_of_mul_le_mul_left (ofNat_succ_pos p.succ.succ)
        (le_of_certificate (add_le_add (ge_of_equivalent (dividedPower_succ (t.add h) p.succ.succ))
            (add_le_add (ge_of_equivalent (dividedPower_succ (t.sub h) p.succ.succ)) (add_le_add
            (le_of_equivalent (dividedPower_succ t p.succ.succ)) (add_le_add (le_of_equivalent
            (dividedPower_succ t p.succ.succ)) (add_le_add (mul_le_mul_of_nonneg_left ht ih)
            (add_le_add (mul_le_mul_of_nonneg_left hh next.right.right) (add_le_add
            (le_of_equivalent (mul_congr (equivalent_refl (h.mul h)) (dividedPower_succ t p)))
            (le_of_equivalent (mul_congr (equivalent_trans (ofNat_succ p.succ.succ) (add_congr
            (ofNat_succ p.succ) (equivalent_refl one))) (equivalent_refl ((h.mul h).mul
            (Q p.succ)))))))))))) (prove rationalRing rationalRingLaws (.cons f (.cons
            (Q p.succ.succ.succ) (.cons h (.cons (Q p.succ) (.cons (A p.succ.succ.succ) (.cons
            (B p.succ.succ.succ) (.cons t (.cons (Q p.succ.succ) (.cons (A p.succ.succ) (.cons
            (B p.succ.succ) (.cons (Q p) (.cons c (Variables.nil rationalRing)))))))))))))
            (.add (.mul e0 (.add (.add e1 e1) (.mul (.mul e2 e2) e3))) (.add (.mul e0 e4)
            (.add (.mul e0 e5) (.add (.mul e6 e7) (.add (.mul e6 e7) (.add (.mul e6
            (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
            (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
            (.add (.mul e2 (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
            .zero))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
            .zero)))))))))))) (.add (.mul (.mul e2 e2) (.mul e6
            (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
            .zero))))))))))))) (.mul (.add
            (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
            .zero)))))))))))) .one) .one) (.mul (.mul e2 e2) e3)))))))))) (.add (.mul e0 (.add e4
            e5)) (.add (.mul (.add e6 e2)
            (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
            (.add (.mul (.sub e6 e2) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
            (.succ .zero))))))))))) (.add (.mul e0 e1) (.add (.mul e0 e1) (.add (.mul e6
            (.add (.add e7 e7) (.mul (.mul e2 e2)
            (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
            .zero)))))))))))))) (.add (.mul e2 (.mul (.add e2 e2) e3)) (.add (.mul (.mul e2 e2)
            (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
            .zero)))))))))))) e3)) (.mul e0 (.mul (.mul e2 e2) e3)))))))))) rfl))) p

end Omega.GridScheme
