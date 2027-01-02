/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.GridScheme.Growth.DividedPower

/-!
Omega original.

Rational upper bounds for the solutions of `y'' = L y + g` on `[0, T]` with the initial values of
`cosh(√L t)`, `sinh(√L t) / √L` and `(cosh(√L t) - 1) / L`. Each bound is a partial sum of the power
series whose last term has a factor `β > 1`. On every grid its second differences are at least
`h²` times the right side of the equation, so that it can be compared with solutions of a scheme.
-/

noncomputable section

@[expose] public section

namespace Omega.GridScheme

open Omega.Polynomial (Expr Variables prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one ofNat pow)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans add_congr mul_congr)
open FiniteRatio (le_refl le_trans le_congr add_le_add le_of_equivalent ge_of_equivalent)
open FiniteRatio (mul_nonneg mul_le_mul_of_nonneg_left le_of_mul_le_mul_left)

/-- The term `L^k t^(i + 2 k) / (i + 2 k)!`. -/
def growthTerm (L : FiniteRatio) (i : Nat) (t : FiniteRatio) (k : Nat) : FiniteRatio :=
  ((pow L k).mul (dividedPower t (i.add (Nat.one.succ.mul k))))

/-- The sum of the terms `L^k t^(i + 2 k) / (i + 2 k)!` for `k ≤ M` and `β` times the term for
`k = M + 1`. For `i = 0, 1, 2` the full series are `cosh(√L t)`, `sinh(√L t) / √L` and
`(cosh(√L t) - 1) / L`. -/
def growth (L β : FiniteRatio) (M i : Nat) (t : FiniteRatio) : FiniteRatio :=
  ((sum (growthTerm L i t) M.succ).add (β.mul (growthTerm L i t M.succ)))

variable {L β γ T t s h : FiniteRatio}

/-- Powers of nonnegative numbers are nonnegative. -/
theorem pow_nonneg (hL : Le zero L) (k : Nat) : Le zero (pow L k) :=
  Nat.rec (motive := fun k => Le zero (pow L k)) FiniteRatio.zero_le_one
    (fun _ ih => mul_nonneg ih hL) k

/-- The terms are nonnegative for `L, t ≥ 0`. -/
theorem growthTerm_nonneg (hL : Le zero L) (ht : Le zero t) (i k : Nat) :
    Le zero (growthTerm L i t k) :=
  mul_nonneg (pow_nonneg hL k) (dividedPower_nonneg ht _)

/-- The terms increase in `t ≥ 0`. -/
theorem growthTerm_mono (hL : Le zero L) (hs : Le zero s) (h : Le s t) (i k : Nat) :
    Le (growthTerm L i s k) (growthTerm L i t k) :=
  mul_le_mul_of_nonneg_left (pow_nonneg hL k) (dividedPower_mono hs h _)

/-- The terms depend only on the value of `t`. -/
theorem growthTerm_congr (h : Equivalent s t) (i k : Nat) :
    Equivalent (growthTerm L i s k) (growthTerm L i t k) :=
  mul_congr (equivalent_refl _) (dividedPower_congr h _)

/-- The second difference of a term is at least `L h²` times the term before it. -/
theorem growthTerm_second (hL : Le zero L) (ht : Le zero t) (hh : Le zero h) (i k : Nat) :
    Le (((growthTerm L i t k.succ).add (growthTerm L i t k.succ)).add (((h.mul h).mul L).mul
        (growthTerm L i t k)))
      ((growthTerm L i (t.add h) k.succ).add (growthTerm L i (t.sub h) k.succ)) :=
  let p := i.add (Nat.one.succ.mul k)
  let c := pow L k
  (le_of_certificate (mul_le_mul_of_nonneg_left (pow_nonneg hL k.succ) (dividedPower_second ht hh
      p)) (prove rationalRing rationalRingLaws (.cons c (.cons L (.cons (dividedPower t p.succ.succ)
      (.cons h (.cons (dividedPower t p) (.cons (dividedPower (t.add h) p.succ.succ) (.cons
      (dividedPower (t.sub h) p.succ.succ) (Variables.nil rationalRing))))))))
      (.add (.add (.add (.mul (.mul e0 e1) e2) (.mul (.mul e0 e1) e2)) (.mul (.mul (.mul e3 e3) e1)
      (.mul e0 e4))) (.mul (.mul e0 e1) (.add e5 e6))) (.add (.add (.mul (.mul e0 e1) e5)
      (.mul (.mul e0 e1) e6)) (.mul (.mul e0 e1) (.add (.add e2 e2) (.mul (.mul e3 e3) e4)))) rfl))

/-- The second difference of a partial sum is at least that of its first term plus `L h²` times the
partial sum with one term less. -/
theorem growthSum_second (hL : Le zero L) (ht : Le zero t) (hh : Le zero h) (i m : Nat) :
    Le ((((sum (growthTerm L i t) m.succ).add (sum (growthTerm L i t) m.succ)).add
        (((dividedPower (t.add h) i).add (dividedPower (t.sub h) i)).sub ((dividedPower t i).add
        (dividedPower t i)))).add (((h.mul h).mul L).mul (sum (growthTerm L i t) m)))
      ((sum (growthTerm L i (t.add h)) m.succ).add (sum (growthTerm L i (t.sub h)) m.succ)) :=
  let S := fun t => sum (growthTerm L i t)
  let q := (((dividedPower (t.add h) i).add (dividedPower (t.sub h) i)).sub ((dividedPower t i).add
      (dividedPower t i)))
  Nat.rec (motive := fun m => Le ((((S t m.succ).add (S t m.succ)).add q).add (((h.mul h).mul L).mul
      (S t m)))
      ((S (t.add h) m.succ).add (S (t.sub h) m.succ)))
    (le_of_equivalent (prove rationalRing rationalRingLaws (.cons (dividedPower t i) (.cons
        (dividedPower (t.add h) i) (.cons (dividedPower (t.sub h) i) (.cons h (.cons L
        (Variables.nil rationalRing)))))) (.add (.add (.add (.add .zero (.mul .one e0)) (.add .zero
        (.mul .one e0))) (.sub (.add e1 e2) (.add e0 e0))) (.mul (.mul (.mul e3 e3) e4) .zero))
        (.add (.add .zero (.mul .one e1)) (.add .zero (.mul .one e2))) rfl))
    (fun m ih => le_of_certificate (add_le_add ih (growthTerm_second hL ht hh i m)) (prove
        rationalRing rationalRingLaws (.cons (S t m.succ) (.cons (growthTerm L i t m.succ) (.cons q
        (.cons h (.cons L (.cons (S t m) (.cons (growthTerm L i t m) (.cons (S (t.add h) m.succ)
        (.cons (S (t.sub h) m.succ) (.cons (growthTerm L i (t.add h) m.succ) (.cons (growthTerm L i
        (t.sub h) m.succ) (Variables.nil rationalRing))))))))))))
        (.add (.add (.add (.add (.add e0 e1) (.add e0 e1)) e2) (.mul (.mul (.mul e3 e3) e4) (.add e5
        e6))) (.add (.add e7 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
        .zero)))))))))) (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
        .zero)))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
        .zero)))))))))))))) (.add (.add (.add e7
        (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
        (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
        (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
        .zero))))))))))))) (.add (.add (.add (.add e0 e0) e2) (.mul (.mul (.mul e3 e3) e4) e5))
        (.add (.add e1 e1) (.mul (.mul (.mul e3 e3) e4) e6)))) rfl)) m

/-- If `L T² ≤ γ (2 M + 1) (2 M + 2)`, then on `[0, T]` every term after the term of index `M` is at
most `γ` times the one before it, stated for the first of them. -/
theorem growthTerm_ratio {M : Nat} (hL : Le zero L) (hγ : Le zero γ) (ht : Le zero t) (hT : Le t T)
    (bound : Le (L.mul (T.mul T))
      (γ.mul ((ofNat (Nat.one.succ.mul M).succ).mul (ofNat (Nat.one.succ.mul M).succ.succ))))
    (i : Nat) : Le (growthTerm L i t M.succ) (γ.mul (growthTerm L i t M)) :=
  let m := Nat.one.succ.mul M
  let p := i.add m
  let a := ofNat p.succ
  let b := ofNat p.succ.succ
  let q := dividedPower t p
  let q' := dividedPower t p.succ
  let q'' := dividedPower t p.succ.succ
  have hm : Nat.le m p := Nat.le_add_left m i
  have factors : Le ((ofNat m.succ).mul (ofNat m.succ.succ)) (a.mul b) :=
    FiniteRatio.mul_le_mul (ofNat_le (Nat.succ_le_succ hm))
      (ofNat_le (Nat.succ_le_succ (Nat.succ_le_succ hm))) (ofNat_nonneg _) (ofNat_nonneg _)
  have square : Le (t.mul t) (T.mul T) := FiniteRatio.mul_le_mul hT hT ht (le_trans ht hT)
  have hq : Le zero q := dividedPower_nonneg ht p
  have two : Equivalent ((a.mul b).mul q'') ((t.mul t).mul q) :=
    eqv_of_certificate (add_congr (mul_congr (equivalent_refl a) (dividedPower_succ t p.succ))
        (mul_congr (equivalent_refl t) (dividedPower_succ t p))) (prove rationalRing
        rationalRingLaws (.cons a (.cons b (.cons q'' (.cons t (.cons q' (.cons q (Variables.nil
        rationalRing))))))) (.add (.mul (.mul e0 e1) e2) (.add (.mul e0 (.mul e3 e4)) (.mul e3
        (.mul e3 e5)))) (.add (.mul (.mul e3 e3) e5) (.add (.mul e0 (.mul e1 e2)) (.mul e3 (.mul e0
        e4)))) rfl)
  have small : Le (L.mul (t.mul t)) (γ.mul (a.mul b)) :=
    le_trans (mul_le_mul_of_nonneg_left hL square) (le_trans bound
      (mul_le_mul_of_nonneg_left hγ factors))
  have core : Le (L.mul q'') (γ.mul q) :=
    le_of_mul_le_mul_left (FiniteRatio.mul_pos (ofNat_succ_pos p) (ofNat_succ_pos p.succ))
      (le_of_certificate (add_le_add (le_of_equivalent (mul_congr (equivalent_refl L) two))
          (FiniteRatio.mul_le_mul_of_nonneg_right hq small)) (prove rationalRing rationalRingLaws
          (.cons a (.cons b (.cons L (.cons q'' (.cons t (.cons q (.cons γ (Variables.nil
          rationalRing)))))))) (.add (.mul (.mul e0 e1) (.mul e2 e3)) (.add (.mul e2 (.mul (.mul e4
          e4) e5)) (.mul (.mul e6 (.mul e0 e1)) e5))) (.add (.mul (.mul e0 e1) (.mul e6 e5))
          (.add (.mul e2 (.mul (.mul e0 e1) e3)) (.mul (.mul e2 (.mul e4 e4)) e5))) rfl))
  (le_of_certificate (mul_le_mul_of_nonneg_left (pow_nonneg hL M) core) (prove rationalRing
      rationalRingLaws (.cons (pow L M) (.cons L (.cons q'' (.cons γ (.cons q (Variables.nil
      rationalRing)))))) (.add (.mul (.mul e0 e1) e2) (.mul e0 (.mul e3 e4))) (.add (.mul e3
      (.mul e0 e4)) (.mul e0 (.mul e1 e2))) rfl))

/-- The data that make `growth L β M` an upper bound on `[0, T]`: for a number `γ` with
`L T² ≤ γ (2 M + 1) (2 M + 2)` the factor `β` of the last term satisfies `1 + β γ ≤ β`. -/
def GrowthData (L β : FiniteRatio) (M : Nat) (T : FiniteRatio) : Prop :=
  And (And (Le zero L) (Le zero β)) (Exists (fun γ => And (Le zero γ)
    (And (Le (one.add (β.mul γ)) β) (Le (L.mul (T.mul T))
      (γ.mul ((ofNat (Nat.one.succ.mul M).succ).mul (ofNat (Nat.one.succ.mul M).succ.succ)))))))

/-- **The differential inequality on a grid.** For `0 ≤ t ≤ T` and `h ≥ 0` the second difference of
the growth function of index `i` is at least the second difference of `t^i / i!` plus `L h²` times
the function. -/
theorem growth_second {M : Nat} (d : GrowthData L β M T) (ht : Le zero t) (hT : Le t T)
    (hh : Le zero h) (i : Nat) :
    Le ((((growth L β M i t).add (growth L β M i t)).add (((dividedPower (t.add h) i).add
        (dividedPower (t.sub h) i)).sub ((dividedPower t i).add (dividedPower t i)))).add
        (((h.mul h).mul L).mul (growth L β M i t)))
      ((growth L β M i (t.add h)).add (growth L β M i (t.sub h))) :=
  d.right.elim (fun γ g =>
    let S := fun t => sum (growthTerm L i t)
    let E := fun t => growthTerm L i t M.succ
    let q := (((dividedPower (t.add h) i).add (dividedPower (t.sub h) i)).sub ((dividedPower t
        i).add (dividedPower t i)))
    let c := ((h.mul h).mul L)
    let m := growthTerm L i t M
    have hL := d.left.left
    have hβ := d.left.right
    have hc : Le zero c := mul_nonneg (mul_nonneg hh hh) hL
    have ratio : Le (E t) (γ.mul m) := growthTerm_ratio hL g.left ht hT g.right.right i
    (le_of_certificate (add_le_add (growthSum_second hL ht hh i M) (add_le_add
        (mul_le_mul_of_nonneg_left hβ (growthTerm_second hL ht hh i M)) (add_le_add
        (mul_le_mul_of_nonneg_left (mul_nonneg hc hβ) ratio) (mul_le_mul_of_nonneg_left (mul_nonneg
        hc (growthTerm_nonneg hL ht i M)) g.right.left)))) (prove rationalRing rationalRingLaws
        (.cons (S t M.succ) (.cons β (.cons (E t) (.cons q (.cons c (.cons (S t M) (.cons m (.cons
        (S (t.add h) M.succ) (.cons (S (t.sub h) M.succ) (.cons (E (t.add h)) (.cons (E (t.sub h))
        (.cons γ (Variables.nil rationalRing))))))))))))) (.add (.add (.add (.add (.add e0 (.mul e1
        e2)) (.add e0 (.mul e1 e2))) e3) (.mul e4 (.add (.add e5 e6) (.mul e1 e2)))) (.add (.add e7
        (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))) (.add (.mul e1
        (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
        (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
        .zero))))))))))))) (.add (.mul (.mul e4 e1)
        (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
        .zero)))))))))))) e6)) (.mul (.mul e4 e6) e1))))) (.add (.add (.add e7 (.mul e1
        (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
        (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) (.mul e1
        (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
        .zero)))))))))))))) (.add (.add (.add (.add e0 e0) e3) (.mul e4 e5)) (.add (.mul e1
        (.add (.add e2 e2) (.mul e4 e6))) (.add (.mul (.mul e4 e1) e2) (.mul (.mul e4 e6) (.add .one
        (.mul e1 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
        .zero))))))))))))))))))) rfl)))

/-! ### Order and initial values -/

/-- The growth functions are nonnegative. -/
theorem growth_nonneg {M : Nat} (hL : Le zero L) (hβ : Le zero β) (ht : Le zero t) (i : Nat) :
    Le zero (growth L β M i t) :=
  add_nonneg (sum_nonneg (fun k _ => growthTerm_nonneg hL ht i k))
    (mul_nonneg hβ (growthTerm_nonneg hL ht i M.succ))

/-- The growth functions depend only on the value of `t`. -/
theorem growth_congr (h : Equivalent s t) (M i : Nat) :
    Equivalent (growth L β M i s) (growth L β M i t) :=
  add_congr (sum_congr (fun k _ => growthTerm_congr h i k))
    (mul_congr (equivalent_refl β) (growthTerm_congr h i M.succ))

/-- For `0 ≤ s ≤ t` a growth function rises from `s` to `t` at least as much as its first term
`t^i / i!`. -/
theorem growth_rise {M : Nat} (hL : Le zero L) (hβ : Le zero β) (hs : Le zero s) (h : Le s t)
    (i : Nat) :
    Le ((growth L β M i s).add (dividedPower t i)) ((growth L β M i t).add (dividedPower s i)) :=
  let S := fun t => sum (growthTerm L i t)
  have rest : ∀ m : Nat, Le ((S s m.succ).add (dividedPower t i)) ((S t m.succ).add (dividedPower s
      i)) :=
    fun m => Nat.rec (motive := fun m =>
        Le ((S s m.succ).add (dividedPower t i)) ((S t m.succ).add (dividedPower s i)))
      (le_of_equivalent (prove rationalRing rationalRingLaws (.cons (dividedPower s i) (.cons
          (dividedPower t i) (Variables.nil rationalRing))) (.add (.add .zero (.mul .one e0)) e1)
          (.add (.add .zero (.mul .one e1)) e0) rfl))
      (fun m ih => le_of_certificate (add_le_add ih (growthTerm_mono hL hs h i m.succ)) (prove
          rationalRing rationalRingLaws (.cons (S s m.succ) (.cons (growthTerm L i s m.succ) (.cons
          (dividedPower t i) (.cons (S t m.succ) (.cons (dividedPower s i) (.cons (growthTerm L i t
          m.succ) (Variables.nil rationalRing))))))) (.add (.add (.add e0 e1) e2) (.add (.add e3 e4)
          e5)) (.add (.add (.add e3 e5) e4) (.add (.add e0 e2) e1)) rfl))
      m
  (le_of_certificate (add_le_add (rest M) (mul_le_mul_of_nonneg_left hβ (growthTerm_mono hL hs h i
      M.succ))) (prove rationalRing rationalRingLaws (.cons (S s M.succ) (.cons β (.cons (growthTerm
      L i s M.succ) (.cons (dividedPower t i) (.cons (S t M.succ) (.cons (dividedPower s i) (.cons
      (growthTerm L i t M.succ) (Variables.nil rationalRing)))))))) (.add (.add (.add e0 (.mul e1
      e2)) e3) (.add (.add e4 e5) (.mul e1 e6))) (.add (.add (.add e4 (.mul e1 e6)) e5)
      (.add (.add e0 e3) (.mul e1 e2))) rfl))

/-- The growth functions increase on the nonnegative numbers. -/
theorem growth_mono {M : Nat} (hL : Le zero L) (hβ : Le zero β) (hs : Le zero s) (h : Le s t)
    (i : Nat) : Le (growth L β M i s) (growth L β M i t) :=
  le_of_certificate (add_le_add (growth_rise hL hβ hs h i) (dividedPower_mono hs h i)) (prove
      rationalRing rationalRingLaws (.cons (growth L β M i s) (.cons (growth L β M i t) (.cons
      (dividedPower s i) (.cons (dividedPower t i) (Variables.nil rationalRing))))) (.add e0
      (.add (.add e1 e2) e3)) (.add e1 (.add (.add e0 e3) e2)) rfl)

/-- A growth function is at least its first term `t^i / i!`. -/
theorem le_growth {M : Nat} (hL : Le zero L) (hβ : Le zero β) (ht : Le zero t) (i : Nat) :
    Le (dividedPower t i) (growth L β M i t) :=
  let S := sum (growthTerm L i t)
  have rest : ∀ m : Nat, Le (dividedPower t i) (S m.succ) := fun m =>
    Nat.rec (motive := fun m => Le (dividedPower t i) (S m.succ))
      (le_of_equivalent (prove rationalRing rationalRingLaws (.cons (dividedPower t i)
          (Variables.nil rationalRing)) e0 (.add .zero (.mul .one e0)) rfl))
      (fun m ih => le_of_certificate (add_le_add ih (growthTerm_nonneg hL ht i m.succ)) (prove
          rationalRing rationalRingLaws (.cons (dividedPower t i) (.cons (S m.succ) (.cons
          (growthTerm L i t m.succ) (Variables.nil rationalRing)))) (.add e0 (.add e1 e2))
          (.add (.add e1 e2) (.add e0 .zero)) rfl)) m
  (le_of_certificate (add_le_add (rest M) (mul_nonneg hβ (growthTerm_nonneg hL ht i M.succ))) (prove
      rationalRing rationalRingLaws (.cons (dividedPower t i) (.cons (S M.succ) (.cons β (.cons
      (growthTerm L i t M.succ) (Variables.nil rationalRing))))) (.add e0 (.add e1 (.mul e2 e3)))
      (.add (.add e1 (.mul e2 e3)) (.add e0 .zero)) rfl))


end Omega.GridScheme
