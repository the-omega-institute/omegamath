/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaInit.Data.Nat.Div.Basic
public import OmegaMath.Calculus.GridScheme.Growth.Sum
public import OmegaMath.Calculus.GridScheme.WholePart

/-!
Omega original.

The function `a g₀ + b g₁ + τ g₂` with the three growth functions as coefficients. On every grid it
satisfies `y(t + h) - 2 y(t) + y(t - h) ≥ h² (L y(t) + τ)`, and it starts from `a` with the
velocity `b`. For given `L` and `T` the number of terms of the growth functions is computed.
-/

noncomputable section

@[expose] public section

namespace Omega.GridScheme

open Omega.Polynomial (Expr Variables prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one ofNat pow)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans add_congr mul_congr)
open FiniteRatio (le_refl le_trans le_congr add_le_add le_of_equivalent ge_of_equivalent)
open FiniteRatio (mul_nonneg mul_le_mul_of_nonneg_left le_of_mul_le_mul_left)

variable {L β T t s h a b τ : FiniteRatio} {M : Nat}

/-! ### The first three divided powers -/

/-- The first divided power is the base. -/
theorem dividedPower_one (t : FiniteRatio) : Equivalent (dividedPower t Nat.one) t :=
  let c := (ofNat Nat.one).inv
  have unit : Equivalent c one := Omega.rfl
  (eqv_of_certificate (mul_congr (equivalent_refl t) unit) (prove rationalRing rationalRingLaws
      (.cons t (.cons c (Variables.nil rationalRing))) (.add (.mul .one (.mul e0 e1)) (.mul e0
      .one)) (.add e0 (.mul e0 e1)) rfl))

/-- The second divided power is half the square of the base. -/
theorem dividedPower_two (t : FiniteRatio) :
    Equivalent (dividedPower t Nat.one.succ) ((t.mul t).mul oneHalf) :=
  let c := (ofNat Nat.one.succ).inv
  have unit : Equivalent c oneHalf := Omega.rfl
  (eqv_of_certificate (add_congr (mul_congr (dividedPower_one t) (equivalent_refl (t.mul c)))
      (mul_congr (equivalent_refl (t.mul t)) unit)) (prove rationalRing rationalRingLaws (.cons
      (dividedPower t Nat.one) (.cons t (.cons c (.cons oneHalf (Variables.nil rationalRing)))))
      (.add (.mul e0 (.mul e1 e2)) (.add (.mul e1 (.mul e1 e2)) (.mul (.mul e1 e1) e3)))
      (.add (.mul (.mul e1 e1) e3) (.add (.mul e0 (.mul e1 e2)) (.mul (.mul e1 e1) e2))) rfl))

/-! ### The combination of the growth functions -/

/-- The function `a g₀(t) + b g₁(t) + τ g₂(t)`, where `g₀`, `g₁`, `g₂` are the growth functions with
the first terms `1`, `t` and `t² / 2`. For `L = 0` it is `a + b t + τ t² / 2`. -/
def waveGrowth (L β : FiniteRatio) (M : Nat) (a b τ t : FiniteRatio) : FiniteRatio :=
  (((a.mul (growth L β M Nat.zero t)).add (b.mul (growth L β M Nat.one t))).add (τ.mul (growth L β M
      Nat.one.succ t)))

/-- The combination depends only on the value of `t`. -/
theorem waveGrowth_congr (h : Equivalent s t) :
    Equivalent (waveGrowth L β M a b τ s) (waveGrowth L β M a b τ t) :=
  add_congr (add_congr (mul_congr (equivalent_refl a) (growth_congr h M Nat.zero))
    (mul_congr (equivalent_refl b) (growth_congr h M Nat.one)))
    (mul_congr (equivalent_refl τ) (growth_congr h M Nat.one.succ))

/-- With nonnegative coefficients the combination increases on the nonnegative numbers. -/
theorem waveGrowth_mono (d : GrowthData L β M T) (ha : Le zero a) (hb : Le zero b)
    (hτ : Le zero τ) (hs : Le zero s) (h : Le s t) :
    Le (waveGrowth L β M a b τ s) (waveGrowth L β M a b τ t) :=
  have rise (i : Nat) := growth_mono (M := M) d.left.left d.left.right hs h i
  add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha (rise Nat.zero))
    (mul_le_mul_of_nonneg_left hb (rise Nat.one)))
    (mul_le_mul_of_nonneg_left hτ (rise Nat.one.succ))

/-- **The differential inequality of the combination.** For `0 ≤ t ≤ T` and `h ≥ 0` the second
difference with step `h` is at least `h² (L y(t) + τ)`. -/
theorem waveGrowth_second (d : GrowthData L β M T) (ha : Le zero a) (hb : Le zero b)
    (hτ : Le zero τ) (ht : Le zero t) (hT : Le t T) (hh : Le zero h) :
    Le ((h.mul h).mul ((L.mul (waveGrowth L β M a b τ t)).add τ))
      (((waveGrowth L β M a b τ (t.add h)).sub ((waveGrowth L β M a b τ t).add (waveGrowth L β M a b
          τ t))).add (waveGrowth L β M a b τ (t.sub h))) :=
  let g := growth L β M
  have D₀ := growth_second d ht hT hh Nat.zero
  have D₁ := growth_second d ht hT hh Nat.one
  have D₂ := growth_second d ht hT hh Nat.one.succ
  let p := fun t => dividedPower t Nat.one
  let q := fun t => dividedPower t Nat.one.succ
  have line : Equivalent (((p (t.add h)).add (p (t.sub h))).sub ((p t).add (p t))) zero :=
    eqv_of_certificate (add_congr (dividedPower_one (t.add h)) (add_congr (dividedPower_one (t.sub
        h)) (add_congr (equivalent_symm (dividedPower_one t)) (equivalent_symm (dividedPower_one
        t))))) (prove rationalRing rationalRingLaws (.cons (p (t.add h)) (.cons (p (t.sub h)) (.cons
        (p t) (.cons t (.cons h (Variables.nil rationalRing)))))) (.add (.sub (.add e0 e1) (.add e2
        e2)) (.add (.add e3 e4) (.add (.sub e3 e4) (.add e2 e2)))) (.add .zero (.add e0 (.add e1
        (.add e3 e3)))) rfl)
  have parabola : Equivalent (((q (t.add h)).add (q (t.sub h))).sub ((q t).add (q t))) (h.mul h) :=
    eqv_of_certificate (add_congr (dividedPower_two (t.add h)) (add_congr (dividedPower_two (t.sub
        h)) (add_congr (equivalent_symm (dividedPower_two t)) (add_congr (equivalent_symm
        (dividedPower_two t)) (mul_congr (equivalent_refl (h.mul h)) oneHalf_add))))) (prove
        rationalRing rationalRingLaws (.cons (q (t.add h)) (.cons (q (t.sub h)) (.cons (q t) (.cons
        t (.cons h (.cons oneHalf (Variables.nil rationalRing))))))) (.add (.sub (.add e0 e1)
        (.add e2 e2)) (.add (.mul (.mul (.add e3 e4) (.add e3 e4)) e5)
        (.add (.mul (.mul (.sub e3 e4) (.sub e3 e4)) e5) (.add e2 (.add e2 (.mul (.mul e4 e4)
        .one)))))) (.add (.mul e4 e4) (.add e0 (.add e1 (.add (.mul (.mul e3 e3) e5)
        (.add (.mul (.mul e3 e3) e5) (.mul (.mul e4 e4) (.add e5 e5))))))) rfl)
  (le_of_certificate (add_le_add (mul_le_mul_of_nonneg_left ha D₀) (add_le_add
      (mul_le_mul_of_nonneg_left hb D₁) (add_le_add (mul_le_mul_of_nonneg_left hτ D₂) (add_le_add
      (ge_of_equivalent (mul_congr (equivalent_refl b) line)) (ge_of_equivalent (mul_congr
      (equivalent_refl τ) parabola)))))) (prove rationalRing rationalRingLaws (.cons h (.cons L
      (.cons a (.cons (g Nat.zero t) (.cons b (.cons (g Nat.one t) (.cons τ (.cons (g Nat.one.succ
      t) (.cons (g Nat.zero (t.add h)) (.cons (g Nat.zero (t.sub h)) (.cons (g Nat.one (t.add h))
      (.cons (g Nat.one (t.sub h)) (.cons (g Nat.one.succ (t.add h)) (.cons (g Nat.one.succ (t.sub
      h)) (.cons (p (t.add h)) (.cons (p (t.sub h)) (.cons (p t) (.cons (q (t.add h)) (.cons
      (q (t.sub h)) (.cons (q t) (Variables.nil rationalRing)))))))))))))))))))))
      (.add (.mul (.mul e0 e0) (.add (.mul e1 (.add (.add (.mul e2 e3) (.mul e4 e5)) (.mul e6 e7)))
      e6)) (.add (.mul e2 (.add
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
      (.add (.mul e4 (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ .zero))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ (.succ .zero)))))))))))))) (.add (.mul e6
      (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ .zero)))))))))))))
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ .zero)))))))))))))))) (.add (.mul e4
      (.sub (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ (.succ (.succ .zero)))))))))))))))
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ (.succ (.succ .zero)))))))))))))))))
      (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ (.succ (.succ (.succ .zero)))))))))))))))))))) (.mul e6
      (.sub (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))
      (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))))))))
      (.add (.add (.sub (.add (.add (.mul e2
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))) (.mul e4
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))
      (.mul e6 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ .zero))))))))))))))) (.add (.add (.add (.mul e2 e3) (.mul e4 e5)) (.mul e6 e7))
      (.add (.add (.mul e2 e3) (.mul e4 e5)) (.mul e6 e7)))) (.add (.add (.mul e2
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))) (.mul e4
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      .zero)))))))))))))) (.mul e6
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ .zero))))))))))))))))) (.add (.mul e2 (.add (.add (.add e3 e3) (.sub (.add .one .one)
      (.add .one .one))) (.mul (.mul (.mul e0 e0) e1) e3))) (.add (.mul e4 (.add (.add (.add e5 e5)
      (.sub (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ (.succ (.succ .zero)))))))))))))))
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ (.succ (.succ .zero)))))))))))))))))
      (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ (.succ (.succ (.succ .zero)))))))))))))))))))) (.mul (.mul (.mul e0 e0) e1) e5)))
      (.add (.mul e6 (.add (.add (.add e7 e7)
      (.sub (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))
      (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))))
      (.mul (.mul (.mul e0 e0) e1) e7))) (.add (.mul e4 .zero) (.mul e6 (.mul e0 e0))))))) rfl))

/-- The combination is at least its leading part `a + b t + τ t² / 2`. -/
theorem le_waveGrowth (d : GrowthData L β M T) (ha : Le zero a) (hb : Le zero b)
    (hτ : Le zero τ) (ht : Le zero t) :
    Le ((a.add (b.mul t)).add (τ.mul ((t.mul t).mul oneHalf))) (waveGrowth L β M a b τ t) :=
  have low (i : Nat) := le_growth (M := M) d.left.left d.left.right ht i
  (le_of_certificate (add_le_add (mul_le_mul_of_nonneg_left ha (low Nat.zero)) (add_le_add
      (mul_le_mul_of_nonneg_left hb (le_trans (ge_of_equivalent (dividedPower_one t))
      (low Nat.one))) (mul_le_mul_of_nonneg_left hτ (le_trans (ge_of_equivalent (dividedPower_two
      t)) (low Nat.one.succ))))) (prove rationalRing rationalRingLaws (.cons a (.cons b (.cons t
      (.cons τ (.cons oneHalf (.cons (growth L β M Nat.zero t) (.cons (growth L β M Nat.one t)
      (.cons (growth L β M Nat.one.succ t) (Variables.nil rationalRing))))))))) (.add (.add (.add e0
      (.mul e1 e2)) (.mul e3 (.mul (.mul e2 e2) e4))) (.add (.mul e0 e5) (.add (.mul e1 e6) (.mul e3
      e7)))) (.add (.add (.add (.mul e0 e5) (.mul e1 e6)) (.mul e3 e7)) (.add (.mul e0 .one)
      (.add (.mul e1 e2) (.mul e3 (.mul (.mul e2 e2) e4))))) rfl))

/-- From time zero to `t` the combination rises at least as much as `b t + τ t² / 2`. -/
theorem waveGrowth_rise (d : GrowthData L β M T) (ha : Le zero a) (hb : Le zero b)
    (hτ : Le zero τ) (ht : Le zero t) :
    Le ((t.mul b).add (((t.mul t).mul τ).mul oneHalf))
      ((waveGrowth L β M a b τ t).sub (waveGrowth L β M a b τ zero)) :=
  let g := growth L β M
  have rise (i : Nat) := growth_rise (M := M) d.left.left d.left.right (le_refl zero) ht i
  (le_of_certificate (add_le_add (mul_le_mul_of_nonneg_left ha (rise Nat.zero)) (add_le_add
      (mul_le_mul_of_nonneg_left hb (le_congr (add_congr (equivalent_refl (g Nat.one zero))
      (dividedPower_one t)) (add_congr (equivalent_refl (g Nat.one t)) (dividedPower_one zero))
      (rise Nat.one))) (mul_le_mul_of_nonneg_left hτ (le_congr (add_congr (equivalent_refl
      (g Nat.one.succ zero)) (dividedPower_two t)) (add_congr (equivalent_refl (g Nat.one.succ t))
      (dividedPower_two zero)) (rise Nat.one.succ))))) (prove rationalRing rationalRingLaws (.cons t
      (.cons b (.cons τ (.cons oneHalf (.cons a (.cons (g Nat.zero t) (.cons (g Nat.one t) (.cons
      (g Nat.one.succ t) (.cons (g Nat.zero zero) (.cons (g Nat.one zero) (.cons (g Nat.one.succ
      zero) (Variables.nil rationalRing)))))))))))) (.add (.add (.mul e0 e1) (.mul (.mul (.mul e0
      e0) e2) e3)) (.add (.mul e4 (.add e5 .one)) (.add (.mul e1 (.add e6 .zero)) (.mul e2 (.add e7
      (.mul (.mul .zero .zero) e3)))))) (.add (.sub (.add (.add (.mul e4 e5) (.mul e1 e6)) (.mul e2
      e7)) (.add (.add (.mul e4
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))) (.mul e1
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
      (.mul e2 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      .zero)))))))))))))) (.add (.mul e4
      (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) .one))
      (.add (.mul e1 (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      .zero)))))))))) e0)) (.mul e2
      (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      .zero))))))))))) (.mul (.mul e0 e0) e3)))))) rfl))

/-- The combination is at most its largest coefficient times the sum of the three numbers. -/
theorem waveGrowth_le (ha : Le zero a) (hb : Le zero b) (hτ : Le zero τ) :
    Le (waveGrowth L β M a b τ t)
      ((FiniteRatio.max (growth L β M Nat.zero t) (FiniteRatio.max (growth L β M Nat.one t) (growth
          L β M Nat.one.succ t))).mul ((a.add b).add τ)) :=
  let x := growth L β M Nat.zero t
  let y := growth L β M Nat.one t
  let z := growth L β M Nat.one.succ t
  let m := FiniteRatio.max x (FiniteRatio.max y z)
  have hx : Le x m := FiniteRatio.le_max_left x _
  have hy : Le y m := le_trans (FiniteRatio.le_max_left y z) (FiniteRatio.le_max_right x _)
  have hz : Le z m := le_trans (FiniteRatio.le_max_right y z) (FiniteRatio.le_max_right x _)
  (le_of_certificate (add_le_add (mul_le_mul_of_nonneg_left ha hx) (add_le_add
      (mul_le_mul_of_nonneg_left hb hy) (mul_le_mul_of_nonneg_left hτ hz))) (prove rationalRing
      rationalRingLaws (.cons a (.cons x (.cons b (.cons y (.cons τ (.cons z (.cons m (Variables.nil
      rationalRing)))))))) (.add (.add (.add (.mul e0 e1) (.mul e2 e3)) (.mul e4 e5)) (.add (.mul e0
      e6) (.add (.mul e2 e6) (.mul e4 e6)))) (.add (.mul e6 (.add (.add e0 e2) e4)) (.add (.mul e0
      e1) (.add (.mul e2 e3) (.mul e4 e5)))) rfl))

/-! ### A computed number of terms -/

/-- The number two. -/
def two : FiniteRatio := (one.add one)

/-- For every `L ≥ 0` and `T` the integer part `M` of `L T²` and the factor `β = 2` are data of
growth functions on `[0, T]`. -/
theorem growthData_wholePart (hL : Le zero L) (T : FiniteRatio) :
    GrowthData L two (wholePart (L.mul (T.mul T))) T :=
  let x := (L.mul (T.mul T))
  let M := wholePart x
  let m := Nat.one.succ.mul M
  have doubled : Equivalent (ofNat m.succ.succ) ((one.add one).mul (ofNat M.succ)) :=
    Nat.rec (motive := fun M => Equivalent (ofNat (Nat.one.succ.mul M).succ.succ)
        ((one.add one).mul (ofNat M.succ))) Omega.rfl
      (fun M ih =>
        let m := Nat.one.succ.mul M
        (eqv_of_certificate (add_congr (ofNat_succ m.succ.succ.succ) (add_congr (ofNat_succ
            m.succ.succ) (add_congr ih (equivalent_symm (mul_congr (equivalent_refl two) (ofNat_succ
            M.succ)))))) (prove rationalRing rationalRingLaws (.cons (ofNat m.succ.succ.succ.succ)
            (.cons (ofNat m.succ.succ.succ) (.cons (ofNat m.succ.succ) (.cons (ofNat M.succ) (.cons
            (ofNat M.succ.succ) (Variables.nil rationalRing)))))) (.add e0 (.add (.add e1 .one)
            (.add (.add e2 .one) (.add (.mul (.add .one .one) e3) (.mul (.add .one .one) e4)))))
            (.add (.mul (.add .one .one) e4) (.add e0 (.add e1 (.add e2 (.mul (.add .one .one)
            (.add e3 .one)))))) rfl))) M
  have atLeastOne : Le one (ofNat m.succ) := ofNat_le (Nat.succ_le_succ (Nat.zero_le m))
  have half : Equivalent (two.mul oneHalf) one := Omega.rfl
  And.intro (And.intro hL (ofNat_nonneg Nat.one.succ))
    (Exists.intro oneHalf (And.intro oneHalf_pos.left (And.intro
      (le_of_equivalent (add_congr (equivalent_refl one) half))
      (le_of_certificate (add_le_add (le_wholePart_succ x) (add_le_add
          (FiniteRatio.mul_le_mul_of_nonneg_right (ofNat_nonneg M.succ) atLeastOne) (add_le_add
          (ge_of_equivalent (mul_congr (equivalent_refl (oneHalf.mul (ofNat m.succ))) doubled))
          (ge_of_equivalent (mul_congr oneHalf_add (equivalent_refl ((ofNat m.succ).mul (ofNat
          M.succ)))))))) (prove rationalRing rationalRingLaws (.cons x (.cons (ofNat M.succ) (.cons
          (ofNat m.succ) (.cons oneHalf (.cons (ofNat m.succ.succ) (Variables.nil rationalRing))))))
          (.add e0 (.add e1 (.add (.mul e2 e1) (.add (.mul (.mul e3 e2) e4) (.mul (.add e3 e3)
          (.mul e2 e1)))))) (.add (.mul e3 (.mul e2 e4)) (.add e0 (.add (.mul .one e1)
          (.add (.mul (.mul e3 e2) (.mul (.add .one .one) e1)) (.mul .one (.mul e2 e1)))))) rfl)))))

end Omega.GridScheme
