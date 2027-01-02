/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.RootIsolation.Vanish
public import OmegaMath.Data.FiniteRatio.Power

/-!
Omega original.

Cauchy's bound for the roots of a polynomial with rational coefficients. The leading coefficient is
the last coefficient that is not zero, so zeros at the end of the list of coefficients are
allowed. At every rational point of absolute value at least the bound, the absolute value of the
polynomial is at least that of its leading coefficient.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioPolynomial

open FiniteRatio (Le Lt Equivalent zero one max)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans lt_iff_not_le)
open CoeffList (coeff Same)
open Omega.Polynomial (Variables prove e0 e1 e2)

/-! ### Choices by the sign of a ratio -/

/-- The first value when `x` is zero, and the second otherwise. -/
def ifZero {A : Type u} (x : FiniteRatio) (a b : A) : A :=
  Int.rec (motive := fun _ => A) (fun n => Nat.rec (motive := fun _ => A) a (fun _ _ => b) n)
    (fun _ => b) x.num

/-- The first value when `x` is positive, and the second otherwise. -/
def ifPos {A : Type u} (x : FiniteRatio) (a b : A) : A :=
  Int.rec (motive := fun _ => A) (fun n => Nat.rec (motive := fun _ => A) b (fun _ _ => a) n)
    (fun _ => b) x.num

/-- A property of the chosen value may be checked on both values, each under the condition that
leads to it. -/
theorem ifZero_elim {A : Type u} (x : FiniteRatio) {a b : A} (P : A → Prop)
    (h : Equivalent x zero → P a) (g : Not (Equivalent x zero) → P b) : P (ifZero x a b) :=
  have order := FiniteRatio.equivalent_zero_iff_num_eq_zero (x := x)
  Int.rec (motive := fun t => (Eq t Int.zero → Equivalent x zero) →
      (Equivalent x zero → Eq t Int.zero) →
      P (Int.rec (motive := fun _ => A) (fun n => Nat.rec (motive := fun _ => A) a
        (fun _ _ => b) n) (fun _ => b) t))
    (fun n => Nat.rec (motive := fun n => (Eq (Int.ofNat n) Int.zero → Equivalent x zero) →
        (Equivalent x zero → Eq (Int.ofNat n) Int.zero) →
        P (Nat.rec (motive := fun _ => A) a (fun _ _ => b) n))
      (fun l _ => h (l rfl))
      (fun _ _ _ r => g (fun e => Int.noConfusion (r e) (fun q => Nat.noConfusion q))) n)
    (fun _ _ r => g (fun e => Int.noConfusion (r e))) x.num order.mpr order.mp

/-- A property of the chosen value may be checked on both values, each under the sign that leads
to it. -/
theorem ifPos_elim {A : Type u} (x : FiniteRatio) {a b : A} (P : A → Prop)
    (h : Lt zero x → P a) (g : Le x zero → P b) : P (ifPos x a b) :=
  have order := FiniteRatio.zero_le_iff_num_nonneg (x := x)
  have vanish := FiniteRatio.equivalent_zero_iff_num_eq_zero (x := x)
  Int.rec (motive := fun t => (Int.NonNeg t → Le zero x) → (Le zero x → Int.NonNeg t) →
      (Eq t Int.zero → Equivalent x zero) → (Equivalent x zero → Eq t Int.zero) →
      P (Int.rec (motive := fun _ => A) (fun n => Nat.rec (motive := fun _ => A) b
        (fun _ _ => a) n) (fun _ => b) t))
    (fun n => Nat.rec (motive := fun n => (Int.NonNeg (Int.ofNat n) → Le zero x) →
        (Le zero x → Int.NonNeg (Int.ofNat n)) →
        (Eq (Int.ofNat n) Int.zero → Equivalent x zero) →
        (Equivalent x zero → Eq (Int.ofNat n) Int.zero) →
        P (Nat.rec (motive := fun _ => A) b (fun _ _ => a) n))
      (fun _ _ l _ => g (FiniteRatio.le_of_equivalent (l rfl)))
      (fun n _ l _ _ r => h (And.intro (l (Int.NonNeg.mk n.succ)) (fun e =>
        Int.noConfusion (r (equivalent_symm e)) (fun q => Nat.noConfusion q)))) n)
    (fun n _ r _ _ => g (FiniteRatio.le_of_not_le (fun l => Int.not_nonneg_negSucc n (r l))))
    x.num order.mpr order.mp vanish.mpr vanish.mp

/-! ### The leading coefficient -/

/-- The last coefficient that is not zero, and zero if there is none. -/
def leading (p : List FiniteRatio) : FiniteRatio :=
  List.rec (motive := fun _ => FiniteRatio) zero (fun a _ rest => ifZero rest a rest) p

/-- The leading coefficient is zero exactly when the polynomial is zero, that is, when all its
coefficients are zero. -/
theorem leading_eq_zero_iff (p : List FiniteRatio) :
    Iff (Equivalent (leading p) zero) (Same ratios p List.nil) :=
  List.rec (motive := fun p => Iff (Equivalent (leading p) zero) (Same ratios p List.nil))
    (Iff.intro (fun _ _ => equivalent_refl zero) (fun _ => equivalent_refl zero))
    (fun a r ih => ifZero_elim (leading r)
      (fun l => Iff (Equivalent l zero) (Same ratios (List.cons a r) List.nil))
      (fun z => Iff.intro
        (fun e k => Nat.rec (motive := fun k => Equivalent (coeff ratios (List.cons a r) k) zero)
          e (fun k _ => ih.mp z k) k)
        (fun all => all Nat.zero))
      (fun n => Iff.intro (fun e => False.elim (n e))
        (fun all => ih.mpr (fun k => all k.succ)))) p

/-- A polynomial whose leading coefficient is zero has the value zero everywhere. -/
theorem value_eq_zero_of_leading {p : List FiniteRatio} (h : Equivalent (leading p) zero)
    (x : FiniteRatio) : Equivalent (value p x) zero :=
  CoeffList.aeval_eq_zero ratiosLaws (ratios.isHom_id ratiosLaws)
    ((leading_eq_zero_iff p).mp h) x

/-! ### Cauchy's bound -/

/-- Cauchy's bound: the greatest of the numbers `1 + |a| / |c|`, where `a` runs through the
coefficients before the last and `c` is the leading coefficient. -/
def rootBound (p : List FiniteRatio) : FiniteRatio :=
  List.rec (motive := fun _ => FiniteRatio) zero
    (fun a r bound => max bound (one.add (a.abs.mul (leading r).abs.inv))) p

/-- Cauchy's bound is nonnegative. -/
theorem rootBound_nonneg (p : List FiniteRatio) : Le zero (rootBound p) :=
  List.rec (motive := fun p => Le zero (rootBound p)) (FiniteRatio.le_refl zero)
    (fun _ _ ih => FiniteRatio.le_trans ih (FiniteRatio.le_max_left _ _)) p

private theorem outside_step {a v x l : FiniteRatio} (hl : Not (Equivalent l zero))
    (hv : Le l.abs v.abs) (hx : Le (one.add (a.abs.mul l.abs.inv)) x.abs) :
    Le l.abs (a.add (x.mul v)).abs :=
  have pos := FiniteRatio.abs_pos hl
  have cancel : Equivalent (l.abs.mul l.abs.inv) one :=
    FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos pos)
  have total : Equivalent ((one.add (a.abs.mul l.abs.inv)).mul l.abs) (l.abs.add a.abs) :=
    equivalent_trans
      (prove rationalRing rationalRingLaws
        (.cons a.abs (.cons l.abs (.cons l.abs.inv (Variables.nil rationalRing))))
        (.mul (.add .one (.mul e0 e2)) e1) (.add e1 (.mul e0 (.mul e1 e2))) rfl)
      (FiniteRatio.add_congr (equivalent_refl _)
        (equivalent_trans (FiniteRatio.mul_congr (equivalent_refl _) cancel)
          (rationalRingLaws.mul_one a.abs)))
  have back : Equivalent ((a.add (x.mul v)).add a.neg) (x.mul v) :=
    prove rationalRing rationalRingLaws
      (.cons a (.cons (x.mul v) (Variables.nil rationalRing)))
      (.add (.add e0 e1) (.neg e0)) e1 rfl
  FiniteRatio.le_of_add_le_add_right (z := a.abs)
    (FiniteRatio.le_trans (FiniteRatio.le_of_equivalent (equivalent_symm total))
      (FiniteRatio.le_trans
        (FiniteRatio.mul_le_mul hx hv pos.left (FiniteRatio.abs_nonneg x))
        (FiniteRatio.le_congr
          (equivalent_trans (FiniteRatio.abs_congr back) (FiniteRatio.abs_mul x v))
          (FiniteRatio.add_congr (equivalent_refl _) (FiniteRatio.abs_neg a))
          (FiniteRatio.abs_add_le _ _))))

/-- At every rational point of absolute value at least Cauchy's bound, the absolute value of the
polynomial is at least the absolute value of its leading coefficient. -/
theorem abs_leading_le_of_rootBound_le (p : List FiniteRatio) {x : FiniteRatio}
    (h : Le (rootBound p) x.abs) : Le (leading p).abs (value p x).abs :=
  List.rec (motive := fun p => Le (rootBound p) x.abs → Le (leading p).abs (value p x).abs)
    (fun _ => FiniteRatio.le_refl _)
    (fun a r ih h => ifZero_elim (leading r)
      (fun l : FiniteRatio => Le l.abs (value (List.cons a r) x).abs)
      (fun z => FiniteRatio.le_of_equivalent (FiniteRatio.abs_congr (equivalent_symm
        (equivalent_trans (FiniteRatio.add_congr (equivalent_refl a)
          (equivalent_trans (FiniteRatio.mul_congr (equivalent_refl x)
            (value_eq_zero_of_leading z x)) (rationalRingLaws.mul_zero x)))
          (rationalRingLaws.add_zero a)))))
      (fun n => outside_step n (ih (FiniteRatio.le_trans (FiniteRatio.le_max_left _ _) h))
        (FiniteRatio.le_trans (FiniteRatio.le_max_right _ _) h))) p h

/-- A nonzero polynomial has no zero at a rational point of absolute value at least Cauchy's
bound. -/
theorem value_ne_zero_of_rootBound_le {p : List FiniteRatio} (hp : Not (Same ratios p List.nil))
    {x : FiniteRatio} (h : Le (rootBound p) x.abs) : Not (Equivalent (value p x) zero) := fun e =>
  FiniteRatio.ne_zero_of_le_abs
    (FiniteRatio.abs_pos (fun z => hp ((leading_eq_zero_iff p).mp z)))
    (abs_leading_le_of_rootBound_le p h) e

/-- From some level on, all rational points of the enclosures of a real root of a nonzero polynomial
have absolute value strictly below Cauchy's bound. -/
theorem IsRoot.abs_lt_rootBound {p : List FiniteRatio} {x : Nat → RatioInterval}
    (h : IsRoot p x) (hp : Not (Same ratios p List.nil)) :
    Exists (fun N => ∀ k, Nat.le N k → ∀ y, RatioInterval.Mem y (x k) →
      Lt y.abs (rootBound p)) :=
  have pos := FiniteRatio.half_pos
    (FiniteRatio.abs_pos (fun z => hp ((leading_eq_zero_iff p).mp z)))
  (h.vanishes _ pos).elim (fun N hN => Exists.intro N (fun k hk y hy =>
    lt_iff_not_le.mpr (fun l => lt_iff_not_le.mp
      (FiniteRatio.lt_congr (equivalent_refl _) (FiniteRatio.half_add_half _)
        (FiniteRatio.lt_add_of_pos pos (leading p).abs.half))
      (FiniteRatio.le_trans (abs_leading_le_of_rootBound_le p l) (hN k hk y hy)))))

/-! ### Values of the separation identity -/

/-- At every rational point, `u(x) q(x) + v(x) q'(x) = 1`. -/
theorem Separation.value_identity {q : List FiniteRatio} (s : Separation q) (x : FiniteRatio) :
    Equivalent (((value s.left x).mul (value q x)).add
      ((value s.right x).mul (value (derivative q) x))) one :=
  have hom := ratios.isHom_id ratiosLaws
  equivalent_symm (equivalent_trans
    (equivalent_symm (equivalent_trans
      (CoeffList.aeval_congr ratiosLaws ratiosLaws hom s.identity (equivalent_refl x))
      (CoeffList.aeval_C ratiosLaws one x)))
    (equivalent_trans (CoeffList.aeval_add ratiosLaws hom _ _ x)
      (FiniteRatio.add_congr (CoeffList.aeval_mul ratiosLaws hom _ _ x)
        (CoeffList.aeval_mul ratiosLaws hom _ _ x))))

/-- A polynomial `q` with `u q + v q' = 1` is not zero. -/
theorem Separation.ne_zero {q : List FiniteRatio} (s : Separation q) :
    Not (Same ratios q List.nil) := fun z =>
  have slopes : Equivalent (value (derivative q) zero) zero :=
    CoeffList.aeval_congr ratiosLaws ratiosLaws (ratios.isHom_id ratiosLaws) (q := List.nil)
      (CoeffList.hasse_congr ratiosLaws Nat.one (q := List.nil) z)
      (equivalent_refl zero)
  FiniteRatio.ne_zero_of_pos FiniteRatio.zero_lt_one (equivalent_trans
    (equivalent_symm (s.value_identity zero))
    (equivalent_trans (FiniteRatio.add_congr
        (equivalent_trans (FiniteRatio.mul_congr (equivalent_refl _)
            (value_eq_zero_of_leading ((leading_eq_zero_iff q).mpr z) zero))
          (rationalRingLaws.mul_zero _))
        (equivalent_trans (FiniteRatio.mul_congr (equivalent_refl _) slopes)
          (rationalRingLaws.mul_zero _)))
      (rationalRingLaws.add_zero zero)))

end Omega.RatioPolynomial
