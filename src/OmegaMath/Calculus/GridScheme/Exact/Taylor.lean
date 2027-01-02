/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.GridScheme.Exact.Near
public import OmegaMath.Calculus.GridScheme.TaylorBound

/-!
Omega original.

Taylor bounds for real samples. The value of a solution one step away and its Taylor coefficients
are real numbers. Rational approximations of them within `ε` satisfy the rational Taylor bound with
an error that is larger by at most `ε (2 + h + h² + h³)`.
-/

noncomputable section

@[expose] public section

namespace Omega.GridScheme

open Omega.Polynomial (Variables prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans add_congr mul_congr)
open FiniteRatio (le_refl le_trans le_congr add_le_add le_of_equivalent ge_of_equivalent)
open FiniteRatio (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)
open RatioInterval.Sequence (RealNumber)
open RatioInterval.Sequence.RealNumber (Near Equal ring ringLaws ofRatio)

/-- The real number `y` differs from the value at `h` of the cubic with the real coefficients `c₀`,
`c₁`, `c₂`, `c₃` by at most `E`. -/
def TaylorNear (h E : FiniteRatio) (c₀ c₁ c₂ c₃ y : RealNumber) : Prop :=
  Near (ring.sub y (ring.add (ring.add (ring.add c₀ (ring.mul c₁ (ofRatio h))) (ring.mul c₂ (ofRatio
      (h.mul h)))) (ring.mul c₃ (ofRatio ((h.mul h).mul h))))) zero E

/-- The Taylor bound respects equality of the real numbers and of the error. -/
theorem TaylorNear.congr {h E E' : FiniteRatio} {c₀ c₁ c₂ c₃ y c₀' c₁' c₂' c₃' y' : RealNumber}
    (bound : TaylorNear h E c₀ c₁ c₂ c₃ y) (e₀ : Equal c₀ c₀') (e₁ : Equal c₁ c₁')
    (e₂ : Equal c₂ c₂') (e₃ : Equal c₃ c₃') (e : Equal y y') (size : Equivalent E E') :
    TaylorNear h E' c₀' c₁' c₂' c₃' y' :=
  have scaled {a b : RealNumber} (f : Equal a b) (t : FiniteRatio) :
      Equal (ring.mul a (ofRatio t)) (ring.mul b (ofRatio t)) :=
    ringLaws.mul_congr f (ringLaws.refl (ofRatio t))
  (Near.congr bound (ringLaws.add_congr e (ringLaws.neg_congr (ringLaws.add_congr
    (ringLaws.add_congr (ringLaws.add_congr e₀ (scaled e₁ _)) (scaled e₂ _))
    (scaled e₃ _))))).same (equivalent_refl zero) size

/-- The factor of the error `ε` of the approximations in the Taylor bound of fourth order. -/
def taylorWeight (h : FiniteRatio) : FiniteRatio := ((((one.add one).add h).add (h.mul h)).add
    ((h.mul h).mul h))

/-- The factor is nonnegative for `h ≥ 0`. -/
theorem taylorWeight_nonneg {h : FiniteRatio} (hh : Le zero h) : Le zero (taylorWeight h) :=
  add_nonneg (add_nonneg (add_nonneg (ofNat_nonneg Nat.one.succ) hh) (mul_nonneg hh hh))
    (mul_nonneg (mul_nonneg hh hh) hh)

/-- **Rational approximations of a real Taylor bound.** Numbers within `ε` of the real coefficients
and of the real value satisfy the Taylor bound with the error `E + ε (2 + h + h² + h³)`, at the
distance `t = h` and at the distance `t = -h`. -/
theorem TaylorNear.rational {t h E ε c₀' c₁' c₂' c₃' y' : FiniteRatio}
    {c₀ c₁ c₂ c₃ y : RealNumber} (bound : TaylorNear t E c₀ c₁ c₂ c₃ y) (ht : Le t.abs h)
    (n₀ : Near c₀ c₀' ε) (n₁ : Near c₁ c₁' ε) (n₂ : Near c₂ c₂' ε) (n₃ : Near c₃ c₃' ε)
    (n : Near y y' ε) : TaylorAhead t (E.add ((taylorWeight h).mul ε)) c₀' c₁' c₂' c₃' y' :=
  have square : Le (t.mul t).abs (h.mul h) := abs_mul_le_mul ht ht
  abs_le_congr
    (prove rationalRing rationalRingLaws (.cons y' (.cons c₀' (.cons c₁' (.cons t (.cons c₂' (.cons
        c₃' (Variables.nil rationalRing))))))) (.sub (.sub e0 (.add (.add (.add e1 (.mul e2 e3))
        (.mul e4 (.mul e3 e3))) (.mul e5 (.mul (.mul e3 e3) e3)))) .zero) (.sub e0
        (.add (.add (.add e1 (.mul e2 e3)) (.mul e4 (.mul e3 e3))) (.mul e5 (.mul (.mul e3 e3)
        e3)))) rfl)
    (le_trans ((n.sub (((n₀.add (n₁.scale ht)).add (n₂.scale square)).add
        (n₃.scale (abs_mul_le_mul square ht)))).distance bound)
      (le_of_equivalent
        (prove rationalRing rationalRingLaws (.cons ε (.cons h (.cons E (Variables.nil
            rationalRing)))) (.add (.add e0 (.add (.add (.add e0 (.mul e0 e1)) (.mul e0 (.mul e1
            e1))) (.mul e0 (.mul (.mul e1 e1) e1)))) e2) (.add e2 (.mul (.add (.add (.add (.add .one
            .one) e1) (.mul e1 e1)) (.mul (.mul e1 e1) e1)) e0)) rfl)))

/-- The absolute value of `h ≥ 0` and of `-h` is at most `h`. -/
theorem abs_step_le {h : FiniteRatio} (hh : Le zero h) : And (Le h.abs h) (Le h.neg.abs h) :=
  have e : Le h.abs h := le_of_equivalent (FiniteRatio.abs_of_nonneg hh)
  And.intro e (abs_neg_le e)

end Omega.GridScheme
