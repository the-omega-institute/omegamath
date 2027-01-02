/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.GridScheme.Exact.Flow
public import OmegaMath.Calculus.GridScheme.Exact.Wave

/-!
Omega original.

Rational samples are real samples with the same constants. The error bounds for real samples, with
their terms for rounding, therefore apply to every solution with rational values.
-/

noncomputable section

@[expose] public section

namespace Omega.GridScheme

open Omega.Polynomial (Variables prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one ofNat)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans add_congr mul_congr)
open FiniteRatio (le_refl le_trans le_congr add_le_add le_of_equivalent ge_of_equivalent)
open RatioInterval.Sequence (RealNumber)
open RatioInterval.Sequence.RealNumber (Near ring ofRatio near_ofRatio)

variable {h k T P Q K F N : FiniteRatio} {v p : Nat → Int → FiniteRatio}

/-- A bound for the absolute value of a rational approximation with the error zero. -/
theorem near_zero_of_exact {x : RealNumber} {c e E : FiniteRatio} (n : Near x c e)
    (he : Equivalent e zero) (bound : Le c.abs E) : Near x zero E :=
  (n.move (abs_le_congr (prove rationalRing rationalRingLaws (.cons c (Variables.nil rationalRing))
      e0 (.sub e0 .zero) rfl) bound)).same (equivalent_refl zero)
    (eqv_of_certificate he (prove rationalRing rationalRingLaws (.cons e (.cons E (Variables.nil
        rationalRing))) (.add (.add e0 e1) .zero) (.add e1 e0) rfl))

/-- A rational Taylor bound is a Taylor bound for the same numbers as real numbers. -/
theorem TaylorAhead.real {t E c₀ c₁ c₂ c₃ y : FiniteRatio} (bound : TaylorAhead t E c₀ c₁ c₂ c₃ y) :
    TaylorNear t E (ofRatio c₀) (ofRatio c₁) (ofRatio c₂) (ofRatio c₃) (ofRatio y) :=
  let a := t.abs
  have ht : Le t.abs a := le_refl a
  near_zero_of_exact ((near_ofRatio y).sub ((((near_ofRatio c₀).add
      ((near_ofRatio c₁).scale ht)).add ((near_ofRatio c₂).scale (abs_mul_le_mul ht ht))).add
      ((near_ofRatio c₃).scale (abs_mul_le_mul (abs_mul_le_mul ht ht) ht))))
    (prove rationalRing rationalRingLaws (.cons a (Variables.nil rationalRing)) (.add .zero
        (.add (.add (.add .zero (.mul .zero e0)) (.mul .zero (.mul e0 e0))) (.mul .zero
        (.mul (.mul e0 e0) e0)))) .zero rfl) bound

/-- **Rational samples of a semilinear wave equation are real samples.** -/
theorem WaveSamples.real {f : Nat → Int → FiniteRatio → FiniteRatio}
    {p q : Nat → Int → Nat → FiniteRatio} (d : WaveSamples h T P Q K f v p q) :
    RealWaveSamples h T P Q K (fun n i => ofRatio (v n i)) (fun n i => ofRatio (f n i (v n i)))
      (fun n i l => ofRatio (p n i l)) (fun n i l => ofRatio (q n i l)) where
  later n hn i := (d.later n hn i).real
  earlier n hn i := (d.earlier n hn i).real
  right n hn i := (d.place n hn i).left.real
  left n hn i := (d.place n hn i).right.real
  equation n hn i := near_zero_of_exact
    (((near_ofRatio _).add (near_ofRatio _)).sub
      (((near_ofRatio _).add (near_ofRatio _)).add (near_ofRatio _)))
    (prove rationalRing rationalRingLaws (Variables.nil rationalRing) (.add (.add .zero .zero)
        (.add (.add .zero .zero) .zero)) .zero rfl) (d.equation n hn i)

/-- **Rational samples of the curvature flow are real samples.** -/
theorem CurvatureSamples.real {q : Nat → Int → Nat → FiniteRatio} (hk : Le zero k)
    (d : CurvatureSamples h k T P Q K F N v p q) :
    RealCurvatureSamples h k T P Q K F N (fun n i => ofRatio (v n i)) (fun n i => ofRatio (p n i))
      (fun n i l => ofRatio (q n i l)) where
  later n hn i := near_zero_of_exact ((near_ofRatio _).sub ((near_ofRatio _).add
      ((near_ofRatio _).scale (le_of_equivalent (FiniteRatio.abs_of_nonneg hk)))))
    (prove rationalRing rationalRingLaws (.cons k (Variables.nil rationalRing)) (.add .zero
        (.add .zero (.mul .zero e0))) .zero rfl) (d.later n hn i)
  right n hn i := (d.place n hn i).left.real
  left n hn i := (d.place n hn i).right.real
  equation n hn i :=
    let b := q n i Nat.one
    let x := p n i
    near_zero_of_exact (((near_ofRatio x).mul ((near_ofRatio one).add
        ((near_ofRatio b).mul (near_ofRatio b)))).sub ((near_ofRatio _).add (near_ofRatio _)))
      (prove rationalRing rationalRingLaws (.cons x.abs (.cons b.abs (.cons (one.add (b.mul b)).abs
          (Variables.nil rationalRing)))) (.add (.add (.add (.mul e0 (.add .zero
          (.add (.add (.mul e1 .zero) (.mul e1 .zero)) (.mul .zero .zero)))) (.mul e2 .zero))
          (.mul .zero (.add .zero (.add (.add (.mul e1 .zero) (.mul e1 .zero)) (.mul .zero
          .zero))))) (.add .zero .zero)) .zero rfl) (d.equation n hn i)
  second n hn i := near_zero_of_exact (near_ofRatio _) (equivalent_refl zero) (d.second n hn i)
  third n hn i := near_zero_of_exact (near_ofRatio _) (equivalent_refl zero) (d.third n hn i)

end Omega.GridScheme
