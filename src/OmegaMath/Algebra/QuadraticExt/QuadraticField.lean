/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.QuadraticExt.CayleyMap
public import OmegaMath.Algebra.QuadraticExt.FieldInstances

/-!
Omega original.

A quadratic algebra in which nonzero elements have nonzero norm is a field, with the conjugate
divided by the norm as inverse. The rational algebras of `√2` and of the golden ratio are examples.
-/

noncomputable section

@[expose] public section

namespace Omega

/-- In a field every nonzero element has a multiplicative inverse. -/
theorem FieldOps.Laws.exists_inverse {A : Type} {rel : A → A → Prop} {f : FieldOps A rel}
    (law : f.Laws) (x : A) (h : Not (f.ring.eqv x f.ring.zero)) :
    Exists fun y => f.ring.eqv (f.ring.mul x y) f.ring.one :=
  Exists.intro (f.inv x) (law.mul_inv h)

namespace QuadPoly

variable {A : Type} {rel : A → A → Prop} {b c : A}

/-- The quadratic algebra with the conjugate divided by the norm as inverse. -/
def field (f : FieldOps A rel) : FieldOps (QuadPoly A b c) (Equivalent f.ring) :=
  FieldOps.mk (ring f.ring) (fun z => scale f.ring (f.inv (norm f.ring z)) (conj f.ring z))

/-- A quadratic algebra over a field is a field exactly when its nonzero elements have nonzero
norm. -/
theorem fieldLaws_iff {f : FieldOps A rel} (law : f.Laws) :
    Iff (field (b := b) (c := c) f).Laws
      (∀ z : QuadPoly A b c, Not (Equivalent f.ring z (zero f.ring)) →
        Not (f.ring.eqv (norm f.ring z) f.ring.zero)) :=
  let R := law.ring
  Iff.intro
    (fun h z hz => (isUnit_iff_norm_ne_zero law z).mp (h.exists_inverse z hz))
    (fun h => FieldOps.Laws.mk (ringLaws R)
      (fun e =>
        have hi := law.inv_congr (norm_congr R e)
        have hc := conj_congr R e
        And.intro (R.mul_congr hi hc.left) (R.mul_congr hi hc.right))
      (fun e => law.one_ne_zero e.left)
      (fun hz => mul_scale_conj_eq_one R _ _ (law.mul_inv (h _ hz))))

/-- The rational quadratic algebra is a field exactly when no rational number squares to its
discriminant. -/
theorem rational_fieldLaws_iff_nonsquare {b c : FiniteRatio} :
    Iff (field (b := b) (c := c) rationalField).Laws
      (∀ s : FiniteRatio, Not (s.square.Equivalent (discriminant rationalRing b c))) :=
  (fieldLaws_iff rationalFieldLaws).trans norm_ne_zero_iff_nonsquare

/-- The algebra `ℚ[√2]` is a field. -/
theorem sqrt2_fieldLaws : (field rationalField :
    FieldOps QSqrt2 (Equivalent rationalRing)).Laws :=
  rational_fieldLaws_iff_nonsquare.mpr sqrt2_discriminant_nonsquare

/-- The algebra `ℚ[φ]`, where `φ² = φ + 1`, is a field. -/
theorem phi_fieldLaws : (field rationalField :
    FieldOps QPhi (Equivalent rationalRing)).Laws :=
  rational_fieldLaws_iff_nonsquare.mpr phi_discriminant_nonsquare

end QuadPoly

end Omega
