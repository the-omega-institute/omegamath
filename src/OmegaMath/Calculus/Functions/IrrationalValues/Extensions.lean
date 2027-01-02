/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Functions.IrrationalValues.Exponential
public import OmegaMath.Calculus.Integral.Stream.Rational

/-!
Omega original.

The exponential function, the sine and the cosine take irrational values at every rational point
except zero, so on an interval with a point other than zero they do not take rational values at all
rational points. A single interval extension has a rational value at every rational point. Hence it
has the values of one of these functions exactly when the domain is the single point zero.
-/

noncomputable section

@[expose] public section

namespace Omega.Integral.StreamExtension

open FiniteRatio (Le Lt Equivalent zero one)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Inside Ordered point inside_trans)
open RatioInterval.Sequence (Irrational const point_congr)

variable {D : RatioInterval}

/-! ### A function that is irrational at all rational points except one -/

section OnePoint

variable (F : StreamExtension D) {c : FiniteRatio}
  (irrational : ∀ x, Inside (point x) D → Not (Equivalent x c) → Irrational (F.value x))
include irrational

/-- On an interval of positive length there is a rational point with an irrational value. -/
theorem exists_irrational_of_lt (h : Lt D.lower D.upper) :
    Exists fun x : FiniteRatio => And (Inside (point x) D) (Irrational (F.value x)) :=
  have low : Inside (point D.lower) D := And.intro (FiniteRatio.le_refl _) h.left
  have high : Inside (point D.upper) D := And.intro h.left (FiniteRatio.le_refl _)
  (FiniteRatio.equivalent_or_not D.lower c).elim
    (fun e => Exists.intro D.upper (And.intro high (irrational _ high (fun e' =>
      h.right (equivalent_trans e (equivalent_symm e'))))))
    (fun n => Exists.intro D.lower (And.intro low (irrational _ low n)))

/-- It is impossible that on an interval of positive length every rational point has a rational
value. -/
theorem not_rational_values_of_lt (h : Lt D.lower D.upper) :
    Not (∀ x, Inside (point x) D → Exists fun r : FiniteRatio =>
      RatioInterval.Sequence.Overlap (F.value x) (const r)) := fun all =>
  (F.exists_irrational_of_lt irrational h).elim (fun x hx =>
    (all x hx.left).elim (fun r hr => hx.right.not_overlap r hr))

/-- If the value at `c` is the rational number `v`, an interval extension has the values of the
function at the rational points of an ordered interval exactly when the interval is the point
`c`. -/
theorem extension_iff_point {v : FiniteRatio}
    (value : ∀ (_ : Inside (point c) D) (n : Nat), Inside (point v) (F.value c n))
    (o : Ordered D) :
    Iff (Exists (fun G : Extension D => ∀ x, Inside (point x) D →
        RatioInterval.Sequence.Overlap (F.value x) ((ofExtension G).value x)))
      (And (Equivalent D.lower c) (Equivalent D.upper c)) :=
  have only {x : FiniteRatio} (hx : Inside (point x) D)
      (e : Exists (fun G : Extension D => ∀ x, Inside (point x) D →
        RatioInterval.Sequence.Overlap (F.value x) ((ofExtension G).value x))) :
      Equivalent x c :=
    (FiniteRatio.equivalent_or_not x c).elim (fun h => h) (fun h => e.elim (fun G hG =>
      (F.not_extension_of_irrational hx (irrational x hx h).not_overlap G (hG x hx)).elim))
  Iff.intro
    (fun e => And.intro (only (And.intro (FiniteRatio.le_refl _) o) e)
      (only (And.intro o (FiniteRatio.le_refl _)) e))
    (fun e => F.exists_extension_iff.mpr (Exists.intro (fun _ => v) (fun x hx n =>
      have same : Equivalent c x := FiniteRatio.le_antisymm
        (FiniteRatio.le_trans (FiniteRatio.ge_of_equivalent e.left) hx.left)
        (FiniteRatio.le_trans hx.right (FiniteRatio.le_of_equivalent e.right))
      have hc : Inside (point c) D :=
        inside_trans (RatioInterval.inside_of_same (point_congr same)) hx
      inside_trans (value hc n) (RatioInterval.inside_of_same (F.value_congr hc same n)))))

/-- On an interval of positive length no interval extension has the values of the function at the
rational points. -/
theorem not_extension_of_lt (h : Lt D.lower D.upper) :
    Not (Exists (fun G : Extension D => ∀ x, Inside (point x) D →
      RatioInterval.Sequence.Overlap (F.value x) ((ofExtension G).value x))) := fun e =>
  (F.exists_irrational_of_lt irrational h).elim (fun x hx => e.elim (fun G hG =>
    F.not_extension_of_irrational hx.left hx.right.not_overlap G (hG x hx.left)))

end OnePoint

end Omega.Integral.StreamExtension

namespace Omega.PowerSeries

open FiniteRatio (Le Lt Equivalent zero one)
open RatioInterval (Mem Inside Ordered point)
open RatioInterval.Sequence (Irrational const)
open Integral (Extension StreamExtension)

variable {D : RatioInterval}

private theorem inside_value {F : StreamExtension D} {c v : FiniteRatio}
    (m : ∀ (_ : Inside (point c) D) (n : Nat), Mem v (F.value c n)) (h : Inside (point c) D)
    (n : Nat) : Inside (point v) (F.value c n) :=
  (RatioInterval.mem_iff_of_ordered (F.ordered_value h n)).mp (m h n)

/-! ### The exponential function -/

/-- On no rational interval of positive length does the exponential function take a rational value
at every rational point. -/
theorem exp_not_rational_values (h : Lt D.lower D.upper) :
    Not (∀ x, Inside (point x) D → Exists fun r : FiniteRatio =>
      RatioInterval.Sequence.Overlap ((exp D).value x) (const r)) :=
  (exp D).not_rational_values_of_lt (fun _ hx => (exp_irrational_iff hx).mpr) h

/-- On an interval of positive length no interval extension has the values of the exponential
function at the rational points. -/
theorem exp_not_extension (h : Lt D.lower D.upper) :
    Not (Exists (fun G : Extension D => ∀ x, Inside (point x) D →
      RatioInterval.Sequence.Overlap ((exp D).value x)
        ((StreamExtension.ofExtension G).value x))) :=
  (exp D).not_extension_of_lt (fun _ hx => (exp_irrational_iff hx).mpr) h

/-- An interval extension has the values of the exponential function at the rational points of an
ordered interval exactly when the interval is the point zero. -/
theorem exp_extension_iff (o : Ordered D) :
    Iff (Exists (fun G : Extension D => ∀ x, Inside (point x) D →
        RatioInterval.Sequence.Overlap ((exp D).value x) ((StreamExtension.ofExtension G).value x)))
      (And (Equivalent D.lower zero) (Equivalent D.upper zero)) :=
  (exp D).extension_iff_point (fun _ hx => (exp_irrational_iff hx).mpr)
    (inside_value (fun h => one_mem_exp_zero h)) o

/-! ### The sine -/

/-- On no rational interval of positive length does the sine take a rational value at every rational
point. -/
theorem sin_not_rational_values (h : Lt D.lower D.upper) :
    Not (∀ x, Inside (point x) D → Exists fun r : FiniteRatio =>
      RatioInterval.Sequence.Overlap ((sin D).value x) (const r)) :=
  (sin D).not_rational_values_of_lt (fun _ hx => (sin_irrational_iff hx).mpr) h

/-- On an interval of positive length no interval extension has the values of the sine at the
rational points. -/
theorem sin_not_extension (h : Lt D.lower D.upper) :
    Not (Exists (fun G : Extension D => ∀ x, Inside (point x) D →
      RatioInterval.Sequence.Overlap ((sin D).value x)
        ((StreamExtension.ofExtension G).value x))) :=
  (sin D).not_extension_of_lt (fun _ hx => (sin_irrational_iff hx).mpr) h

/-- An interval extension has the values of the sine at the rational points of an ordered interval
exactly when the interval is the point zero. -/
theorem sin_extension_iff (o : Ordered D) :
    Iff (Exists (fun G : Extension D => ∀ x, Inside (point x) D →
        RatioInterval.Sequence.Overlap ((sin D).value x) ((StreamExtension.ofExtension G).value x)))
      (And (Equivalent D.lower zero) (Equivalent D.upper zero)) :=
  (sin D).extension_iff_point (fun _ hx => (sin_irrational_iff hx).mpr)
    (inside_value (fun h => zero_mem_sin_zero h)) o

/-! ### The cosine -/

/-- On no rational interval of positive length does the cosine take a rational value at every
rational point. -/
theorem cos_not_rational_values (h : Lt D.lower D.upper) :
    Not (∀ x, Inside (point x) D → Exists fun r : FiniteRatio =>
      RatioInterval.Sequence.Overlap ((cos D).value x) (const r)) :=
  (cos D).not_rational_values_of_lt (fun _ hx => (cos_irrational_iff hx).mpr) h

/-- On an interval of positive length no interval extension has the values of the cosine at the
rational points. -/
theorem cos_not_extension (h : Lt D.lower D.upper) :
    Not (Exists (fun G : Extension D => ∀ x, Inside (point x) D →
      RatioInterval.Sequence.Overlap ((cos D).value x)
        ((StreamExtension.ofExtension G).value x))) :=
  (cos D).not_extension_of_lt (fun _ hx => (cos_irrational_iff hx).mpr) h

/-- An interval extension has the values of the cosine at the rational points of an ordered interval
exactly when the interval is the point zero. -/
theorem cos_extension_iff (o : Ordered D) :
    Iff (Exists (fun G : Extension D => ∀ x, Inside (point x) D →
        RatioInterval.Sequence.Overlap ((cos D).value x) ((StreamExtension.ofExtension G).value x)))
      (And (Equivalent D.lower zero) (Equivalent D.upper zero)) :=
  (cos D).extension_iff_point (fun _ hx => (cos_irrational_iff hx).mpr)
    (inside_value (fun h => one_mem_cos_zero h)) o

end Omega.PowerSeries
