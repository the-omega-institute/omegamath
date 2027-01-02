/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Matrix.OrthogonalColumns
public import OmegaMath.Arithmetic.RatioInterval.Sequence.RealOrder
public import OmegaMath.Arithmetic.RootIsolation.Symmetric.TraceForm

/-!
Omega original.

Inner products of real vectors for positive rational weights. The inner product of a vector with
itself is at least zero. It is zero only for the zero vector, and it is positive if and only if an
entry of the vector is smaller or greater than zero.
-/

noncomputable section

@[expose] public section

namespace Omega.RationalMatrix

open RatioInterval.Sequence (RealNumber Precedes atMost_iff_not_precedes)
open RatioInterval.Sequence.RealNumber (ofRatio ring ringLaws ofRatio_isHom Equal AtMost
  atMost_ofRatio_iff atMost_zero_mul atMost_zero_square atMost_zero_sum atMost_sum equal_zero_of_sum
  precedes_zero_mul precedes_zero_square equal_zero_of_square precedes_of_precedes_of_atMost
  exists_precedes_of_sum nonzero_of_precedes_zero_mul)
open RangeMatrix (weightedDot IsDefinite)

/-- Rational weights as real numbers. -/
def realWeights (w : Nat → FiniteRatio) (i : Nat) : RealNumber := ofRatio (w i)

/-- One of the first `n` entries of the vector is smaller or greater than zero. -/
def HasNonzeroEntry (n : Nat) (v : Nat → RealNumber) : Prop :=
  Exists fun i => And (Nat.lt i n)
    (Or (Precedes (v i).val ring.zero.val) (Precedes ring.zero.val (v i).val))

section

variable {n : Nat} {w : Nat → FiniteRatio} (pos : PositiveWeights n w)
include pos

private theorem atMost_zero_term (v : Nat → RealNumber) {i : Nat} (hi : Nat.lt i n) :
    AtMost ring.zero (ring.mul (realWeights w i) (ring.mul (v i) (v i))) :=
  atMost_zero_mul (atMost_ofRatio_iff.mpr (FiniteRatio.le_of_lt (pos i hi)))
    (atMost_zero_square (v i))

/-- The inner product of a real vector with itself is at least zero. -/
theorem atMost_zero_weightedDot_self (v : Nat → RealNumber) :
    AtMost ring.zero (weightedDot ring n (realWeights w) v v) :=
  atMost_zero_sum n (fun _ hi => atMost_zero_term pos v hi)

/-- Only real vectors whose first `n` entries are zero have the inner product zero with
themselves. -/
theorem isDefinite_realWeights : IsDefinite ring n (realWeights w) := fun v e i hi =>
  have z : Equal (ring.mul (realWeights w i) (ring.mul (v i) (v i))) ring.zero :=
    equal_zero_of_sum n (fun _ hi => atMost_zero_term pos v hi) e hi
  have inverse : Equal (ring.mul (ofRatio (w i).inv) (realWeights w i)) ring.one :=
    ringLaws.trans (ringLaws.symm (ofRatio_isHom.map_mul _ _)) (ofRatio_isHom.congr
      (rationalRingLaws.trans (rationalRingLaws.mul_comm _ _)
        (FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos (pos i hi)))))
  equal_zero_of_square (ringLaws.trans (ringLaws.symm (ringLaws.one_mul _))
    (ringLaws.trans (ringLaws.mul_congr (ringLaws.symm inverse) (ringLaws.refl _))
      (ringLaws.trans (ringLaws.mul_assoc _ _ _)
        (ringLaws.toCommSemiringLaws.mul_of_right_zero _ z))))

/-- The inner product of a real vector with itself is positive if and only if one of the first `n`
entries is smaller or greater than zero. -/
theorem precedes_weightedDot_self_iff (v : Nat → RealNumber) :
    Iff (Precedes ring.zero.val (weightedDot ring n (realWeights w) v v).val)
      (HasNonzeroEntry n v) :=
  Iff.intro
    (fun h => (exists_precedes_of_sum n h).elim (fun i hi => ⟨i, hi.left,
      (nonzero_of_precedes_zero_mul hi.right).elim
        (fun l => False.elim (atMost_iff_not_precedes.mp (atMost_zero_square (v i)) l))
        nonzero_of_precedes_zero_mul⟩))
    (fun h => h.elim (fun i hi => precedes_of_precedes_of_atMost
      (precedes_zero_mul (x := realWeights w i) (y := ring.mul (v i) (v i))
        ⟨Nat.zero, pos i hi.left⟩ (precedes_zero_square hi.right))
      (atMost_sum n (fun _ hi => atMost_zero_term pos v hi) hi.left)))

end

end Omega.RationalMatrix
