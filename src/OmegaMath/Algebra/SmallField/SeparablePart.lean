/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Semiring.Polynomial.SeparableDecomposition
public import OmegaMath.Algebra.SmallField.Field

/-!
Omega original.

Separable parts over the field with two elements. The separable part of a polynomial exists in every
characteristic, but in characteristic two it loses the factors of even multiplicity: for `X²` it is
one, and for `X² (X + 1)` it is `X + 1`. So the hypothesis of characteristic zero cannot be dropped
from the theorem that a polynomial divides a power of its separable part, and not from the one that
computes the separable decomposition.
-/

noncomputable section

@[expose] public section

namespace Omega.F2

open CoeffList (size)
open FieldPolynomial (separablePart separableParts power IsSeparableDecomposition)

/-- The test for zero in the field with two elements. -/
def zeroTest : field.semiring.ZeroTest where
  isZero := fun a => F2.rec .true .false a
  reduce := fun a => a
  isZero_iff := fun a => F2.rec (Iff.intro (fun _ => rfl) (fun _ => rfl))
    (Iff.intro (fun h => Bool.noConfusion h) (fun h => False.elim (zero_ne_one h.symm))) a
  reduce_eqv := fun _ => rfl

/-- The polynomial `X²`. -/
def squareX : List F2 := .cons .zero (.cons .zero (.cons .one .nil))

/-- The polynomial `X² (X + 1)`. -/
def squareXTimes : List F2 := .cons .zero (.cons .zero (.cons .one (.cons .one .nil)))

/-- The separable part of `X²` over the field with two elements is one. -/
theorem separablePart_squareX : Eq (separablePart field zeroTest squareX) field.poly.one := rfl

/-- Over the field with two elements `X²` is not zero and divides no power of its separable part. So
characteristic zero is needed in `FieldPolynomial.divides_power_separablePart`. -/
theorem squareX_not_divides_power : And (Not (field.poly.eqv squareX List.nil))
    (∀ n, Not (field.poly.Divides squareX
      (power field (separablePart field zeroTest squareX) n))) :=
  let l := fieldLaws.poly
  And.intro (fun h => zero_ne_one (h Nat.zero.succ.succ).symm) (fun n h =>
    have unit : field.poly.eqv (power field field.poly.one n) field.poly.one :=
      Nat.rec (motive := fun n => field.poly.eqv (power field field.poly.one n) field.poly.one)
        (l.refl field.poly.one) (fun _ ih => l.trans (l.one_mul _) ih) n
    Nat.noConfusion (Nat.succ.inj ((FieldPolynomial.divides_one_iff zeroTest fieldLaws).mp
      (CommRingOps.Divides.congr l (l.refl squareX) unit h))))

/-- Over the field with two elements the list computed for `X² (X + 1)` is `[X + 1]`. -/
theorem separableParts_squareXTimes : Eq (separableParts field zeroTest squareXTimes)
    (List.cons (List.cons .one (List.cons .one List.nil)) List.nil) := rfl

/-- The polynomial `X² (X + 1)` is not zero, and the list computed for it is not its separable
decomposition. So characteristic zero is needed in
`FieldPolynomial.isSeparableDecomposition_separableParts`. -/
theorem not_isSeparableDecomposition_squareXTimes :
    And (Not (field.poly.eqv squareXTimes List.nil))
      (Not (IsSeparableDecomposition field zeroTest squareXTimes
        (separableParts field zeroTest squareXTimes))) :=
  And.intro (fun h => zero_ne_one (h Nat.zero.succ.succ).symm)
    (fun h => zero_ne_one (h.eqv_powers Nat.zero))

end Omega.F2
