/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Integral.Polynomial
public import OmegaMath.Calculus.Integral.Additive

/-!
Omega original.

Worked integrals. For `X` the width of the level-`n` enclosure is exactly `(b - a)² / 2 ^ n`, so the
general bound cannot be lowered. For `X²` on `[0, 1]` the first three enclosures are computed. A
cut at `1/3` shows that additivity holds as overlap and not as equality of the intervals.
-/

noncomputable section

@[expose] public section

namespace Omega.Integral.Example

open FiniteRatio (Le Equivalent zero one natDiv dyadic)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Mem Same Ordered Overlap point)
open RatioInterval (same_symm same_trans same_refl)
open RatioPolynomial (value horner antiderivative)

/-- The polynomial `X`. -/
def identity : List FiniteRatio := .cons zero (.cons one .nil)

/-- The polynomial `X²`. -/
def square : List FiniteRatio := .cons zero (.cons zero (.cons one .nil))

/-- Horner's value of `X` at an ordered interval is the interval. -/
theorem horner_identity {I : RatioInterval} (o : Ordered I) : Same (horner identity I) I :=
  have inner : Same ((point one).add (I.mul (point zero))) (point one) :=
    same_trans (RatioInterval.add_comm _ _) (same_trans (RatioInterval.add_congr
      (same_trans (RatioInterval.mul_comm _ _) (RatioInterval.zero_mul I)) (same_refl _))
      (RatioInterval.zero_add _))
  same_trans (RatioInterval.zero_add _) (same_trans
    (RatioInterval.mul_congr (same_refl I) inner)
    (same_trans (RatioInterval.mul_comm _ _) ((RatioInterval.one_mul_iff I).mpr o)))

/-- The level-`n` enclosure of the integral of `X` from `a` to `b` has width exactly
`(b - a)² / 2 ^ n`. The bound `M (b - a)² / 2 ^ n` is therefore attained, with `M = 1`, at every
level and for all endpoints. -/
theorem width_identity {a b : FiniteRatio} (h : Le a b) (n : Nat) :
    And (Equivalent (RatioPolynomial.slopeBound identity ⟨a, b⟩) one)
      (Equivalent (enclosure (horner identity) a b n).width.abs
        (((RatioPolynomial.slopeBound identity ⟨a, b⟩).mul ((b.sub a).mul (b.sub a))).mul (dyadic n))) :=
  let M := RatioPolynomial.slopeBound identity ⟨a, b⟩
  let K : RatioInterval := ⟨a, b⟩
  have inner : Equivalent (horner (.cons one .nil) K).magnitude one :=
    have e : Same (horner (.cons one .nil) K) (point one) :=
      same_trans (RatioInterval.add_comm _ _) (same_trans (RatioInterval.add_congr
        (same_trans (RatioInterval.mul_comm _ _) (RatioInterval.zero_mul K)) (same_refl _))
        (RatioInterval.zero_add _))
    have abs_one := FiniteRatio.abs_of_nonneg FiniteRatio.zero_le_one
    equivalent_trans (FiniteRatio.max_congr
        (equivalent_trans (FiniteRatio.abs_congr e.left) abs_one)
        (equivalent_trans (FiniteRatio.abs_congr e.right) abs_one)) (equivalent_refl one)
  have unit : Equivalent M one :=
    RatioPolynomial.ratiosLaws.trans
      (RatioPolynomial.ratiosLaws.add_of_left_zero
        (RatioPolynomial.ratiosLaws.mul_of_right_zero _
          (RatioPolynomial.ratiosLaws.add_of_left_zero
            (RatioPolynomial.ratiosLaws.mul_of_right_zero _ (equivalent_refl zero)) _)) _) inner
  And.intro unit (abs_width_enclosure_eq_factor (polynomialMap identity ⟨a, b⟩) h
    (RatioInterval.inside_refl _) (fun _ o _ =>
      have e := horner_identity o
      equivalent_trans (FiniteRatio.add_congr e.right (FiniteRatio.neg_congr e.left))
        (equivalent_symm (equivalent_trans (FiniteRatio.mul_congr unit (equivalent_refl _))
          (FiniteRatio.one_mul _)))) n)

/-- The natural number three. -/
abbrev three : Nat := Nat.one.succ.succ
/-- The natural number eight. -/
abbrev eight : Nat := Nat.one.succ.pow three
/-- The natural number seven. -/
abbrev seven : Nat := eight.pred
/-- The natural number nine. -/
abbrev nine : Nat := eight.succ

/-- For `X²` from `0` to `1` the first three enclosures are `[0, 1]`, `[1/8, 5/8]` and
`[7/32, 15/32]`, and the antiderivative gives `1/3`, which lies in all of them. -/
theorem square_example :
    let I := enclosure (horner square) zero one
    let x := (value (antiderivative square) one).sub (value (antiderivative square) zero)
    And (And (Same (I Nat.zero) ⟨zero, one⟩)
        (And (Same (I Nat.one) ⟨natDiv Nat.one eight, natDiv three.succ.succ eight⟩)
          (Same (I Nat.one.succ)
            ⟨natDiv seven (eight.mul three.succ),
              natDiv (eight.add seven) (eight.mul three.succ)⟩)))
      (And (Equivalent x (natDiv Nat.one three)) (∀ n, Mem x (I n))) :=
  And.intro (And.intro (And.intro rfl rfl) (And.intro (And.intro rfl rfl) (And.intro rfl rfl)))
    (And.intro rfl (antiderivative_mem_enclosure_horner square zero one))

/-- The integral of `X` from `0` to `1`, cut at `1/3`: at level zero the enclosure over `[0, 1]` is
`[0, 1]`, while the sum of the enclosures over the two parts is `[2/9, 7/9]`. The intervals overlap
and are not equal, so additivity cannot be stated as equality of the enclosures. -/
theorem cut_example :
    let c := natDiv Nat.one three
    let whole := enclosure (horner identity) zero one Nat.zero
    let parts := (enclosure (horner identity) zero c Nat.zero).add
      (enclosure (horner identity) c one Nat.zero)
    And (And (Same whole ⟨zero, one⟩)
        (Same parts ⟨natDiv Nat.one.succ nine, natDiv seven nine⟩))
      (And (Overlap whole parts) (Not (Same whole parts))) :=
  have e : Same (enclosure (horner identity) zero one Nat.zero) ⟨zero, one⟩ := And.intro rfl rfl
  have g : Same ((enclosure (horner identity) zero (natDiv Nat.one three) Nat.zero).add
      (enclosure (horner identity) (natDiv Nat.one three) one Nat.zero))
      ⟨natDiv Nat.one.succ nine, natDiv seven nine⟩ := And.intro rfl rfl
  have pos : FiniteRatio.Lt zero (natDiv Nat.one.succ nine) :=
    FiniteRatio.natDiv_pos (Nat.zero_lt_succ _) nine
  have small : Le (natDiv Nat.one three) one := (FiniteRatio.natDiv_le_iff
    (m := Nat.one) (n := three) (m' := Nat.one) (n' := Nat.one) (Nat.zero_lt_succ _)
    (Nat.zero_lt_succ _)).mpr (Nat.le_add_left Nat.one Nat.one.succ)
  And.intro (And.intro e g) (And.intro
    (overlap_enclosure_cut (polynomialMap identity ⟨zero, one⟩)
      (FiniteRatio.natDiv_nonneg Nat.one three) small (RatioInterval.inside_refl _)
      Nat.zero Nat.zero Nat.zero)
    (fun s => FiniteRatio.ne_zero_of_pos pos
      (equivalent_trans (equivalent_symm g.left)
        (equivalent_trans (equivalent_symm s.left) e.left))))

end Omega.Integral.Example
