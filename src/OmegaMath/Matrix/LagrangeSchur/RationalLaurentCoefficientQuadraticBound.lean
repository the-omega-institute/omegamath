/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import all OmegaInit.Data.Int.Lemmas
public import OmegaMath.Algebra.BigOperators.BinomialSquareSum
public import OmegaMath.Matrix.LagrangeSchur.RationalLaurentPositivity

/-!
Omega original.

The actual central constant C=choose(2k,k)-1 satisfies 4C>=5k^2 for k=n+2.
At k=2 the defect is exactly zero. At k>=3, three distinct retained positions
0,1,k-1 contribute 1,k^2,k^2 to the proved drop-last square sum.
No unimodality, order on coefficients, or new numeric carrier is used.
-/

noncomputable section
@[expose] public section

namespace Omega.LagrangeSchur.RationalLaurentCoefficientQuadraticBound

open Polynomial

private theorem sum_squares_nonnegative (f : Nat → Int) (count : Nat) :
    Int.NonNeg (sumRange Int.zero Int.add (fun j => Int.square (f j)) count) :=
  Nat.rec (motive := fun count =>
    Int.NonNeg (sumRange Int.zero Int.add (fun j => Int.square (f j)) count))
    (Int.NonNeg.mk Nat.zero)
    (fun j ih => Int.nonneg_add ih (Int.square_nonneg (f j))) count

/-- The k>=3 decomposition, with no overlap among the three distinguished terms. -/
private theorem three_term_decomposition (n : Nat) :
    let k := n.succ.succ.succ
    let middle := sumRange Int.zero Int.add
      (fun j => Int.square (BinomialSquareSum.c k j.succ.succ)) n
    Eq (RationalLaurentPositivity.coefficientBound k).num
      (Int.one.add
        (((Int.one.add Int.one).mul (Int.square (Int.ofNat k))).add middle)) :=
  let k := n.succ.succ.succ
  let f := fun j => Int.square (BinomialSquareSum.c k j)
  let middle := sumRange Int.zero Int.add (fun j => f j.succ.succ) n
  let lower := sumRange Int.zero Int.add f n.succ.succ
  let x := Int.square (Int.ofNat k)
  have first : Eq (f Nat.zero) Int.one :=
    (congrArg (fun count : Nat => Int.square (Int.ofNat count))
      (Nat.choose_zero_right k)).trans (Int.mul_one Int.one)
  have second : Eq (f Nat.zero.succ) x :=
    congrArg Int.square (BinomialSquareSum.coefficient_one k)
  have last : Eq (f n.succ.succ) x :=
    congrArg Int.square (BinomialSquareSum.coefficient_before_diagonal n.succ.succ)
  have tailSplit :
      Eq (sumRange Int.zero Int.add (fun j => f j.succ) n.succ) (x.add middle) :=
    (RangeRing.sum_succ_head intRing intRingLaws (fun j => f j.succ) n).trans
      (Eq.map₂ Int.add second rfl)
  have lowerSplit : Eq lower (Int.one.add (x.add middle)) :=
    (RangeRing.sum_succ_head intRing intRingLaws f n.succ).trans
      (Eq.map₂ Int.add first tailSplit)
  have whole : Eq (RationalLaurentPositivity.coefficientBound k).num
      ((Int.one.add (x.add middle)).add x) :=
    (BinomialSquareSum.sum_square_drop_last k).symm.trans
      (Eq.map₂ Int.add lowerSplit last)
  let vars := Variables.cons x (.cons middle (Variables.nil intRing))
  whole.trans
    (prove intRing intRingLaws vars (.add (.add .one (.add e0 e1)) e0)
      (.add .one (.add (.mul .two e0) e1)) rfl)

private theorem gap_at_three_or_more (n : Nat) :
    let k := n.succ.succ.succ
    Int.NonNeg
      (((Int.ofNat Nat.zero.succ.succ.succ.succ).mul
        (RationalLaurentPositivity.coefficientBound k).num).sub
        ((Int.ofNat Nat.zero.succ.succ.succ.succ.succ).mul (Int.square (Int.ofNat k)))) :=
  let k := n.succ.succ.succ
  let x := Int.square (Int.ofNat k)
  let middle := sumRange Int.zero Int.add
    (fun j => Int.square (BinomialSquareSum.c k j.succ.succ)) n
  let four := Int.ofNat Nat.zero.succ.succ.succ.succ
  let five := Int.ofNat Nat.zero.succ.succ.succ.succ.succ
  let three := Int.ofNat Nat.zero.succ.succ.succ
  have middleNonnegative : Int.NonNeg middle :=
    sum_squares_nonnegative (fun j => BinomialSquareSum.c k j.succ.succ) n
  have positiveExpression : Int.NonNeg ((four.add (three.mul x)).add (four.mul middle)) :=
    Int.nonneg_add
      (Int.nonneg_add (Int.NonNeg.mk Nat.zero.succ.succ.succ.succ)
        (Int.nonneg_mul (Int.NonNeg.mk Nat.zero.succ.succ.succ) (Int.square_nonneg (Int.ofNat k))))
      (Int.nonneg_mul (Int.NonNeg.mk Nat.zero.succ.succ.succ.succ) middleNonnegative)
  have identity :
      Eq ((four.mul (RationalLaurentPositivity.coefficientBound k).num).sub (five.mul x))
        ((four.add (three.mul x)).add (four.mul middle)) :=
    let vars := Variables.cons x (.cons middle (Variables.nil intRing))
    (congrArg (fun c : Int => (four.mul c).sub (five.mul x))
      (three_term_decomposition n)).trans
      (prove intRing intRingLaws vars
        (.sub (.mul (Expr.add .two .two) (.add .one (.add (.mul .two e0) e1)))
          (.mul (Expr.add (Expr.add .two .two) .one) e0))
        (.add (.add (Expr.add .two .two) (.mul (Expr.add .two .one) e0))
          (.mul (Expr.add .two .two) e1)) rfl)
  Eq.subst (motive := Int.NonNeg) identity.symm positiveExpression

private theorem gap_at_two :
    let k := Nat.zero.succ.succ
    Int.NonNeg
      (((Int.ofNat Nat.zero.succ.succ.succ.succ).mul
        (RationalLaurentPositivity.coefficientBound k).num).sub
        ((Int.ofNat Nat.zero.succ.succ.succ.succ.succ).mul (Int.square (Int.ofNat k)))) :=
  let k := Nat.zero.succ.succ
  let four := Int.ofNat Nat.zero.succ.succ.succ.succ
  let five := Int.ofNat Nat.zero.succ.succ.succ.succ.succ
  let x := Int.square (Int.ofNat k)
  have first : Eq (BinomialSquareSum.c k Nat.zero) Int.one :=
    congrArg Int.ofNat (Nat.choose_zero_right k)
  have small : Eq (RationalLaurentPositivity.coefficientBound k).num
      ((Int.zero.add (Int.square Int.one)).add x) :=
    (BinomialSquareSum.sum_square_drop_last k).symm.trans
      (Eq.map₂ Int.add
        (congrArg (fun a : Int => Int.zero.add (Int.square a)) first)
        (congrArg Int.square (BinomialSquareSum.coefficient_one k)))
  have defectZero :
      Eq ((four.mul (RationalLaurentPositivity.coefficientBound k).num).sub (five.mul x)) Int.zero :=
    (congrArg (fun c : Int => (four.mul c).sub (five.mul x)) small).trans
      (prove intRing intRingLaws (Variables.nil intRing)
        (.sub
          (.mul (Expr.add .two .two)
            (.add (.add .zero (Expr.one).square) (Expr.two).square))
          (.mul (Expr.add (Expr.add .two .two) .one) (Expr.two).square))
        .zero rfl)
  Eq.subst (motive := Int.NonNeg) defectZero.symm (Int.NonNeg.mk Nat.zero)

/-- Exact pure-Omega integer inequality 4C>=5k^2 for the actual C and k=n+2. -/
theorem coefficient_quadratic_gap (n : Nat) :
    Int.NonNeg
      (((Int.ofNat Nat.zero.succ.succ.succ.succ).mul
        (RationalLaurentPositivity.coefficientBound n.succ.succ).num).sub
        ((Int.ofNat Nat.zero.succ.succ.succ.succ.succ).mul
          (Int.square (Int.ofNat n.succ.succ)))) :=
  Nat.rec (motive := fun n =>
    Int.NonNeg
      (((Int.ofNat Nat.zero.succ.succ.succ.succ).mul
        (RationalLaurentPositivity.coefficientBound n.succ.succ).num).sub
        ((Int.ofNat Nat.zero.succ.succ.succ.succ.succ).mul
          (Int.square (Int.ofNat n.succ.succ)))))
    gap_at_two (fun n _ => gap_at_three_or_more n) n

/-- The same bound in the existing finite-rational order, ready for epsilon estimates. -/
theorem coefficient_quadratic_le (n : Nat) :
    (FiniteRatio.ofInt
      ((Int.ofNat Nat.zero.succ.succ.succ.succ.succ).mul
        (Int.square (Int.ofNat n.succ.succ)))).Le
      ((FiniteRatio.ofInt (Int.ofNat Nat.zero.succ.succ.succ.succ)).mul
        (RationalLaurentPositivity.coefficientBound n.succ.succ)) :=
  let lhs := FiniteRatio.ofInt
    ((Int.ofNat Nat.zero.succ.succ.succ.succ.succ).mul (Int.square (Int.ofNat n.succ.succ)))
  let rhs := (FiniteRatio.ofInt (Int.ofNat Nat.zero.succ.succ.succ.succ)).mul
    (RationalLaurentPositivity.coefficientBound n.succ.succ)
  let gap := FiniteRatio.ofInt (rhs.num.sub lhs.num)
  have gapValue : (rhs.sub lhs).Equivalent gap :=
    IntRatio.value_add_same rhs.num lhs.num.neg Nat.zero.succ
  ratio_le_of_gap lhs rhs gap gapValue (coefficient_quadratic_gap n)

end Omega.LagrangeSchur.RationalLaurentCoefficientQuadraticBound
