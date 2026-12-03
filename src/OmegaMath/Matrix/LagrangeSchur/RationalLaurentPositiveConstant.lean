/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import all OmegaInit.Data.Nat.Lemmas
import all OmegaInit.Data.Int.Lemmas
public import OmegaMath.Matrix.LagrangeSchur.RationalLaurentPositivity
public import OmegaMath.Algebra.BigOperators.BinomialSquareSum
public import OmegaMath.Algebra.BigOperators.RangeRing

/-!
Omega original.

Strict positivity of the actual Laurent coefficient bound at k=n+2.
The central binomial expression is the proved non-leading square sum. Its first
term is one and all remaining terms are integer squares. No monotonicity of
binomial coefficients or formula for choose(k,1) is used.
-/

noncomputable section
@[expose] public section

namespace Omega.LagrangeSchur.RationalLaurentPositiveConstant

private theorem cast_succ (n : Nat) :
    Eq (Int.ofNat n.succ) ((Int.ofNat n).add Int.one) :=
  (congrArg Int.ofNat (Nat.add_one n).symm).trans (Int.natCast_add_one n)

private theorem one_add_nonnegative_ne_zero (a : Int) (ha : Int.NonNeg a) :
    Not (Eq (Int.one.add a) Int.zero) :=
  Int.NonNeg.rec (motive := fun a _ => Not (Eq (Int.one.add a) Int.zero))
    (fun n =>
      have toSuccessor : Eq (Int.one.add (Int.ofNat n)) (Int.ofNat n.succ) :=
        (Int.add_comm Int.one (Int.ofNat n)).trans (cast_succ n).symm
      fun h => Int.ofNat_succ_ne_zero n (toSuccessor.symm.trans h)) ha

/-- Use the actual positive-denominator cross-product order. -/
private theorem positive_of_nonnegative_num (x : FiniteRatio)
    (hx : RatioNonneg x) (hne : Not (Eq x.num Int.zero)) : FiniteRatio.zero.Lt x :=
  let d := IntRatio.denominator x.denPred
  let p := x.num.mul Int.one
  have normal : Eq (p.sub (Int.zero.mul d)) x.num :=
    (congrArg p.sub (Int.zero_mul d)).trans ((Int.sub_zero p).trans (Int.mul_one x.num))
  And.intro
    (Eq.subst (motive := Int.NonNeg) normal.symm hx)
    (fun h => hne ((Int.mul_one x.num).symm.trans (Eq.trans (Eq.symm h) (Int.zero_mul d))))

private theorem sum_squares_nonnegative (f : Nat → Int) (bound : Nat) :
    Int.NonNeg (sumRange Int.zero Int.add (fun j => Int.square (f j)) bound) :=
  Nat.rec (motive := fun bound =>
    Int.NonNeg (sumRange Int.zero Int.add (fun j => Int.square (f j)) bound))
    (Int.NonNeg.mk Nat.zero)
    (fun j ih => Int.nonneg_add ih (Int.square_nonneg (f j))) bound

/-- C=choose(2k,k)-1 is strictly positive for the explicit natural k=n+2. -/
theorem coefficient_bound_positive (n : Nat) :
    FiniteRatio.zero.Lt (RationalLaurentPositivity.coefficientBound n.succ.succ) :=
  let k := n.succ.succ
  let f := fun j => Int.square (Int.ofNat (Nat.choose k j))
  let tail := sumRange Int.zero Int.add (fun j => f j.succ) n.succ
  let c := (Int.ofNat (Nat.choose (k.add k) k)).sub Int.one
  have first : Eq (f Nat.zero) Int.one :=
    (congrArg (fun count : Nat => Int.square (Int.ofNat count)) (Nat.choose_zero_right k)).trans
      (Int.mul_one Int.one)
  have split : Eq c (Int.one.add tail) :=
    (BinomialSquareSum.sum_square_drop_last k).symm.trans
      ((RangeRing.sum_succ_head intRing intRingLaws f n.succ).trans
        (congrArg (fun a : Int => a.add tail) first))
  have tailNonnegative : Int.NonNeg tail :=
    sum_squares_nonnegative (fun j => Int.ofNat (Nat.choose k j.succ)) n.succ
  have cNonnegative : Int.NonNeg c :=
    Eq.subst (motive := Int.NonNeg) split.symm
      (Int.nonneg_add (Int.NonNeg.mk Nat.zero.succ) tailNonnegative)
  have cNonzero : Not (Eq c Int.zero) :=
    fun h => one_add_nonnegative_ne_zero tail tailNonnegative (split.symm.trans h)
  positive_of_nonnegative_num (RationalLaurentPositivity.coefficientBound k) cNonnegative cNonzero

end Omega.LagrangeSchur.RationalLaurentPositiveConstant
