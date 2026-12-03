/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import all OmegaInit.Data.Int.Lemmas
public import OmegaMath.Matrix.LagrangeSchur.RationalLaurentParameters

/-!
Omega original.

Strict positivity of the actual Laurent epsilon at k=n+2.
Nonnegativity is the established parameter theorem. The identity epsilon*C=1/4
excludes zero by integer cross multiplication, without unfolding the inverse or
adding an ordered-field or new order interface.
-/

noncomputable section
@[expose] public section

namespace Omega.LagrangeSchur.RationalLaurentEpsilonPositive

/-- The actual epsilon=1/(4C) is strictly positive, not merely nonnegative. -/
theorem epsilon_positive (n : Nat) :
    FiniteRatio.zero.Lt (RationalLaurentParameters.epsilon n) :=
  let x := RationalLaurentParameters.epsilon n
  let c := RationalLaurentPositivity.coefficientBound n.succ.succ
  let quarter : FiniteRatio := ⟨Int.one, Nat.zero.succ.succ.succ⟩
  let d := IntRatio.denominator x.denPred
  let p := x.num.mul Int.one
  have normal : Eq (p.sub (Int.zero.mul d)) x.num :=
    Eq.trans (congrArg p.sub (Int.zero_mul d))
      (Eq.trans (Int.sub_zero p) (Int.mul_one x.num))
  have nonnegative : FiniteRatio.zero.Le x :=
    Eq.subst (motive := Int.NonNeg) (Eq.symm normal)
      (RationalLaurentParameters.epsilon_nonnegative n)
  have notEquivalent : Not (FiniteRatio.zero.Equivalent x) :=
    fun h =>
      have productZero : (x.mul c).Equivalent FiniteRatio.zero :=
        rationalRingLaws.trans
          (rationalRingLaws.mul_congr (rationalRingLaws.symm h) (rationalRingLaws.refl c))
          (rationalRingLaws.zero_mul c)
      have quarterZero : quarter.Equivalent FiniteRatio.zero :=
        rationalRingLaws.trans
          (rationalRingLaws.symm (RationalLaurentParameters.epsilon_mul_coefficient_bound n))
          productZero
      have oneZero : Eq Int.one Int.zero :=
        Eq.trans (Eq.symm (Int.mul_one Int.one))
          (Eq.trans quarterZero (Int.zero_mul (IntRatio.denominator quarter.denPred)))
      Int.ofNat_succ_ne_zero Nat.zero oneZero
  And.intro nonnegative notEquivalent

end Omega.LagrangeSchur.RationalLaurentEpsilonPositive
