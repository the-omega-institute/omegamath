/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import all OmegaInit.Data.Nat.Lemmas
import all OmegaInit.Data.Int.Lemmas
public import OmegaMath.Matrix.LagrangeSchur.RationalLaurentCoefficientQuadraticBound
public import OmegaMath.Matrix.LagrangeSchur.RationalLaurentParameters

/-!
Omega original.

For k=n+2 and the actual epsilon=1/(4C), the quadratic product
5*epsilon*k^2 is at most one. The nonnegative gap is the existing
nonnegative epsilon multiplied by the proved actual gap 4C-5k^2.
No extra bound, positivity premise, inverse choice, or carrier is supplied.
-/

noncomputable section
@[expose] public section

namespace Omega.LagrangeSchur.RationalLaurentEpsilonQuadraticBound

open Polynomial

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem four_mul_quarter :
    ((FiniteRatio.ofInt (Int.ofNat Nat.zero.succ.succ.succ.succ)).mul
      (⟨Int.one, Nat.zero.succ.succ.succ⟩ : FiniteRatio)).Equivalent FiniteRatio.one :=
  rfl

/-- The actual count k=n+2 satisfies 5*epsilon(n)*k^2<=1. -/
theorem five_epsilon_count_square_le_one (n : Nat) :
    ((FiniteRatio.ofInt (Int.ofNat Nat.zero.succ.succ.succ.succ.succ)).mul
      ((RationalLaurentParameters.epsilon n).mul
        (FiniteRatio.ofInt (Int.ofNat n.succ.succ)).square)).Le FiniteRatio.one :=
  let e := RationalLaurentParameters.epsilon n
  let c := RationalLaurentPositivity.coefficientBound n.succ.succ
  let q := (FiniteRatio.ofInt (Int.ofNat n.succ.succ)).square
  let four := FiniteRatio.ofInt (Int.ofNat Nat.zero.succ.succ.succ.succ)
  let five := FiniteRatio.ofInt (Int.ofNat Nat.zero.succ.succ.succ.succ.succ)
  let cost := five.mul (e.mul q)
  let defect := e.mul ((four.mul c).sub (five.mul q))
  have coefficientDefect : RatioNonneg ((four.mul c).sub (five.mul q)) :=
    (ratio_le_iff_nonneg_sub (five.mul q) (four.mul c)).mp
      (RationalLaurentCoefficientQuadraticBound.coefficient_quadratic_le n)
  have nonnegative : RatioNonneg defect :=
    ratio_nonneg_mul _ _ (RationalLaurentParameters.epsilon_nonnegative n) coefficientDefect
  have scaledProduct : (four.mul (e.mul c)).Equivalent FiniteRatio.one :=
    rationalRingLaws.trans
      (rationalRingLaws.mul_congr (rationalRingLaws.refl four)
        (RationalLaurentParameters.epsilon_mul_coefficient_bound n))
      four_mul_quarter
  have algebra : defect.Equivalent
      ((four.mul (e.mul c)).sub cost) :=
    let vars := Variables.cons e (.cons c (.cons q
      (.cons four (.cons five (Variables.nil rationalRing)))))
    prove rationalRing rationalRingLaws vars
      (.mul e0 (.sub (.mul e3 e1) (.mul e4 e2)))
      (.sub (.mul e3 (.mul e0 e1)) (.mul e4 (.mul e0 e2))) rfl
  have gap : (FiniteRatio.one.sub cost).Equivalent defect :=
    rationalRingLaws.symm
      (rationalRingLaws.trans algebra
        (rationalRingLaws.sub_congr scaledProduct (rationalRingLaws.refl cost)))
  ratio_le_of_gap cost FiniteRatio.one defect gap nonnegative

/-- The normalized range argument may consume the nonnegative gap directly. -/
theorem one_sub_five_epsilon_count_square_nonnegative (n : Nat) :
    RatioNonneg
      (FiniteRatio.one.sub
        ((FiniteRatio.ofInt (Int.ofNat Nat.zero.succ.succ.succ.succ.succ)).mul
          ((RationalLaurentParameters.epsilon n).mul
            (FiniteRatio.ofInt (Int.ofNat n.succ.succ)).square))) :=
  (ratio_le_iff_nonneg_sub
    ((FiniteRatio.ofInt (Int.ofNat Nat.zero.succ.succ.succ.succ.succ)).mul
      ((RationalLaurentParameters.epsilon n).mul
        (FiniteRatio.ofInt (Int.ofNat n.succ.succ)).square))
    FiniteRatio.one).mp (five_epsilon_count_square_le_one n)

end Omega.LagrangeSchur.RationalLaurentEpsilonQuadraticBound
