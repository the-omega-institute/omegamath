/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Semiring.DividedPower

/-!
Omega original.

Jet substitution over the natural numbers, where there is no subtraction and no division: the
coefficients of `(1 + η)³ + (1 + η)`, and the reason why the inner jet of the substitution
formula must not have a constant coefficient.
-/

noncomputable section

@[expose] public section

namespace Omega.SemiringJet

/-- The polynomial `X³ + X` over the natural numbers. -/
def cubic : List Nat :=
  List.cons Nat.zero (List.cons Nat.zero.succ (List.cons Nat.zero
    (List.cons Nat.zero.succ List.nil)))

/-- Substituting `1 + η` into `X³ + X` over the natural numbers gives `2 + 4η + 3η² + η³`. -/
theorem cubic_at_one_add_increment :
    let J := jets natSemiring Nat.zero.succ.succ.succ
    let value := CoeffList.aeval J (const natSemiring) cubic
      (J.add (const natSemiring Nat.zero.succ) (eta natSemiring))
    And (Eq (value Nat.zero) Nat.zero.succ.succ)
      (And (Eq (value Nat.zero.succ) Nat.zero.succ.succ.succ.succ)
        (And (Eq (value Nat.zero.succ.succ) Nat.zero.succ.succ.succ)
          (Eq (value Nat.zero.succ.succ.succ) Nat.zero.succ))) :=
  And.intro rfl (And.intro rfl (And.intro rfl rfl))

/-- The divided-power derivative of order two of `X³ + X` has the value `3` at one, read from the
jet; no half of a second derivative is taken. -/
theorem cubic_second_derivative_at_one :
    Eq (CoeffList.eval natSemiring (CoeffList.hasse natSemiring Nat.zero.succ.succ cubic)
      Nat.zero.succ) Nat.zero.succ.succ.succ :=
  (aeval_add_increment natSemiringLaws Nat.zero.succ.succ cubic Nat.zero.succ
    Nat.zero.succ.succ (Nat.le_refl Nat.zero.succ.succ)).symm.trans
    cubic_at_one_add_increment.right.right.left

/-- The substitution formula fails when the inner jet has a constant coefficient: for `p = X`,
`r = 0` and `d = 1` the constant coefficients of the two sides are `1` and `0`. -/
theorem aeval_jet_needs_zero_constant (n : Nat) :
    let J := jets natSemiring n
    let p := CoeffList.X natSemiring
    let d := const natSemiring Nat.zero.succ
    Not (J.eqv
      (CoeffList.aeval J (const natSemiring) p (J.add (const natSemiring Nat.zero) d))
      (fun k => natSemiring.sum (fun j => Nat.mul
        (CoeffList.eval natSemiring (CoeffList.hasse natSemiring j p) Nat.zero)
        (J.pow d j k)) k.succ)) :=
  fun h => Nat.succ_ne_zero Nat.zero (h Nat.zero (Nat.zero_le n))

end Omega.SemiringJet
