/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.NonnegativityCertificate

/-!
Omega original.

Two different lists of integer weights at integer points whose sums of reciprocals `w/(k-i)` agree
in the Gaussian numbers, together with their total weights.
-/

noncomputable section

@[expose] public section

namespace Omega.ReciprocalReadings

open Geometry.BargmannGram.Polynomial (Expr)

/-- The Gaussian number `x + iy` is the quotient `w/(k-i)`, stated as `(k-i)(x+iy) = w`. -/
def IsQuotient (w k x y : Int) : Prop :=
  And (Eq ((k.mul x).add y) w) (Eq ((k.mul y).sub x) Int.zero)

/-- The quotient `w/(k-i)` is unique. -/
theorem isQuotient_unique {w k x y x' y' : Int} (h : IsQuotient w k x y)
    (g : IsQuotient w k x' y') : And (Eq x x') (Eq y y') :=
  let v := Expr.var
  have hx : Eq (k.mul y) x := Int.sub_eq_zero.mp h.right
  have gx : Eq (k.mul y') x' := Int.sub_eq_zero.mp g.right
  have norm : ∀ u u' : Int, Eq (k.mul u) u' → Eq (((k.mul k).add Int.one).mul u)
      ((k.mul u').add u) := fun u _ e =>
    (Expr.certify (NonnegativityCertificate.values (.cons k (.cons u .nil)))
      (((((v 0).mul (v 0)).add (.const Int.one))).mul (v 1))
      (((v 0).mul ((v 0).mul (v 1))).add (v 1)) rfl).trans
        (congrArg (fun t : Int => (k.mul t).add u) e)
  have nonzero : Not (Eq ((k.mul k).add Int.one) Int.zero) := fun e =>
    Int.casesOn (motive := fun s => Int.NonNeg s → Eq (s.add Int.one) Int.zero → False) (k.mul k)
      (fun n _ e => Nat.succ_ne_zero n (Int.ofNat_inj.mp e))
      (fun n hn _ => Int.not_nonneg_negSucc n hn) (Eq.subst (motive := Int.NonNeg)
        (Int.natAbs_mul_self (a := k)) (.mk _)) e
  have hy : Eq y y' := Int.eq_of_mul_eq_mul_left nonzero
    ((norm y x hx).trans (h.left.trans (g.left.symm.trans (norm y' x' gx).symm)))
  ⟨hx.symm.trans ((congrArg k.mul hy).trans gx), hy⟩

/-- The weights `6` and `10` at the points `1` and `3` and the weights `1` and `15` at the points
`0` and `2` have the same total `16` and the same sum of quotients `6+4i`. -/
theorem equal_readings :
    And (And (IsQuotient (.ofNat 6) (.ofNat 1) (.ofNat 3) (.ofNat 3))
        (IsQuotient (.ofNat 10) (.ofNat 3) (.ofNat 3) (.ofNat 1)))
      (And (And (IsQuotient (.ofNat 1) (.ofNat 0) (.ofNat 0) (.ofNat 1))
          (IsQuotient (.ofNat 15) (.ofNat 2) (.ofNat 6) (.ofNat 3)))
        (And (And (Eq ((Int.ofNat 3).add (.ofNat 3)) (.ofNat 6))
            (Eq ((Int.ofNat 0).add (.ofNat 6)) (.ofNat 6)))
          (And (And (Eq ((Int.ofNat 3).add (.ofNat 1)) (.ofNat 4))
              (Eq ((Int.ofNat 1).add (.ofNat 3)) (.ofNat 4)))
            (And (Eq ((Int.ofNat 6).add (.ofNat 10)) (.ofNat 16))
              (Eq ((Int.ofNat 1).add (.ofNat 15)) (.ofNat 16)))))) :=
  ⟨⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩

end Omega.ReciprocalReadings
