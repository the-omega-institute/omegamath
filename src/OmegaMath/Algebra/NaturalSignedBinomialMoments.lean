/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Algebra.NaturalSignedBinomial
public import OmegaMath.Algebra.SignedPascal

/-!
Omega original.

The standard signed binomial coefficients act as finite differences and annihilate
products of affine powers.
No new sum, coefficient implementation, carrier, or degree structure is introduced.
-/

noncomputable section
@[expose] public section

namespace Omega.SignedBinomial

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)
variable (law : r.Laws)
include law

/-- An actual signed-binomial sum equals the n-th difference, with D = I - shift. -/
theorem sum_eq_iterDiff (n : Nat) (f : Nat → A) (l : Nat) :
    r.eqv
      (sumRange r.zero r.add (fun j => r.mul (coefficient r n j) (f (l.add j))) n.succ)
      (FiniteDifferences.iterDiff r n f l) :=
  SignedPascal.B_eq_iterDiff r law (coefficient r)
    (coefficient_zero r law) (coefficient_next_zero r law) (coefficient_pascal r law) n f l

/-- The standard signed-binomial sum annihilates affine powers at order p+q+1. -/
theorem affine_bipow_sum_zero (u v : Nat → A) (b d : A)
    (hu : ∀ j, r.eqv (u j.succ) (r.add (u j) b))
    (hv : ∀ j, r.eqv (v j.succ) (r.add (v j) d)) (p q l : Nat) :
    r.eqv
      (sumRange r.zero r.add
        (fun j => r.mul (coefficient r (p.add q).succ j)
          (r.mul (r.powNat (u (l.add j)) p) (r.powNat (v (l.add j)) q)))
        (p.add q).succ.succ)
      r.zero :=
  SignedPascal.B_affine_bipow_zero r law (coefficient r)
    (coefficient_zero r law) (coefficient_next_zero r law) (coefficient_pascal r law)
    u v b d hu hv p q l

/-- Extra difference orders are explicit: n = (p+q+1)+extra. -/
theorem affine_bipow_extra_sum_zero (u v : Nat → A) (b d : A)
    (hu : ∀ j, r.eqv (u j.succ) (r.add (u j) b))
    (hv : ∀ j, r.eqv (v j.succ) (r.add (v j) d)) (p q extra l : Nat) :
    r.eqv
      (sumRange r.zero r.add
        (fun j => r.mul (coefficient r ((p.add q).succ.add extra) j)
          (r.mul (r.powNat (u (l.add j)) p) (r.powNat (v (l.add j)) q)))
        ((p.add q).succ.add extra).succ)
      r.zero :=
  SignedPascal.B_affine_bipow_extra_zero r law (coefficient r)
    (coefficient_zero r law) (coefficient_next_zero r law) (coefficient_pascal r law)
    u v b d hu hv p q extra l

/-- Reindex the explicit order by a supplied natural-number equality, without an LT API. -/
theorem affine_bipow_sum_zero_of_order (u v : Nat → A) (b d : A)
    (hu : ∀ j, r.eqv (u j.succ) (r.add (u j) b))
    (hv : ∀ j, r.eqv (v j.succ) (r.add (v j) d)) (p q extra n l : Nat)
    (hn : Eq n ((p.add q).succ.add extra)) :
    r.eqv
      (sumRange r.zero r.add
        (fun j => r.mul (coefficient r n j)
          (r.mul (r.powNat (u (l.add j)) p) (r.powNat (v (l.add j)) q))) n.succ)
      r.zero :=
  Eq.subst (motive := fun order =>
    r.eqv
      (sumRange r.zero r.add
        (fun j => r.mul (coefficient r order j)
          (r.mul (r.powNat (u (l.add j)) p) (r.powNat (v (l.add j)) q))) order.succ)
      r.zero)
    hn.symm (affine_bipow_extra_sum_zero r law u v b d hu hv p q extra l)

end Omega.SignedBinomial
