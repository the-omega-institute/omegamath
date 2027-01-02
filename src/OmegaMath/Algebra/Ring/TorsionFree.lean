/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.IntegersClosed
public import OmegaMath.Algebra.Semiring.Polynomial.Derivative

/-!
Omega original.

Torsion in a commutative ring. The conditions in terms of natural and of integer multiples are
equivalent.
-/

noncomputable section

@[expose] public section

namespace Omega.CommRingOps.Laws

variable {A : Type} {relation : A → A → Prop} {r : CommRingOps A relation} (law : r.Laws)
include law

/-- The product with the image of a natural number is the multiple. -/
theorem natCast_mul (n : Nat) (x : A) :
    r.eqv (r.mul (r.natCast n) x) (r.toCommSemiringOps.nsmul n x) :=
  Nat.rec (motive := fun n => r.eqv (r.mul (r.natCast n) x) (r.toCommSemiringOps.nsmul n x))
    (law.zero_mul x)
    (fun n ih => law.trans (law.add_mul (r.natCast n) r.one x)
      (law.add_congr ih (law.one_mul x))) n

/-- In a commutative ring the nonzero natural multiples of nonzero elements are nonzero exactly when
the nonzero integer multiples are. -/
theorem torsionFree_iff : Iff r.toCommSemiringOps.TorsionFree r.TorsionFree :=
  Iff.intro
    (fun free n x => Int.rec (motive := fun n => Not (Eq n Int.zero) →
        r.eqv (r.mul (r.intCast n) x) r.zero → r.eqv x r.zero)
      (fun n => Nat.rec (motive := fun n => Not (Eq (Int.ofNat n) Int.zero) →
          r.eqv (r.mul (r.natCast n) x) r.zero → r.eqv x r.zero)
        (fun h _ => False.elim (h rfl))
        (fun n _ _ h => free n (law.trans (law.symm (law.natCast_mul n.succ x)) h)) n)
      (fun n _ h => free n (law.trans (law.symm (law.natCast_mul n.succ x))
        (law.trans (law.symm (law.neg_neg _)) (law.trans (law.neg_congr
          (law.trans (law.symm (law.neg_mul (r.natCast n.succ) x)) h)) law.neg_zero)))) n)
    (fun free n x h => free (Int.ofNat n.succ) x (Int.ofNat_succ_ne_zero n)
      (law.trans (law.natCast_mul n.succ x) h))

end Omega.CommRingOps.Laws
