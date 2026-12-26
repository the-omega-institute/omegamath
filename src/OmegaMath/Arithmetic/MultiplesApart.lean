/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Data.Nat
public import OmegaInit.Data.Nat.Gcd
import OmegaMath.Arithmetic.Euclidean.Coprime
import OmegaMath.Arithmetic.LinearCertificate
import all OmegaInit.Data.Int.Basic
import OmegaInit.Data.Int.Lemmas
import OmegaInit.Data.Int.Order
import OmegaInit.Data.Nat.Lemmas

/-! Omega original.

Multiples of two positive numbers whose distance is the greatest common divisor.
-/

noncomputable section
@[expose] public section

namespace Omega.Arithmetic
open Omega
open Omega.Arithmetic.Linear
open Omega.Geometry.BargmannGram.Polynomial (Expr)

section Certificates
set_option allowUnsafeReducibility true
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat

private theorem add_nonneg_of_large {x : Int} {size bound : Nat} (h : x.neg.le (Int.ofNat size))
    (enough : Nat.le size bound) : Int.le Int.zero (x.add (Int.ofNat bound)) :=
  let v := Expr.var
  le_of_combination (values3 x (Int.ofNat size) (Int.ofNat bound)) (Expr.const Int.zero)
    ((v 0).add (v 2)) (((v 1).sub (v 0).neg).add ((v 2).sub (v 1))) rfl
    (Int.nonneg_add h (Int.ofNat_le.mpr enough))

private theorem coefficients_shift (p q x y m : Int) :
    Eq (p.mul (x.add (q.mul m)))
      ((q.mul (y.neg.add (p.mul m))).add ((p.mul x).add (q.mul y))) :=
  let v := Expr.var
  eq_of_normal (values5 p q x y m) ((v 0).mul ((v 2).add ((v 1).mul (v 4))))
    (((v 1).mul ((v 3).neg.add ((v 0).mul (v 4)))).add
      (((v 0).mul (v 2)).add ((v 1).mul (v 3)))) rfl

end Certificates

/-- Some multiple of `p` exceeds a multiple of `q` by exactly their greatest common divisor. -/
theorem exists_multiples_gcd_apart {p q : Nat} (hp : Nat.lt Nat.zero p) (hq : Nat.lt Nat.zero q) :
    Exists (fun a : Nat => Exists (fun b : Nat =>
      Eq (p.mul a) ((q.mul b).add (Nat.gcd p q)))) :=
  (bezout_identity p q).elim (fun x h => h.elim (fun y h =>
    let m := x.natAbs.add y.natAbs
    have large : ∀ {z : Int} {c : Nat}, Nat.lt Nat.zero c → Nat.le z.natAbs m →
        Exists (fun a : Nat => Eq (z.add (Int.ofNat (c.mul m))) (Int.ofNat a)) :=
      fun {z _} hc hz => Int.eq_ofNat_of_zero_le (add_nonneg_of_large (size := z.natAbs)
        (Eq.subst (motive := fun n : Nat => z.neg.le (Int.ofNat n)) (Int.natAbs_neg z)
          Int.le_natAbs) (Nat.le_trans hz (Nat.le_mul_of_pos_left m hc)))
    (large (z := x) hq (Nat.le_add_right _ _)).elim (fun a ha =>
      (large (z := y.neg) hp (Eq.subst (motive := fun n : Nat => Nat.le n m)
        (Int.natAbs_neg y).symm (Nat.le_add_left _ _))).elim (fun b hb =>
          Exists.intro a (Exists.intro b (Int.ofNat_inj.mp
            ((congrArg (Int.ofNat p).mul ha.symm).trans
              ((coefficients_shift (Int.ofNat p) (Int.ofNat q) x y (Int.ofNat m)).trans
                (Eq.map₂ (fun u w : Int => ((Int.ofNat q).mul u).add w) hb
                  (h.trans (congrArg Int.ofNat (gcd_eq_natGcd p q))))))))))))

end Omega.Arithmetic
