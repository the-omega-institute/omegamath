/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Arithmetic.Euclidean.Division
public import OmegaInit.Data.Nat.Gcd
import OmegaInit.Data.Nat.Dvd
import OmegaInit.Data.Nat.Lemmas

/-! Omega original.

The least common multiple of two natural numbers and its universal property.
-/

noncomputable section

@[expose] public section

namespace Omega.Arithmetic

open Omega

/-- The least common multiple: the product divided by the greatest common divisor. -/
def lcm (a b : Nat) : Nat := (a.mul b).div (Nat.gcd a b)

/-- The greatest common divisor times the least common multiple is the product. -/
theorem gcd_mul_lcm (a b : Nat) : Eq ((Nat.gcd a b).mul (lcm a b)) (a.mul b) :=
  Nat.mul_div_cancel' (Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_left a b) b)

/-- The left argument divides the least common multiple. -/
theorem dvd_lcm_left (a b : Nat) : Dvd a (lcm a b) :=
  Exists.intro (b.div (Nat.gcd a b)) (Nat.mul_div_assoc a (Nat.gcd_dvd_right a b))

/-- The right argument divides the least common multiple. -/
theorem dvd_lcm_right (a b : Nat) : Dvd b (lcm a b) :=
  Exists.intro (a.div (Nat.gcd a b))
    ((congrArg (fun n : Nat => n.div (Nat.gcd a b)) (Nat.mul_comm a b)).trans
      (Nat.mul_div_assoc b (Nat.gcd_dvd_left a b)))

/-- The least common multiple divides every common multiple. -/
theorem lcm_dvd {a b k : Nat} (ha : Dvd a k) (hb : Dvd b k) : Dvd (lcm a b) k :=
  (Nat.eq_zero_or_pos (Nat.gcd a b)).elim
    (fun zero =>
      have vanish : Eq k Nat.zero := ha.elim (fun x hx => hx.trans
        ((congrArg (fun n : Nat => n.mul x) (Nat.eq_zero_of_gcd_eq_zero_left zero)).trans
          (Nat.zero_mul x)))
      Eq.subst (motive := Dvd (lcm a b)) vanish.symm (dvd_zero (lcm a b)))
    (fun positive =>
      have left : Dvd (a.mul b) (k.mul a) :=
        hb.elim (fun x hx => Exists.intro x ((congrArg (fun n : Nat => n.mul a) hx).trans
          ((Nat.mul_comm (b.mul x) a).trans (Nat.mul_assoc a b x).symm)))
      have right : Dvd (a.mul b) (k.mul b) :=
        ha.elim (fun x hx => Exists.intro x ((congrArg (fun n : Nat => n.mul b) hx).trans
          (Nat.mul_right_comm a x b)))
      have both : Dvd (a.mul b) ((Nat.gcd a b).mul k) :=
        Eq.subst (motive := Dvd (a.mul b))
          ((Nat.gcd_mul_left k a b).trans (Nat.mul_comm k (Nat.gcd a b)))
          (Nat.dvd_gcd left right)
      Nat.dvd_of_mul_dvd_mul_left positive
        (Eq.subst (motive := fun n => Dvd n ((Nat.gcd a b).mul k)) (gcd_mul_lcm a b).symm both))

/-- The common multiples of two numbers are the multiples of their least common multiple. -/
theorem lcm_dvd_iff {a b k : Nat} : Iff (Dvd (lcm a b) k) (And (Dvd a k) (Dvd b k)) :=
  Iff.intro
    (fun h => And.intro (dvd_trans (dvd_lcm_left a b) h) (dvd_trans (dvd_lcm_right a b) h))
    (fun h => lcm_dvd h.left h.right)

/-- The least common multiple of positive numbers is positive. -/
theorem lcm_pos {a b : Nat} (ha : Nat.lt Nat.zero a) (hb : Nat.lt Nat.zero b) :
    Nat.lt Nat.zero (lcm a b) :=
  pos_of_ne_zero (fun zero => ne_of_lt (mul_pos ha hb)
    ((gcd_mul_lcm a b).symm.trans (congrArg (Nat.gcd a b).mul zero)).symm)

end Omega.Arithmetic
