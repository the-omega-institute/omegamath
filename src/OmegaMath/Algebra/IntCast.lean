/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.QuadraticExt.Ring

/-!
Omega original.

The integers as elements of a commutative ring. The map preserves sums, negatives, differences and
products up to the relation of the ring.
-/

noncomputable section

@[expose] public section

namespace Omega.CommRingOps

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)

/-- The sum of `n` ones in a commutative ring. -/
def natCast (n : Nat) : A := Nat.rec (motive := fun _ => A) r.zero (fun _ x => r.add x r.one) n

/-- The image of an integer in a commutative ring. -/
def intCast (z : Int) : A :=
  Int.rec (motive := fun _ => A) (fun n => r.natCast n) (fun n => r.neg (r.natCast n.succ)) z

namespace Laws

variable {r} (law : r.Laws)
include law

private theorem add_sub_cancel (a b : A) : r.eqv (r.add (r.add a b) (r.neg b)) a :=
  law.trans (law.add_assoc a b (r.neg b))
    (law.trans (law.add_congr (law.refl a) (law.add_neg b)) (law.add_zero a))

private theorem sub_add_cancel (a b : A) : r.eqv (r.add (r.add a (r.neg b)) b) a :=
  law.trans (law.add_assoc a (r.neg b) b)
    (law.trans (law.add_congr (law.refl a)
      (law.trans (law.add_comm (r.neg b) b) (law.add_neg b))) (law.add_zero a))

/-- The image of one is one. -/
theorem intCast_one : r.eqv (r.intCast Int.one) r.one := law.zero_add r.one

/-- The image of the successor of an integer adds one. -/
theorem intCast_add_one (z : Int) :
    r.eqv (r.intCast (z.add Int.one)) (r.add (r.intCast z) r.one) :=
  Int.rec (motive := fun z => r.eqv (r.intCast (z.add Int.one)) (r.add (r.intCast z) r.one))
    (fun n => law.refl (r.add (r.natCast n) r.one))
    (fun n => Nat.rec (motive := fun n => r.eqv (r.intCast ((Int.negSucc n).add Int.one))
        (r.add (r.neg (r.natCast n.succ)) r.one))
      (law.symm (law.trans (law.add_congr (law.neg_congr (law.zero_add r.one)) (law.refl r.one))
        (law.trans (law.add_comm (r.neg r.one) r.one) (law.add_neg r.one))))
      (fun m _ => law.symm (law.trans
        (law.add_congr (law.neg_add (r.natCast m.succ) r.one) (law.refl r.one))
        (sub_add_cancel law (r.neg (r.natCast m.succ)) r.one))) n) z

private theorem intCast_add_ofNat (z : Int) (n : Nat) :
    r.eqv (r.intCast (z.add (Int.ofNat n))) (r.add (r.intCast z) (r.natCast n)) :=
  Nat.rec (motive := fun n =>
      r.eqv (r.intCast (z.add (Int.ofNat n))) (r.add (r.intCast z) (r.natCast n)))
    (Eq.subst (motive := fun w => r.eqv (r.intCast w) (r.add (r.intCast z) r.zero))
      (Int.add_zero z).symm (law.symm (law.add_zero (r.intCast z))))
    (fun n ih => Eq.subst (motive := fun w => r.eqv (r.intCast w)
        (r.add (r.intCast z) (r.add (r.natCast n) r.one)))
      (Int.add_assoc z (Int.ofNat n) Int.one)
      (law.trans (law.intCast_add_one (z.add (Int.ofNat n)))
        (law.trans (law.add_congr ih (law.refl r.one))
          (law.add_assoc (r.intCast z) (r.natCast n) r.one)))) n

/-- The image of a sum is the sum of the images. -/
theorem intCast_add (z w : Int) :
    r.eqv (r.intCast (z.add w)) (r.add (r.intCast z) (r.intCast w)) :=
  Int.rec (motive := fun w =>
      r.eqv (r.intCast (z.add w)) (r.add (r.intCast z) (r.intCast w)))
    (fun n => intCast_add_ofNat law z n)
    (fun n =>
      let u := z.add (Int.negSucc n)
      have back : Eq (u.add (Int.ofNat n.succ)) z :=
        (Int.add_assoc z (Int.negSucc n) (Int.ofNat n.succ)).trans
          ((congrArg z.add (Int.add_left_neg (Int.ofNat n.succ))).trans (Int.add_zero z))
      have sum : r.eqv (r.intCast z) (r.add (r.intCast u) (r.natCast n.succ)) :=
        Eq.subst (motive := fun x => r.eqv (r.intCast x) (r.add (r.intCast u) (r.natCast n.succ)))
          back (intCast_add_ofNat law u n.succ)
      law.symm (law.trans (law.add_congr sum (law.refl (r.neg (r.natCast n.succ))))
        (add_sub_cancel law (r.intCast u) (r.natCast n.succ)))) w

/-- The image of a negative is the negative of the image. -/
theorem intCast_neg (z : Int) : r.eqv (r.intCast z.neg) (r.neg (r.intCast z)) :=
  law.eq_neg_of_add_eq_zero (law.trans (law.symm (law.intCast_add z z.neg))
    (Eq.subst (motive := fun w => r.eqv (r.intCast w) r.zero) (Int.add_right_neg z).symm
      (law.refl r.zero)))

/-- The image of a difference is the difference of the images. -/
theorem intCast_sub (z w : Int) :
    r.eqv (r.intCast (z.sub w)) (r.sub (r.intCast z) (r.intCast w)) :=
  law.trans (law.intCast_add z w.neg) (law.add_congr (law.refl _) (law.intCast_neg w))

private theorem intCast_mul_ofNat (z : Int) (n : Nat) :
    r.eqv (r.intCast (z.mul (Int.ofNat n))) (r.mul (r.intCast z) (r.natCast n)) :=
  Nat.rec (motive := fun n =>
      r.eqv (r.intCast (z.mul (Int.ofNat n))) (r.mul (r.intCast z) (r.natCast n)))
    (Eq.subst (motive := fun w => r.eqv (r.intCast w) (r.mul (r.intCast z) r.zero))
      (Int.mul_zero z).symm (law.symm (law.mul_zero (r.intCast z))))
    (fun n ih =>
      have step : Eq ((z.mul (Int.ofNat n)).add z) (z.mul (Int.ofNat n.succ)) :=
        (congrArg (z.mul (Int.ofNat n)).add (Int.mul_one z).symm).trans
          (Int.mul_add z (Int.ofNat n) Int.one).symm
      Eq.subst (motive := fun w => r.eqv (r.intCast w)
          (r.mul (r.intCast z) (r.add (r.natCast n) r.one))) step
        (law.trans (law.intCast_add (z.mul (Int.ofNat n)) z)
          (law.trans (law.add_congr ih (law.symm (law.mul_one (r.intCast z))))
            (law.symm (law.mul_add (r.intCast z) (r.natCast n) r.one))))) n

/-- The image of a product is the product of the images. -/
theorem intCast_mul (z w : Int) :
    r.eqv (r.intCast (z.mul w)) (r.mul (r.intCast z) (r.intCast w)) :=
  Int.rec (motive := fun w =>
      r.eqv (r.intCast (z.mul w)) (r.mul (r.intCast z) (r.intCast w)))
    (fun n => intCast_mul_ofNat law z n)
    (fun n => Eq.subst (motive := fun x => r.eqv (r.intCast x)
        (r.mul (r.intCast z) (r.neg (r.natCast n.succ))))
      (Int.mul_neg z (Int.ofNat n.succ)).symm
      (law.trans (law.intCast_neg (z.mul (Int.ofNat n.succ)))
        (law.trans (law.neg_congr (intCast_mul_ofNat law z n.succ))
          (law.symm (law.mul_neg (r.intCast z) (r.natCast n.succ)))))) w

end Laws

end Omega.CommRingOps
