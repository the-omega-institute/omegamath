/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.Field.Basic
public import OmegaMath.Algebra.OrderedRing.TransportedReadings

/-!
Omega original.

Order and inverses on the same ring. A linear order decides whether an element is zero, a field has
inverses of its positive elements, and the ratios map to every linearly ordered field.
-/

noncomputable section

@[expose] public section

namespace Omega

/-- In a linearly ordered commutative ring every element is either zero or nonzero. -/
theorem OrderedRingOps.Laws.decidableZero {A : Type} {relation : A → A → Prop}
    {o : OrderedRingOps A relation} (law : o.Laws) : o.ring.DecidableZero :=
  fun a => law.eqv_or_not a o.ring.zero

namespace FieldOps

variable {A : Type} {relation : A → A → Prop}

/-- In a linearly ordered field every positive element has an inverse. -/
theorem Laws.positiveInverses {f : FieldOps A relation} (law : f.Laws)
    {o : OrderedRingOps A relation} (order : o.Laws) (same : Eq o.ring f.ring) :
    o.PositiveInverses := fun a h =>
  have ha : Not (f.ring.eqv a f.ring.zero) := fun e =>
    h (order.le_of_eqv (Eq.subst (motive := fun r => r.eqv a r.zero) same.symm e))
  Exists.intro (f.inv a) (Eq.subst (motive := fun r => r.eqv (r.mul a (f.inv a)) r.one) same.symm
    (law.mul_inv ha))

/-- The image of a ratio in a field: the numerator times the inverse of the denominator. -/
def ratioCast (f : FieldOps A relation) (x : FiniteRatio) : A :=
  f.ring.mul (f.ring.intCast x.num) (f.inv (f.ring.intCast (IntRatio.denominator x.denPred)))

open Polynomial (e0 e1 e2 e3)

/-- **The ratios map to every linearly ordered field.** The map `ratioCast` respects equality of
values, sums, products and one. The order is on the ring of the field; its only use is that the
image of a positive integer is not zero. -/
theorem Laws.ratioCast_isRingMap {f : FieldOps A relation} (law : f.Laws)
    {o : OrderedRingOps A relation} (order : o.Laws) (same : Eq o.ring f.ring) :
    And (∀ {x y : FiniteRatio}, x.Equivalent y → f.ring.eqv (f.ratioCast x) (f.ratioCast y))
      (And (∀ x y : FiniteRatio,
          f.ring.eqv (f.ratioCast (x.add y)) (f.ring.add (f.ratioCast x) (f.ratioCast y)))
        (And (∀ x y : FiniteRatio,
            f.ring.eqv (f.ratioCast (x.mul y)) (f.ring.mul (f.ratioCast x) (f.ratioCast y)))
          (f.ring.eqv (f.ratioCast FiniteRatio.one) f.ring.one))) :=
  let r := f.ring
  let R := law.ring
  let I := r.intCast
  let D (x : FiniteRatio) : Int := IntRatio.denominator x.denPred
  have nonzero (x : FiniteRatio) : Not (r.eqv (I (D x)) r.zero) := fun h =>
    Nat.succ_ne_zero x.denPred (Int.ofNat.inj (order.intCast_inj (w := Int.zero)
      (Eq.subst (motive := fun s => s.eqv (s.intCast (D x)) s.zero) same.symm h)))
  have clear (x : FiniteRatio) : r.eqv (r.mul (I (D x)) (f.ratioCast x)) (I x.num) :=
    R.trans (Polynomial.prove r R (.cons (I (D x)) (.cons (I x.num) (.cons (f.inv (I (D x)))
        (.nil r)))) (e0.mul (e1.mul e2)) (e1.mul (e0.mul e2)) rfl)
      (R.trans (R.mul_congr (R.refl _) (law.mul_inv (nonzero x))) (R.mul_one _))
  have determined (x : FiniteRatio) {y : A} (h : r.eqv (r.mul (I (D x)) y) (I x.num)) :
      r.eqv (f.ratioCast x) y := law.mul_left_cancel (nonzero x) (R.trans (clear x) (R.symm h))
  have split (x y : FiniteRatio) : r.eqv (I (IntRatio.denominator
      (IntRatio.mulDenPred x.denPred y.denPred))) (r.mul (I (D x)) (I (D y))) :=
    Eq.subst (motive := fun z => r.eqv (I z) (r.mul (I (D x)) (I (D y))))
      (IntRatio.denominator_mul x.denPred y.denPred).symm (R.intCast_mul (D x) (D y))
  let values (x y : FiniteRatio) : Polynomial.Variables A := .cons (I (D x)) (.cons (I (D y))
    (.cons (f.ratioCast x) (.cons (f.ratioCast y) (.nil r))))
  And.intro
    (fun {x y} h => determined x (law.mul_left_cancel (nonzero y)
      (R.trans (Polynomial.prove r R (values x y) (e1.mul (e0.mul e3)) (e0.mul (e1.mul e3)) rfl)
        (R.trans (R.mul_congr (R.refl _) (clear y)) (R.trans (R.symm (R.intCast_mul (D x) y.num))
          (Eq.subst (motive := fun z => r.eqv (I z) (r.mul (I (D y)) (I x.num)))
            ((Int.mul_comm (D y) x.num).trans
              (Eq.trans (b := y.num.mul (D x)) h (Int.mul_comm y.num (D x))))
            (R.intCast_mul (D y) x.num)))))))
    (And.intro
      (fun x y => determined (x.add y) (R.trans (R.mul_congr (split x y) (R.refl _))
        (R.trans (Polynomial.prove r R (values x y) ((e0.mul e1).mul (e2.add e3))
            (((e0.mul e2).mul e1).add ((e1.mul e3).mul e0)) rfl)
          (R.trans (R.add_congr (R.mul_congr (clear x) (R.refl _))
              (R.mul_congr (clear y) (R.refl _)))
            (R.symm (R.trans (R.intCast_add _ _)
              (R.add_congr (R.intCast_mul x.num (D y)) (R.intCast_mul y.num (D x)))))))))
      (And.intro
        (fun x y => determined (x.mul y) (R.trans (R.mul_congr (split x y) (R.refl _))
          (R.trans (Polynomial.prove r R (values x y) ((e0.mul e1).mul (e2.mul e3))
              ((e0.mul e2).mul (e1.mul e3)) rfl)
            (R.trans (R.mul_congr (clear x) (clear y)) (R.symm (R.intCast_mul x.num y.num))))))
        (determined FiniteRatio.one (R.mul_one _))))

end FieldOps
end Omega
