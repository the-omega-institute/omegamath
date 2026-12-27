/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

import all OmegaInit.Prelude
public import OmegaMath.Algebra.OrderedRing.TransportedRatio
public import OmegaMath.Algebra.Quaternion.RationalReadings

/-!
Omega original.

Readings on a rational quaternion group compared with the five-point form of transported readings.
The bound `d² ≤ 1 - t` of the group implies the three-case bound of the form, and the pair
`t = 3/5`, `d = 13/20` satisfies only the latter.
-/

noncomputable section

@[expose] public section

namespace Omega

namespace OrderedRingOps

open Omega.Polynomial

variable {A : Type} {relation : A → A → Prop} {o : OrderedRingOps A relation}

/-- In a linearly ordered commutative ring, `0 ≤ t` and `d² ≤ 1 - t` imply the three-case bound
for transported readings. -/
theorem transportedCap_of_le (law : o.Laws) {t d : A} (ht : o.le o.ring.zero t)
    (hd : o.le (o.ring.square d) (o.ring.sub o.ring.one t)) :
    TransportedCap o t (o.ring.square d) :=
  let vars := Variables.cons t (.cons d (.nil o.ring))
  let q := e1.square
  let r := Expr.one.sub e0
  let m := (Expr.two.mul e0).sub .one
  let s := Expr.one.sub e0.square
  have T : o.NonnegAt vars e0 := ht
  have gap : o.NonnegAt vars (r.sub q) := law.nonnegAt_sub (vars := vars) (a := q) (b := r) hd
  have rest : o.NonnegAt vars r := law.nonnegAt_of (law.nonnegAt_add gap
    (law.nonnegAt_square e1)) Omega.rfl
  have both := law.nonnegAt_mul rest T
  And.intro
    (fun h => law.le_of_nonnegAt (vars := vars) (a := q) (b := s.square)
      (law.nonnegAt_of (law.nonnegAt_add gap (law.nonnegAt_mul both (law.nonnegAt_add
        (law.nonnegAt_sub (vars := vars) (a := Expr.two.mul e0) (b := .one) h) both)))
        Omega.rfl))
    (And.intro
      (fun _ _ => law.le_of_nonnegAt (vars := vars) (a := Expr.four.square.mul q)
        (b := ((Expr.one.add Expr.four).sub (Expr.four.mul e0)).square)
        (law.nonnegAt_of (law.nonnegAt_add
          (law.nonnegAt_mul (law.nonnegAt_square Expr.four) gap)
          (law.nonnegAt_square ((Expr.one.add Expr.two).sub (Expr.four.mul e0)))) Omega.rfl))
      (fun _ h =>
        have far : o.NonnegAt vars (m.square.sub (Expr.four.mul s)) :=
          law.nonnegAt_sub (vars := vars) (a := Expr.four.mul s) (b := m.square)
            (law.le_of_not_le h)
        law.le_of_nonnegAt (vars := vars) (a := q) (b := m.square.mul s)
          (law.nonnegAt_of (law.nonnegAt_add gap (law.nonnegAt_mul both
            (law.nonnegAt_add far (law.nonnegAt_mul (law.nonnegAt_of_pos law.posAt_four) both))))
            Omega.rfl)))

end OrderedRingOps

namespace RationalQuat

open FiniteRatio

/-- If two points of a rational quaternion group with positive weights have the readings `t`,
`(1 + d) / 2` and `(1 - d) / 2`, then some nonnegative five-point form has transported readings
with overlap `t` and difference `d`. -/
theorem transportedReadings_of_group {a b t d : FiniteRatio} (ha : Lt zero a) (hb : Lt zero b)
    (y z : Point a b) (hy : (kernel (group a b).one y).Equivalent t)
    (hz : (kernel (group a b).one z).Equivalent (half.mul (one.add d)))
    (hyz : (kernel y z).Equivalent (half.mul (one.sub d))) :
    OrderedRingOps.TransportedReadings ratioOrdered t d :=
  have bounds := bounds_of_readings ha hb y z hy hz hyz
  (OrderedRingOps.exists_transported_readings_iff_cap ratioOrderedLaws positiveInverses t d
    bounds.left).mpr (OrderedRingOps.transportedCap_of_le ratioOrderedLaws bounds.left bounds.right)

/-- The ratio three fifths. -/
def threeFifths : FiniteRatio := ⟨Int.ofNat 3, 4⟩

/-- The ratio thirteen twentieths. -/
def thirteenTwentieths : FiniteRatio := ⟨Int.ofNat 13, 19⟩

private theorem le_of_test {x y : FiniteRatio}
    (h : Eq (ratioOrdered.leTest x y) Bool.true) : Le x y :=
  (ratioOrderedLaws.leTest_iff x y).mp h

private theorem not_le_of_test {x y : FiniteRatio}
    (h : Eq (ratioOrdered.leTest x y) Bool.false) : Not (Le x y) := fun g =>
  Bool.ne_true_of_eq_false h ((ratioOrderedLaws.leTest_iff x y).mpr g)

private theorem example_nonneg : Le zero threeFifths := le_of_test rfl

private theorem example_far : Not (Le (rationalRing.two.mul threeFifths) one) :=
  not_le_of_test rfl

private theorem example_near :
    let R := rationalRing
    let m := R.sub (R.mul R.two threeFifths) R.one
    Le (R.square m)
      (R.mul (R.add R.two R.two) (R.sub R.one (R.square threeFifths))) := le_of_test rfl

private theorem example_equal :
    let R := rationalRing
    let four := R.add R.two R.two
    (four.mul thirteenTwentieths).Equivalent
      (R.sub (R.add R.one four) (four.mul threeFifths)) := rfl

set_option maxRecDepth 4096 in
private theorem example_above : Not (Le (thirteenTwentieths.mul thirteenTwentieths)
    (one.sub threeFifths)) :=
  let c : FiniteRatio := ⟨Int.ofNat 7, 10⟩
  have small : Le c thirteenTwentieths := le_of_test rfl
  have nonneg : Le zero c := le_of_test rfl
  fun h => not_le_of_test (x := c.mul c) (y := one.sub threeFifths) rfl
    (le_trans (mul_le_mul small small nonneg (le_trans nonneg small)) h)

/-- The converse fails: for `t = 3/5` and `d = 13/20` a nonnegative five-point form has transported
readings, but no rational quaternion group with positive weights has two points with the readings
`t`, `(1 + d) / 2` and `(1 - d) / 2`. -/
theorem transportedReadings_not_group :
    let t := threeFifths
    let d := thirteenTwentieths
    And (OrderedRingOps.TransportedReadings ratioOrdered t d)
      (Not (Exists (fun a : FiniteRatio => Exists (fun b : FiniteRatio =>
        And (Lt zero a) (And (Lt zero b)
          (Exists (fun y : Point a b => Exists (fun z : Point a b =>
            And ((kernel (group a b).one y).Equivalent t)
              (And ((kernel (group a b).one z).Equivalent (half.mul (one.add d)))
                ((kernel y z).Equivalent (half.mul (one.sub d)))))))))))) :=
  let t := threeFifths
  let d := thirteenTwentieths
  let R := rationalRing
  let four := R.add R.two R.two
  have middle : Le ((four.mul four).mul (d.mul d))
      ((R.sub (R.add one four) (four.mul t)).mul (R.sub (R.add one four) (four.mul t))) :=
    le_of_equivalent (equivalent_trans
      (Polynomial.prove rationalRing rationalRingLaws
        (.cons four (.cons d (.nil rationalRing)))
        (.mul (.mul Polynomial.e0 Polynomial.e0) (.mul Polynomial.e1 Polynomial.e1))
        (.mul (.mul Polynomial.e0 Polynomial.e1) (.mul Polynomial.e0 Polynomial.e1)) rfl)
      (rationalRingLaws.mul_congr example_equal example_equal))
  And.intro
    ((OrderedRingOps.exists_transported_readings_iff_cap ratioOrderedLaws positiveInverses t d
        example_nonneg).mpr
      (And.intro (fun h => (example_far h).elim)
        (And.intro (fun _ _ => middle) (fun _ h => (h example_near).elim))))
    (fun h => example_above ((exists_quaternion_overlap_contrast t d).mp h).right)

end RationalQuat
end Omega
