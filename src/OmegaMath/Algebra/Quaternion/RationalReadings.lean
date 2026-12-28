/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

import all OmegaInit.Prelude
public import OmegaMath.Algebra.Quaternion.RationalKernel

/-!
Omega original.

For `0 ≤ t` and `d² ≤ 1 - t` we construct positive weights and norm-one rational quaternions
with kernel readings `t`, `(1 + d) / 2` and `(1 - d) / 2`. Conversely, `bounds_of_readings`
recovers both inequalities from these readings when both weights are positive.
-/

noncomputable section

@[expose] public section

namespace Omega.RationalQuat

open FiniteRatio
open Polynomial (Expr Variables e0 e1 e2 e3 e4 e5 e6 e7)

/-! ### A positive weight for a nonnegative ratio -/

/-- A Boolean test for ratios with the value zero. -/
def isZero (x : FiniteRatio) : Bool :=
  Int.rec (motive := fun _ => Bool)
    (fun n => Nat.rec (motive := fun _ => Bool) Bool.true (fun _ _ => Bool.false) n)
    (fun _ => Bool.false) x.num

/-- The test is true exactly at the ratios equivalent to zero. -/
theorem isZero_iff (x : FiniteRatio) : Iff (Eq (isZero x) Bool.true) (x.Equivalent zero) :=
  have impossible : ∀ {p : Prop}, Eq Bool.false Bool.true → p :=
    fun h => False.elim (Bool.ne_true_of_eq_false rfl h)
  Iff.trans
    (Int.rec (motive := fun i => ∀ p, Iff (Eq (isZero ⟨i, p⟩) Bool.true) (Eq i (Int.ofNat 0)))
      (fun n p => Nat.rec (motive := fun n =>
          Iff (Eq (isZero ⟨Int.ofNat n, p⟩) Bool.true) (Eq (Int.ofNat n) (Int.ofNat 0)))
        (Iff.intro (fun _ => rfl) (fun _ => rfl))
        (fun _ _ => Iff.intro impossible
          (fun h => impossible (congrArg (fun i => isZero ⟨i, 0⟩) h))) n)
      (fun _ _ => Iff.intro impossible
        (fun h => impossible (congrArg (fun i => isZero ⟨i, 0⟩) h))) x.num x.denPred)
    equivalent_zero_iff_num_eq_zero.symm

/-- The weight for a ratio: the ratio itself, or one when it is zero. -/
def weight (x : FiniteRatio) : FiniteRatio :=
  Bool.rec (motive := fun _ => FiniteRatio) x one (isZero x)

/-- The coordinate for a ratio: one, or zero when the ratio is zero. -/
def level (x : FiniteRatio) : FiniteRatio :=
  Bool.rec (motive := fun _ => FiniteRatio) one zero (isZero x)

/-- The weight times the square of the coordinate is the ratio. -/
theorem weight_level (x : FiniteRatio) :
    ((weight x).mul ((level x).mul (level x))).Equivalent x :=
  Bool.rec (motive := fun z => Eq (isZero x) z →
      ((Bool.rec (motive := fun _ => FiniteRatio) x one z).mul
        ((Bool.rec (motive := fun _ => FiniteRatio) one zero z).mul
          (Bool.rec (motive := fun _ => FiniteRatio) one zero z))).Equivalent x)
    (fun _ => rationalRingLaws.trans (rationalRingLaws.mul_congr (rationalRingLaws.refl x)
      (rationalRingLaws.mul_one one)) (rationalRingLaws.mul_one x))
    (fun h => equivalent_symm ((isZero_iff x).mp h)) (isZero x) rfl

/-- The weight for a nonnegative ratio is positive. -/
theorem weight_pos {x : FiniteRatio} (h : Le zero x) : Lt zero (weight x) :=
  Bool.rec (motive := fun z => Eq (isZero x) z →
      Lt zero (Bool.rec (motive := fun _ => FiniteRatio) x one z))
    (fun e => (equivalent_or_lt_of_le h).elim
      (fun g => False.elim (Bool.ne_true_of_eq_false e
        ((isZero_iff x).mpr (equivalent_symm g)))) (fun g => g))
    (fun _ => zero_lt_one) (isZero x) rfl

/-! ### The construction -/

/-- The inner product `2 t - 1` of the unit and the first point. -/
def overlap (t : FiniteRatio) : FiniteRatio := (t.add t).sub one

/-- The square length `1 - (2 t - 1)²` left for the first imaginary direction. -/
def firstRest (t : FiniteRatio) : FiniteRatio := one.sub ((overlap t).mul (overlap t))

/-- The slope `d / (2 (1 - t))` of the second point along the first imaginary direction. -/
def slope (t d : FiniteRatio) : FiniteRatio :=
  d.mul ((one.sub t).add (one.sub t)).inv

/-- The square length left for the second imaginary direction; for `t < 1` its value is
`1 - d² / (1 - t)`. -/
def secondRest (t d : FiniteRatio) : FiniteRatio :=
  (one.sub (d.mul d)).sub ((slope t d).mul ((slope t d).mul (firstRest t)))

/-- The weight `a` chosen for the readings, so that `i² = -a`. -/
def firstWeight (t : FiniteRatio) : FiniteRatio := weight (firstRest t)

/-- The weight `b` chosen for the readings, so that `j² = -b`. -/
def secondWeight (t d : FiniteRatio) : FiniteRatio := weight (secondRest t d)

/-- The first point, with real part `2 t - 1` and the rest of its length along `i`. -/
def firstPoint (t d : FiniteRatio) : Point (firstWeight t) (secondWeight t d) where
  val := ⟨overlap t, level (firstRest t), zero, zero⟩
  unit :=
    modulo (c := one) (weight_level (firstRest t))
      (Polynomial.prove rationalRing rationalRingLaws
        (.cons (firstWeight t) (.cons (secondWeight t d) (.cons (overlap t)
          (.cons (level (firstRest t)) (.nil rationalRing)))))
        (.add (.add (.add (.mul e2 e2) (.mul e0 (.mul e3 e3))) (.mul e1 (.mul .zero .zero)))
          (.mul (.mul e0 e1) (.mul .zero .zero)))
        (.add .one (.mul .one (.sub (.mul e0 (.mul e3 e3)) (.sub .one (.mul e2 e2))))) rfl)

/-- The second point, with real part `d`, a part along `i` and the rest of its length along
`j`. -/
def secondPoint (t d : FiniteRatio) : Point (firstWeight t) (secondWeight t d) where
  val := ⟨d, ((slope t d).mul (level (firstRest t))).neg, level (secondRest t d), zero⟩
  unit :=
    let l := slope t d
    modulo (c := l.mul l) (weight_level (firstRest t))
      (modulo (c := one) (weight_level (secondRest t d))
        (Polynomial.prove rationalRing rationalRingLaws
          (.cons (firstWeight t) (.cons (secondWeight t d) (.cons d (.cons l
            (.cons (level (firstRest t)) (.cons (level (secondRest t d))
              (.cons (firstRest t) (.nil rationalRing))))))))
          (.add (.add (.add (.mul e2 e2)
                (.mul e0 (.mul (.neg (.mul e3 e4)) (.neg (.mul e3 e4)))))
              (.mul e1 (.mul e5 e5))) (.mul (.mul e0 e1) (.mul .zero .zero)))
          (.add (.add .one (.mul (.mul e3 e3) (.sub (.mul e0 (.mul e4 e4)) e6)))
            (.mul .one (.sub (.mul e1 (.mul e5 e5))
              (.sub (.sub .one (.mul e2 e2)) (.mul e3 (.mul e3 e6)))))) rfl))

/-! ### The conditions on the readings -/

private theorem law : rationalRing.Laws := rationalRingLaws

section Conditions

variable {t d : FiniteRatio} (hd : Le (d.mul d) (one.sub t))
include hd

private theorem rest_nonneg : Le zero (one.sub t) := le_trans (square_nonneg d) hd

private theorem contrast_zero (h : zero.Equivalent (one.sub t)) : d.Equivalent zero :=
  (mul_eq_zero_iff.mp (le_antisymm
    (le_congr (law.refl (d.mul d)) (law.symm h) hd) (square_nonneg d))).elim
    (fun e => e) (fun e => e)

omit hd in
private theorem doubled_ne (h : Lt zero (one.sub t)) :
    (((one.sub t).add (one.sub t)).mul ((one.sub t).add (one.sub t)).inv).Equivalent one :=
  mul_inv_cancel_of_ne (ne_zero_of_pos (lt_of_lt_of_le h
    (le_congr (law.add_zero (one.sub t)) (law.refl _) (add_le_add_left h.left (one.sub t)))))

/-- The slope times the square length along `i` is `2 t d`. -/
theorem slope_mul_firstRest :
    ((slope t d).mul (firstRest t)).Equivalent ((t.add t).mul d) :=
  let g := ((one.sub t).add (one.sub t)).inv
  let vars := Variables.cons t (.cons d (.cons g (.nil rationalRing)))
  let c := Expr.sub (.add e0 e0) .one
  let l := Expr.mul (.mul e1 e2) (.sub .one (.mul c c))
  let m := Expr.add (.sub .one e0) (.sub .one e0)
  (equivalent_or_lt_of_le (rest_nonneg hd)).elim
    (fun h => modulo (c := (g.mul (firstRest t)).sub (t.add t)) (contrast_zero hd h)
      (Polynomial.prove rationalRing law vars l
        (.add (.mul (.add e0 e0) e1)
          (.mul (.sub (.mul e2 (.sub .one (.mul c c))) (.add e0 e0)) (.sub e1 .zero))) rfl))
    (fun h => modulo (c := (t.add t).mul d) (doubled_ne h)
      (Polynomial.prove rationalRing law vars l
        (.add (.mul (.add e0 e0) e1)
          (.mul (.mul (.add e0 e0) e1) (.sub (.mul m e2) .one))) rfl))

/-- The square length left for the second imaginary direction is nonnegative. -/
theorem secondRest_nonneg : Le zero (secondRest t d) :=
  let g := ((one.sub t).add (one.sub t)).inv
  let l := slope t d
  let vars := Variables.cons t (.cons d (.cons g (.nil rationalRing)))
  let m := Expr.add (.sub .one e0) (.sub .one e0)
  have reduced : (secondRest t d).Equivalent
      ((one.sub (d.mul d)).sub (l.mul ((t.add t).mul d))) :=
    law.sub_congr (law.refl _) (law.mul_congr (law.refl l) (slope_mul_firstRest hd))
  (equivalent_or_lt_of_le (rest_nonneg hd)).elim
    (fun h => le_congr (law.refl zero) (law.symm (law.trans reduced
      (modulo (c := (d.add (l.mul (t.add t))).neg) (contrast_zero hd h)
        (Polynomial.prove rationalRing law (.cons t (.cons d (.cons l (.nil rationalRing))))
          (.sub (.sub .one (.mul e1 e1)) (.mul e2 (.mul (.add e0 e0) e1)))
          (.add .one (.mul (.neg (.add e1 (.mul e2 (.add e0 e0)))) (.sub e1 .zero))) rfl))))
      zero_le_one)
    (fun h =>
      have unit := doubled_ne h
      have twice : Lt zero ((one.sub t).add (one.sub t)) := lt_of_lt_of_le h
        (le_congr (law.add_zero (one.sub t)) (law.refl _)
          (add_le_add_left h.left (one.sub t)))
      have inverse : Le zero g := (inv_pos_iff.mpr twice).left
      le_congr (law.refl zero) (law.symm (law.trans reduced
        (modulo (c := (d.mul d).sub one) unit
          (Polynomial.prove rationalRing law vars
            (.sub (.sub .one (.mul e1 e1)) (.mul (.mul e1 e2) (.mul (.add e0 e0) e1)))
            (.add (.mul (.add e2 e2) (.sub (.sub .one e0) (.mul e1 e1)))
              (.mul (.sub (.mul e1 e1) .one) (.sub (.mul m e2) .one))) rfl))))
        (mul_nonneg (ratioCone.nonneg_add inverse inverse) (sub_nonneg_iff.mpr hd)))

/-- The second weight is positive. -/
theorem secondWeight_pos : Lt zero (secondWeight t d) := weight_pos (secondRest_nonneg hd)

/-- The first weight is positive when `t` is also nonnegative. -/
theorem firstWeight_pos (ht : Le zero t) : Lt zero (firstWeight t) :=
  weight_pos (le_congr (law.refl zero)
    (Polynomial.prove rationalRing law (.cons t (.nil rationalRing))
      (.mul (.add e0 e0) (.add (.sub .one e0) (.sub .one e0)))
      (.sub .one (.mul (.sub (.add e0 e0) .one) (.sub (.add e0 e0) .one))) rfl)
    (mul_nonneg (ratioCone.nonneg_add ht ht)
      (ratioCone.nonneg_add (rest_nonneg hd) (rest_nonneg hd))))

/-- The reading between the two points is `(1 - d) / 2`. -/
theorem reading_between :
    (kernel (firstPoint t d) (secondPoint t d)).Equivalent (half.mul (one.sub d)) :=
  let l := slope t d
  modulo (c := (half.mul l).neg) (weight_level (firstRest t))
    (modulo (c := half.neg) (slope_mul_firstRest hd)
      (Polynomial.prove rationalRing law
        (.cons (firstWeight t) (.cons (secondWeight t d) (.cons t (.cons d (.cons l
          (.cons (level (firstRest t)) (.cons (level (secondRest t d))
            (.cons half (.cons (firstRest t) (.nil rationalRing))))))))))
        (.mul e7 (.add .one (.add (.add (.add (.mul (.sub (.add e2 e2) .one) e3)
              (.mul e0 (.mul e5 (.neg (.mul e4 e5))))) (.mul e1 (.mul .zero e6)))
            (.mul (.mul e0 e1) (.mul .zero .zero)))))
        (.add (.add (.mul e7 (.sub .one e3))
            (.mul (.neg (.mul e7 e4)) (.sub (.mul e0 (.mul e5 e5)) (.var 8))))
          (.mul (.neg e7) (.sub (.mul e4 (.var 8)) (.mul (.add e2 e2) e3)))) rfl))

end Conditions

private theorem dot_one {a b : FiniteRatio} (x : Point a b) :
    (dot (group a b).one x).Equivalent x.val.re :=
  Polynomial.prove rationalRing law
    (.cons a (.cons b (.cons x.val.re (.cons x.val.im₁ (.cons x.val.im₂ (.cons x.val.im₃
      (.nil rationalRing)))))))
    (.add (.add (.add (.mul .one e2) (.mul e0 (.mul .zero e3))) (.mul e1 (.mul .zero e4)))
      (.mul (.mul e0 e1) (.mul .zero e5))) e2 rfl

private theorem kernel_one {a b : FiniteRatio} (x : Point a b) :
    (kernel (group a b).one x).Equivalent (half.mul (one.add x.val.re)) :=
  law.mul_congr (law.refl half) (law.add_congr (law.refl one) (dot_one x))

/-- The reading between the unit and the first point is `t`. -/
theorem reading_first (t d : FiniteRatio) :
    (kernel (group (firstWeight t) (secondWeight t d)).one (firstPoint t d)).Equivalent t :=
  law.trans (kernel_one (firstPoint t d)) (modulo (c := t) half_add_half
    (Polynomial.prove rationalRing law (.cons half (.cons t (.nil rationalRing)))
      (.mul e0 (.add .one (.sub (.add e1 e1) .one)))
      (.add e1 (.mul e1 (.sub (.add e0 e0) .one))) rfl))

/-- The reading between the unit and the second point is `(1 + d) / 2`. -/
theorem reading_second (t d : FiniteRatio) :
    (kernel (group (firstWeight t) (secondWeight t d)).one (secondPoint t d)).Equivalent
      (half.mul (one.add d)) :=
  kernel_one (secondPoint t d)

/-- For ratios `0 ≤ t` and `d² ≤ 1 - t` the norm-one group with the weights `firstWeight t` and
`secondWeight t d` satisfies the group laws up to coordinatewise comparison and is not
commutative; its kernel `(1 + ⟨x, y⟩) / 2` is the weighted sum of five feature products with
nonnegative weights, is symmetric, bi-invariant, between zero and one, one exactly on the
diagonal and zero at the negative of the unit, and its readings at the unit, `firstPoint t d` and
`secondPoint t d` are `t`, `(1 + d) / 2` and `(1 - d) / 2`; semidefiniteness is over
coefficient rings in `Type`. -/
theorem group_kernel_with_readings (t d : FiniteRatio) (ht : Le zero t)
    (hd : Le (d.mul d) (one.sub t)) :
    let a := firstWeight t
    let b := secondWeight t d
    let G := group a b
    let u := turnFirst b (firstWeight_pos hd ht)
    let v := turnSecond a (secondWeight_pos hd)
    let y := firstPoint t d
    let z := secondPoint t d
    And (And G.Laws (Not (G.eqv (G.mul u v) (G.mul v u))))
      (And (And (∀ k, Le zero (featureWeight a b k))
          (∀ p q : Point a b, (kernel p q).Equivalent (sumRange zero FiniteRatio.add
            (fun k => (featureWeight a b k).mul ((feature k p).mul (feature k q))) 5)))
        (And (SeparatedBiInvariantKernel G kernel)
          (And ((kernel G.one (UnitQuat.neg rationalRingLaws G.one)).Equivalent zero)
            (And ((kernel G.one y).Equivalent t)
              (And ((kernel G.one z).Equivalent (half.mul (one.add d)))
                ((kernel y z).Equivalent (half.mul (one.sub d)))))))) :=
  have ha := firstWeight_pos hd ht
  have hb := secondWeight_pos hd
  And.intro (And.intro (UnitQuat.group_laws law) (turns_not_commuting ha hb))
    (And.intro (And.intro (featureWeight_nonneg ha hb) kernel_features)
      (And.intro (kernel_separated ha hb) (And.intro (kernel_neg_one _ _)
        (And.intro (reading_first t d) (And.intro (reading_second t d)
          (reading_between hd))))))

/-- For ratios `0 ≤ t` and `d² ≤ 1 - t` some norm-one group of rational quaternions with positive
weights, not commutative, has a separated bi-invariant positive semidefinite kernel that vanishes
at some element and has the readings `t`, `(1 + d) / 2` and `(1 - d) / 2` at two elements;
semidefiniteness is over coefficient rings in `Type`. -/
theorem exists_rational_group_kernel_with_readings (t d : FiniteRatio) (ht : Le zero t)
    (hd : Le (d.mul d) (one.sub t)) :
    Exists (fun a : FiniteRatio => Exists (fun b : FiniteRatio =>
      let G := group a b
      And (And (Lt zero a) (Lt zero b)) (And G.Laws (And (SeparatedBiInvariantKernel G kernel)
        (And (Exists (fun p : Point a b => (kernel G.one p).Equivalent zero))
          (And (Exists (fun u : Point a b => Exists (fun v : Point a b =>
              Not (G.eqv (G.mul u v) (G.mul v u)))))
            (Exists (fun y : Point a b => Exists (fun z : Point a b =>
              And ((kernel G.one y).Equivalent t)
                (And ((kernel G.one z).Equivalent (half.mul (one.add d)))
                  ((kernel y z).Equivalent (half.mul (one.sub d))))))))))))) :=
  have h := group_kernel_with_readings t d ht hd
  Exists.intro (firstWeight t) (Exists.intro (secondWeight t d)
    (And.intro (And.intro (firstWeight_pos hd ht) (secondWeight_pos hd))
      (And.intro h.left.left (And.intro h.right.right.left
        (And.intro (Exists.intro _ h.right.right.right.left)
          (And.intro (Exists.intro _ (Exists.intro _ h.left.right))
            (Exists.intro _ (Exists.intro _ h.right.right.right.right))))))))

/-- With positive weights, readings of the form `t`, `(1 + d) / 2` and `(1 - d) / 2` require
`0 ≤ t` and `d² ≤ 1 - t`, because `(1 - t) - d²` is a quarter of the norm of `1 - y - 2 d z`. -/
theorem bounds_of_readings {a b t d : FiniteRatio} (ha : Lt zero a) (hb : Lt zero b)
    (y z : Point a b) (hy : (kernel (group a b).one y).Equivalent t)
    (hz : (kernel (group a b).one z).Equivalent (half.mul (one.add d)))
    (hyz : (kernel y z).Equivalent (half.mul (one.sub d))) :
    And (Le zero t) (Le (d.mul d) (one.sub t)) :=
  let i := (group a b).one
  let P := dot i y
  let Q := dot i z
  let R := dot y z
  let s := (d.add d).neg
  let w := WeightedQuat.add rationalRing i.val (WeightedQuat.scale rationalRing one.neg y.val)
  have first := WeightedQuat.norm_add_scale (a := a) (b := b) law one.neg i.val y.val
  have cross := WeightedQuat.inner_add_scale_left (a := a) (b := b) law one.neg i.val y.val z.val
  have whole := WeightedQuat.norm_add_scale (a := a) (b := b) law s w z.val
  have value := law.trans whole (law.add_congr (law.add_congr
    (law.trans first (law.add_congr (law.add_congr i.unit (law.refl _))
      (law.mul_congr (law.refl _) y.unit)))
    (law.mul_congr (law.refl _) (law.mul_congr (law.refl s) cross)))
    (law.mul_congr (law.refl _) z.unit))
  let q := half.mul half
  let cert := (half.mul ((((one.sub P).sub ((d.add d).mul Q)).add ((d.add d).mul R)).add
    ((d.add d).mul d))).add (one.sub (d.mul d))
  let C := Expr.add (.mul e0 (.add (.add (.sub (.sub .one e3) (.mul (.add e2 e2) e4))
    (.mul (.add e2 e2) e5)) (.mul (.add e2 e2) e2))) (.sub .one (.mul e2 e2))
  let S := Expr.neg (.add e2 e2)
  let D := Expr.sub (.add e0 e0) .one
  have target : (q.mul (WeightedQuat.norm rationalRing a b
      (WeightedQuat.add rationalRing w (WeightedQuat.scale rationalRing s z.val)))).Equivalent
      ((one.sub t).sub (d.mul d)) :=
    law.trans (law.mul_congr (law.refl q) value)
      (modulo (c := one.neg) hy (modulo (c := (d.add d).neg) hz (modulo (c := d.add d) hyz
        (modulo (c := cert) half_add_half
          (Polynomial.prove rationalRing law
            (.cons half (.cons t (.cons d (.cons P (.cons Q (.cons R (.nil rationalRing)))))))
            (.mul (.mul e0 e0) (.add (.add
                (.add (.add .one (.mul Expr.two (.mul (.neg .one) e3)))
                  (.mul (.mul (.neg .one) (.neg .one)) .one))
                (.mul Expr.two (.mul S (.add e4 (.mul (.neg .one) e5)))))
              (.mul (.mul S S) .one)))
            (.add (.add (.add (.add (.sub (.sub .one e1) (.mul e2 e2))
                (.mul (.neg .one) (.sub (.mul e0 (.add .one e3)) e1)))
                (.mul S (.sub (.mul e0 (.add .one e4)) (.mul e0 (.add .one e2)))))
                (.mul (.add e2 e2) (.sub (.mul e0 (.add .one e5)) (.mul e0 (.sub .one e2)))))
              (.mul C D)) rfl)))))
  And.intro
    (le_congr (law.refl zero) hy ((kernel_separated ha hb).nonneg i y))
    (sub_nonneg_iff.mp (le_congr (law.refl zero) target
      (mul_nonneg (mul_nonneg half_nonneg half_nonneg) (norm_nonneg ha hb _))))

/-- Positive weights and two points of norm one with the readings `t`, `(1 + d) / 2` and
`(1 - d) / 2` exist exactly when `0 ≤ t` and `d² ≤ 1 - t`. -/
theorem exists_quaternion_overlap_contrast (t d : FiniteRatio) :
    Iff
      (Exists (fun a : FiniteRatio => Exists (fun b : FiniteRatio =>
        And (Lt zero a) (And (Lt zero b)
          (Exists (fun y : Point a b => Exists (fun z : Point a b =>
            And ((kernel (group a b).one y).Equivalent t)
              (And ((kernel (group a b).one z).Equivalent (half.mul (one.add d)))
                ((kernel y z).Equivalent (half.mul (one.sub d)))))))))))
      (And (Le zero t) (Le (d.mul d) (one.sub t))) :=
  Iff.intro
    (fun h => h.elim (fun _ h => h.elim (fun _ h => h.right.right.elim (fun y g =>
      g.elim (fun z k => bounds_of_readings h.left h.right.left y z k.left k.right.left
        k.right.right)))))
    (fun h => Exists.intro (firstWeight t) (Exists.intro (secondWeight t d)
      (And.intro (firstWeight_pos h.right h.left) (And.intro (secondWeight_pos h.right)
        (Exists.intro (firstPoint t d) (Exists.intro (secondPoint t d)
          (And.intro (reading_first t d) (And.intro (reading_second t d)
            (reading_between h.right)))))))))

end Omega.RationalQuat
