/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Functions.Arctangent.Addition
public import OmegaMath.Calculus.Functions.Pi.Zeros

/-!
Omega original.

The arctangent as the inverse of the tangent. All values of the arctangent lie strictly between
`-pi / 2` and `pi / 2`, and `arctan x = y` holds exactly when `y` lies strictly between these bounds
and `sin y = x cos y`. Every number between the bounds is a value. If `x y = 1`, the sum
`arctan x + arctan y` is `pi / 2` for positive `x` and `-pi / 2` for negative `x`. Under the
equation `z (1 - x y) = x + y` the addition formula `arctan x + arctan y = arctan z` holds exactly
when `x y < 1`.
-/

noncomputable section

@[expose] public section

namespace Omega.Pi

open Omega.Polynomial (Variables Expr prove proveOf proveOf₂ e0 e1 e2 e3 e4 e5)
open FiniteRatio (Le Lt Equivalent zero one)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Inside Overlap AvoidsZero point inside_refl)
open RatioInterval.Sequence (ConvergentSequence convergentRing convergentRingLaws constantSequence)
open RatioInterval.Sequence (const Convergent convergent_const AtMost Precedes)
open Integral (StreamExtension)
open Arctangent (arctan)

variable {X Y Z : ConvergentSequence}

/-! ### Laws of `arctanOf` -/

/-- `arctan(-x) = -arctan x`. -/
theorem arctanOf_neg (X : ConvergentSequence) :
    convergentRing.eqv (arctanOf (convergentRing.neg X)) (convergentRing.neg (arctanOf X)) :=
  fun n => Arctangent.overlap_arctan_neg _ _ ((convergentRing.neg X).property.ordered n)
    (X.property.ordered n) (inside_first (convergentRing.neg X) n) (inside_first X n)
    ((RatioInterval.overlap_self_iff _).mpr ((convergentRing.neg X).property.ordered n)) n n

/-- `arctan 0 = 0`. -/
theorem arctanOf_zero : convergentRing.eqv (arctanOf convergentRing.zero) convergentRing.zero :=
  Arctangent.hasValue_arctan_zero (D := point zero)

/-- The arctangent is strictly increasing: `arctan x < arctan y` exactly when `x < y`. -/
theorem arctanOf_less_iff : Iff (Less (arctanOf X) (arctanOf Y)) (Less X Y) :=
  Arctangent.precedes_arctan_iff X.property Y.property (inside_first X) (inside_first Y)

/-- `sin(arctan x) = x cos(arctan x)`. -/
theorem sinOf_arctanOf (X : ConvergentSequence) : convergentRing.eqv (sinOf (arctanOf X))
    (convergentRing.mul X (cosOf (arctanOf X))) :=
  Arctangent.sin_arctan X.property (inside_first X) (arctanOf X).property
    (inside_first (arctanOf X)) (convergentRingLaws.refl (arctanOf X))

/-- `cos(arctan x)` is positive. -/
theorem cosOf_arctanOf_pos (X : ConvergentSequence) :
    Less convergentRing.zero (cosOf (arctanOf X)) :=
  Arctangent.cos_arctan_pos X.property (inside_first X) (arctanOf X).property
    (inside_first (arctanOf X)) (convergentRingLaws.refl (arctanOf X))

/-- `arctan x + arctan y = arctan z` if `x y < 1` and `z (1 - x y) = x + y`. -/
theorem arctanOf_add (h : Less (convergentRing.mul X Y) convergentRing.one)
    (e : convergentRing.eqv (convergentRing.mul Z (convergentRing.add convergentRing.one
      (convergentRing.neg (convergentRing.mul X Y)))) (convergentRing.add X Y)) :
    convergentRing.eqv (convergentRing.add (arctanOf X) (arctanOf Y)) (arctanOf Z) :=
  Arctangent.arctan_add X.property Y.property Z.property (inside_first X) (inside_first Y)
    (inside_first Z) h e

/-! ### Values at rational numbers -/

/-- The arctangent of a rational number. -/
private def at_ (x : FiniteRatio) : ConvergentSequence := arctanOf (constantSequence x)

private theorem at_add {x y z : FiniteRatio} (h : Lt (x.mul y) one)
    (e : Equivalent (z.mul (one.sub (x.mul y))) (x.add y)) :
    convergentRing.eqv (convergentRing.add (at_ x) (at_ y)) (at_ z) :=
  Arctangent.arctan_add_rational h e (inside_refl _) (inside_refl _) (inside_refl _)

private theorem add_pos {a b : FiniteRatio} (ha : Lt zero a) (hb : Lt zero b) :
    Lt zero (a.add b) :=
  FiniteRatio.lt_of_lt_of_le ha (FiniteRatio.le_congr (rationalRingLaws.add_zero a)
    (equivalent_refl _) (FiniteRatio.add_le_add_left (FiniteRatio.le_of_lt hb) a))

private theorem at_complement {x : FiniteRatio} (hx : Lt zero x) :
    convergentRing.eqv (convergentRing.add (at_ x) (at_ x.inv)) halfElement :=
  let s := x.add one
  let z := (x.sub one).mul s.inv
  have ps : Lt zero s := add_pos hx FiniteRatio.zero_lt_one
  have us : Equivalent (s.mul s.inv) one :=
    FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos ps)
  have ux : Equivalent (x.mul x.inv) one :=
    FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos hx)
  have is : Lt zero s.inv := FiniteRatio.inv_pos_iff.mpr ps
  let vars := Variables.cons x (.cons s.inv (.cons x.inv (.nil rationalRing)))
  let S : Expr := e0.add .one
  let z' : Expr := (e0.sub .one).mul e1
  have small : Lt (one.mul z) one := FiniteRatio.sub_pos_iff.mp (FiniteRatio.lt_congr
    (equivalent_refl zero) (proveOf rationalRingLaws vars (e1.add e1)
      (Expr.one.sub (Expr.one.mul z')) .one (S.mul e1) .one us rfl) (add_pos is is))
  have small' : Lt (one.mul z.neg) one :=
    have p := FiniteRatio.mul_pos hx is
    FiniteRatio.sub_pos_iff.mp (FiniteRatio.lt_congr
      (equivalent_refl zero) (proveOf rationalRingLaws vars ((e0.mul e1).add (e0.mul e1))
        (Expr.one.sub (Expr.one.mul z'.neg)) .one (S.mul e1) .one us rfl) (add_pos p p))
  have first : Equivalent (x.mul (one.sub (one.mul z))) (one.add z) :=
    proveOf rationalRingLaws vars (e0.mul (Expr.one.sub (Expr.one.mul z'))) (Expr.one.add z')
      (e0.sub .one).neg (S.mul e1) .one us rfl
  have second : Equivalent (x.inv.mul (one.sub (one.mul z.neg))) (one.add z.neg) :=
    proveOf₂ rationalRingLaws vars (e2.mul (Expr.one.sub (Expr.one.mul z'.neg)))
      (Expr.one.add z'.neg) e2.neg (e0.mul (Expr.one.sub (Expr.one.mul z'))) (Expr.one.add z')
      (Expr.one.sub z') (e0.mul e2) .one first ux rfl
  have a := at_add small first
  have b := at_add small' second
  have c : convergentRing.eqv (at_ z.neg) (convergentRing.neg (at_ z)) :=
    arctanOf_neg (constantSequence z)
  have q : convergentRing.eqv halfElement (convergentRing.add (at_ one) (at_ one)) := halfPi_eq
  LinearForms.proveOf₄ convergentRingLaws
    (.cons (at_ x) (.cons (at_ x.inv) (.cons (at_ z) (.cons (at_ z.neg) (.cons (at_ one)
      (.cons halfElement (.nil convergentRing)))))))
    (e0.add e1) e5 Expr.one.neg (e4.add e2) e0 Expr.one.neg (e4.add e3) e1
    .one e3 e2.neg Expr.one.neg e5 (e4.add e4) a b c q rfl

/-! ### The range of the arctangent -/

/-- All values of the arctangent are less than `pi / 2`. -/
theorem arctanOf_less_halfPi (X : ConvergentSequence) : Less (arctanOf X) halfElement :=
  let u := FiniteRatio.max one (X.val Nat.zero).upper
  have pu : Lt zero u := FiniteRatio.lt_of_lt_of_le FiniteRatio.zero_lt_one
    (FiniteRatio.le_max_left _ _)
  have iu : Lt zero u.inv := FiniteRatio.inv_pos_iff.mpr pu
  let A := at_ u
  let B := at_ u.inv
  have below : AtMost (arctanOf X).val A.val :=
    RatioInterval.Sequence.atMost_iff_not_precedes.mpr fun h =>
      (arctanOf_less_iff (X := constantSequence u) (Y := X)).mp h |>.elim fun k hk =>
        FiniteRatio.lt_iff_not_le.mp hk (FiniteRatio.le_trans (X.property.ordered k)
          (FiniteRatio.le_trans (X.property.nested Nat.zero k (Nat.zero_le k)).right
            (FiniteRatio.le_max_right _ _)))
  have positive : Less convergentRing.zero B :=
    ((arctanOf_less_iff (X := convergentRing.zero) (Y := constantSequence u.inv)).mpr
      (RatioInterval.Sequence.precedes_const_iff.mpr iu)).congr arctanOf_zero
        (convergentRingLaws.refl B)
  have strict : Less A halfElement :=
    (positive.add_left A).congr (convergentRingLaws.add_zero A) (at_complement pu)
  below.trans_precedes (arctanOf X).property A.property.nested halfElement.property strict

/-- All values of the arctangent are greater than `-pi / 2`. -/
theorem neg_halfPi_less_arctanOf (X : ConvergentSequence) :
    Less (convergentRing.neg halfElement) (arctanOf X) :=
  (arctanOf_less_halfPi (convergentRing.neg X)).neg.congr (convergentRingLaws.refl _)
    (convergentRingLaws.trans (convergentRingLaws.neg_congr (arctanOf_neg X))
      (convergentRingLaws.neg_neg _))

private theorem add_less {W : ConvergentSequence} (h : Less X Y) (g : Less Z W) :
    Less (convergentRing.add X Z) (convergentRing.add Y W) :=
  ((h.add_left Z).congr (convergentRingLaws.add_comm Z X) (convergentRingLaws.add_comm Z Y)).trans
    (g.add_left Y)

/-- `arctan x = y` holds exactly when `y` lies strictly between `-pi / 2` and `pi / 2` and
`sin y = x cos y`. -/
theorem arctanOf_eq_iff : Iff (convergentRing.eqv (arctanOf X) Y)
    (And (And (Less (convergentRing.neg halfElement) Y) (Less Y halfElement))
      (convergentRing.eqv (sinOf Y) (convergentRing.mul X (cosOf Y)))) :=
  let A := arctanOf X
  Iff.intro
    (fun e => And.intro
      (And.intro ((neg_halfPi_less_arctanOf X).congr (convergentRingLaws.refl _) e)
        ((arctanOf_less_halfPi X).congr e (convergentRingLaws.refl _)))
      (convergentRingLaws.trans (sinOf_congr (convergentRingLaws.symm e))
        (convergentRingLaws.trans (sinOf_arctanOf X)
          (convergentRingLaws.mul_congr (convergentRingLaws.refl X) (cosOf_congr e)))))
    (fun h =>
      let T := convergentRing.add Y (convergentRing.neg A)
      let vars := Variables.cons piElement (.cons halfElement (.nil convergentRing))
      have minus : Less (convergentRing.neg A) halfElement :=
        (neg_halfPi_less_arctanOf X).neg.congr (convergentRingLaws.refl _)
          (convergentRingLaws.neg_neg _)
      have low : Less (convergentRing.neg piElement) T :=
        (add_less h.left.left (arctanOf_less_halfPi X).neg).congr
          (proveOf convergentRingLaws vars (e1.neg.add e1.neg) e0.neg .one e0 (e1.add e1)
            pi_eq rfl) (convergentRingLaws.refl T)
      have high : Less T piElement :=
        (add_less h.left.right minus).congr (convergentRingLaws.refl T)
          (convergentRingLaws.symm pi_eq)
      let sv := Variables.cons X (.cons (sinOf Y) (.cons (cosOf Y) (.cons (sinOf A)
        (.cons (cosOf A) (.nil convergentRing)))))
      have vanish : convergentRing.eqv (sinOf T) convergentRing.zero :=
        convergentRingLaws.trans (sinOf_add Y (convergentRing.neg A))
          (convergentRingLaws.trans (convergentRingLaws.add_congr
            (convergentRingLaws.mul_congr (convergentRingLaws.refl _) (cosOf_neg A))
            (convergentRingLaws.mul_congr (convergentRingLaws.refl _) (sinOf_neg A)))
            (proveOf₂ convergentRingLaws sv ((e1.mul e4).add (e2.mul e3.neg)) .zero
              e4 e1 (e0.mul e2) e2.neg e3 (e0.mul e4) h.right (sinOf_arctanOf X) rfl))
      proveOf convergentRingLaws (.cons A (.cons Y (.nil convergentRing))) e0 e1 Expr.one.neg
        (e1.add e0.neg) .zero (sinOf_eq_zero_of_between low high vanish) rfl)

/-- A positive number has a reciprocal. -/
theorem exists_inverse (h : Less convergentRing.zero X) :
    Exists fun I => convergentRing.eqv (convergentRing.mul X I) convergentRing.one :=
  h.elim fun N hN =>
    let f := RatioInterval.Sequence.shift N
    have cs : Convergent (RatioInterval.Sequence.sample f X.val) :=
      X.property.sample (RatioInterval.Sequence.shift_monotone N) (fun n => Nat.le_add_right n N)
    have inN (n : Nat) : Inside (X.val (f n)) (X.val N) :=
      X.property.nested N (n.add N) (Nat.le_add_left N n)
    have a : AvoidsZero (X.val N) := Logarithm.avoidsZero_of_pos hN (X.property.ordered N)
    let S : ConvergentSequence := ⟨_, cs⟩
    let I : ConvergentSequence := ⟨(StreamExtension.reciprocal (X.val N) a).along S.val,
      (StreamExtension.reciprocal (X.val N) a).convergent_along cs inN⟩
    have unit : convergentRing.eqv (convergentRing.mul S I) convergentRing.one := fun n =>
      (RatioInterval.overlap_mul_inv_one_iff (S.val n)).mpr (fun z =>
        FiniteRatio.ne_zero_of_pos (FiniteRatio.lt_of_lt_of_le hN (inN n).left) z.left)
    have same : convergentRing.eqv X S := fun n =>
      RatioInterval.overlap_symm (RatioInterval.overlap_of_inside (X.property.ordered (f n))
        (inside_refl _) (X.property.nested n (f n) (Nat.le_add_right n N)))
    ⟨I, convergentRingLaws.trans (convergentRingLaws.mul_congr same (convergentRingLaws.refl I))
      unit⟩

/-- Every number strictly between `-pi / 2` and `pi / 2` is the arctangent of a number. -/
theorem exists_arctanOf_eq (h : Less (convergentRing.neg halfElement) Y)
    (g : Less Y halfElement) : Exists fun X => convergentRing.eqv (arctanOf X) Y :=
  have positive : Less convergentRing.zero (cosOf Y) := cos_pos Y.property (inside_first Y) h g
  (exists_inverse positive).elim fun I unit =>
    ⟨convergentRing.mul (sinOf Y) I, arctanOf_eq_iff.mpr (And.intro (And.intro h g)
      (proveOf convergentRingLaws (.cons (sinOf Y) (.cons (cosOf Y) (.cons I
        (.nil convergentRing)))) e0 ((e0.mul e2).mul e1) e0.neg (e1.mul e2) .one unit rfl))⟩

/-- If `x y = 1` and `x` is positive, then `arctan x + arctan y = pi / 2`. -/
theorem arctanOf_add_of_mul_one (h : Less convergentRing.zero X)
    (e : convergentRing.eqv (convergentRing.mul X Y) convergentRing.one) :
    convergentRing.eqv (convergentRing.add (arctanOf X) (arctanOf Y)) halfElement :=
  let A := arctanOf X
  let T := convergentRing.add halfElement (convergentRing.neg A)
  have pA : Less convergentRing.zero A :=
    (arctanOf_less_iff.mpr h).congr arctanOf_zero (convergentRingLaws.refl A)
  have high : Less T halfElement :=
    (pA.neg.add_left halfElement).congr (convergentRingLaws.refl T)
      (prove convergentRing convergentRingLaws (.cons halfElement (.nil convergentRing))
        (e0.add Expr.zero.neg) e0 rfl)
  have pT : Less convergentRing.zero T := (arctanOf_less_halfPi X).sub_pos
  have minus : Less (convergentRing.neg halfElement) convergentRing.zero :=
    (Less.neg (X := convergentRing.zero) (Y := halfElement) halfPi_pos).congr
      (convergentRingLaws.refl _)
      (prove convergentRing convergentRingLaws (.nil convergentRing) Expr.zero.neg .zero rfl)
  have value : convergentRing.eqv (sinOf T) (convergentRing.mul Y (cosOf T)) :=
    convergentRingLaws.trans (sinOf_halfPi_sub A) (convergentRingLaws.symm
      (convergentRingLaws.trans (convergentRingLaws.mul_congr (convergentRingLaws.refl Y)
        (convergentRingLaws.trans (cosOf_halfPi_sub A) (sinOf_arctanOf X)))
        (proveOf convergentRingLaws (.cons X (.cons Y (.cons (cosOf A) (.nil convergentRing))))
          (e1.mul (e0.mul e2)) e2 e2 (e0.mul e1) .one e rfl)))
  have eq : convergentRing.eqv (arctanOf Y) T :=
    arctanOf_eq_iff.mpr (And.intro (And.intro (minus.trans pT) high) value)
  proveOf convergentRingLaws (.cons A (.cons (arctanOf Y) (.cons halfElement
    (.nil convergentRing)))) (e0.add e1) e2 .one e1 (e2.add e0.neg) eq rfl

/-- If `x y = 1` and `x` is negative, then `arctan x + arctan y = -pi / 2`. -/
theorem arctanOf_add_of_mul_one_of_neg (h : Less X convergentRing.zero)
    (e : convergentRing.eqv (convergentRing.mul X Y) convergentRing.one) :
    convergentRing.eqv (convergentRing.add (arctanOf X) (arctanOf Y))
      (convergentRing.neg halfElement) :=
  let N := convergentRing.neg
  have positive : Less convergentRing.zero (N X) := h.neg.congr
    (prove convergentRing convergentRingLaws (.nil convergentRing) Expr.zero.neg .zero rfl)
    (convergentRingLaws.refl _)
  have unit : convergentRing.eqv (convergentRing.mul (N X) (N Y)) convergentRing.one :=
    proveOf convergentRingLaws (.cons X (.cons Y (.nil convergentRing))) (e0.neg.mul e1.neg) .one
      .one (e0.mul e1) .one e rfl
  have turned : convergentRing.eqv (convergentRing.add (N (arctanOf X)) (N (arctanOf Y)))
      halfElement :=
    convergentRingLaws.trans (convergentRingLaws.symm
      (convergentRingLaws.add_congr (arctanOf_neg X) (arctanOf_neg Y)))
      (arctanOf_add_of_mul_one positive unit)
  proveOf convergentRingLaws (.cons (arctanOf X) (.cons (arctanOf Y) (.cons halfElement
    (.nil convergentRing)))) (e0.add e1) e2.neg Expr.one.neg (e0.neg.add e1.neg) e2 turned rfl

/-! ### The addition formula for every product except one -/

/-- If `x y` and `x` are positive, then so is `y`. -/
theorem Less.of_mul_pos (h : Less convergentRing.zero (convergentRing.mul X Y))
    (g : Less convergentRing.zero X) : Less convergentRing.zero Y :=
  (h.later (convergent_const zero).nested (convergentRing.mul X Y).property.nested).elim fun n hn =>
    (g.later (convergent_const zero).nested X.property.nested).elim fun m hm =>
      let k := Nat.max n m
      have product : Lt zero ((X.val k).mul (Y.val k)).lower := hn k (Nat.le_max_left n m)
      have px : Lt zero (X.val k).lower := hm k (Nat.le_max_right n m)
      ⟨k, FiniteRatio.lt_iff_not_le.mpr fun l =>
        FiniteRatio.lt_iff_not_le.mp product (FiniteRatio.le_trans
          (RatioInterval.mul_lower_le_corners (X.val k) (Y.val k)).left.left
          (FiniteRatio.le_congr (equivalent_refl _) (rationalRingLaws.mul_zero _)
            (FiniteRatio.mul_le_mul_of_nonneg_left (FiniteRatio.le_of_lt px) l)))⟩

private theorem cosOf_sum (X Y : ConvergentSequence) :
    convergentRing.eqv (cosOf (convergentRing.add (arctanOf X) (arctanOf Y)))
      (convergentRing.mul (convergentRing.mul (cosOf (arctanOf X)) (cosOf (arctanOf Y)))
        (convergentRing.add convergentRing.one (convergentRing.neg (convergentRing.mul X Y)))) :=
  convergentRingLaws.trans (cosOf_add _ _) (proveOf₂ convergentRingLaws
    (.cons X (.cons Y (.cons (sinOf (arctanOf X)) (.cons (cosOf (arctanOf X))
      (.cons (sinOf (arctanOf Y)) (.cons (cosOf (arctanOf Y)) (.nil convergentRing)))))))
    ((e3.mul e5).add (e2.mul e4).neg) ((e3.mul e5).mul (Expr.one.add (e0.mul e1).neg))
    e4.neg e2 (e0.mul e3) (e0.mul e3).neg e4 (e1.mul e5) (sinOf_arctanOf X) (sinOf_arctanOf Y) rfl)

private theorem sinOf_sum (X Y : ConvergentSequence) :
    convergentRing.eqv (sinOf (convergentRing.add (arctanOf X) (arctanOf Y)))
      (convergentRing.mul (convergentRing.mul (cosOf (arctanOf X)) (cosOf (arctanOf Y)))
        (convergentRing.add X Y)) :=
  convergentRingLaws.trans (sinOf_add _ _) (proveOf₂ convergentRingLaws
    (.cons X (.cons Y (.cons (sinOf (arctanOf X)) (.cons (cosOf (arctanOf X))
      (.cons (sinOf (arctanOf Y)) (.cons (cosOf (arctanOf Y)) (.nil convergentRing)))))))
    ((e2.mul e5).add (e3.mul e4)) ((e3.mul e5).mul (e0.add e1))
    e5 e2 (e0.mul e3) e3 e4 (e1.mul e5) (sinOf_arctanOf X) (sinOf_arctanOf Y) rfl)

/-- Under the equation `z (1 - x y) = x + y` the formula `arctan x + arctan y = arctan z` holds
exactly when `x y < 1`. -/
theorem arctanOf_add_iff (e : convergentRing.eqv (convergentRing.mul Z (convergentRing.add
      convergentRing.one (convergentRing.neg (convergentRing.mul X Y)))) (convergentRing.add X Y)) :
    Iff (convergentRing.eqv (convergentRing.add (arctanOf X) (arctanOf Y)) (arctanOf Z))
      (Less (convergentRing.mul X Y) convergentRing.one) :=
  Iff.intro
    (fun h =>
      let P := convergentRing.mul (cosOf (arctanOf X)) (cosOf (arctanOf Y))
      have pP : Less convergentRing.zero P :=
        Precedes.mul_pos (cosOf (arctanOf X)).property.nested (cosOf (arctanOf X)).property.ordered
          (cosOf (arctanOf Y)).property.nested (cosOf (arctanOf Y)).property.ordered
          (cosOf_arctanOf_pos X) (cosOf_arctanOf_pos Y)
      have product := (cosOf_arctanOf_pos Z).congr (convergentRingLaws.refl convergentRing.zero)
        (convergentRingLaws.trans (cosOf_congr (convergentRingLaws.symm h)) (cosOf_sum X Y))
      Precedes.of_sub_pos (Less.of_mul_pos product pP))
    (fun h => arctanOf_add h e)

/-- If `x y < 1`, the quotient `z` of `x + y` by `1 - x y` exists, and
`arctan x + arctan y = arctan z`. -/
theorem exists_arctanOf_add (h : Less (convergentRing.mul X Y) convergentRing.one) :
    Exists fun Z => And (convergentRing.eqv (convergentRing.mul Z (convergentRing.add
      convergentRing.one (convergentRing.neg (convergentRing.mul X Y)))) (convergentRing.add X Y))
      (convergentRing.eqv (convergentRing.add (arctanOf X) (arctanOf Y)) (arctanOf Z)) :=
  let d := convergentRing.add convergentRing.one (convergentRing.neg (convergentRing.mul X Y))
  have positive : Less convergentRing.zero d := h.sub_pos
  (exists_inverse positive).elim fun I unit =>
    have e : convergentRing.eqv
        (convergentRing.mul (convergentRing.mul (convergentRing.add X Y) I) d)
        (convergentRing.add X Y) :=
      proveOf convergentRingLaws (.cons (convergentRing.add X Y) (.cons d (.cons I
        (.nil convergentRing)))) ((e0.mul e2).mul e1) e0 e0 (e1.mul e2) .one unit rfl
    ⟨convergentRing.mul (convergentRing.add X Y) I, And.intro e (arctanOf_add h e)⟩

/-- If `x` is positive, `x y > 1` and `z (1 - x y) = x + y`, then
`arctan x + arctan y = arctan z + pi`. -/
theorem arctanOf_add_of_one_less (p : Less convergentRing.zero X)
    (h : Less convergentRing.one (convergentRing.mul X Y))
    (e : convergentRing.eqv (convergentRing.mul Z (convergentRing.add convergentRing.one
      (convergentRing.neg (convergentRing.mul X Y)))) (convergentRing.add X Y)) :
    convergentRing.eqv (convergentRing.add (arctanOf X) (arctanOf Y))
      (convergentRing.add (arctanOf Z) piElement) :=
  (exists_inverse p).elim fun I unit =>
    let A := arctanOf X
    let B := arctanOf Y
    let T := convergentRing.add (convergentRing.add A B) (convergentRing.neg piElement)
    let vars := Variables.cons A (.cons B (.cons piElement (.cons halfElement
      (.nil convergentRing))))
    have excess : Less convergentRing.zero (convergentRing.add (convergentRing.mul X Y)
        (convergentRing.neg convergentRing.one)) := h.sub_pos
    -- `1 / x < y`, so `pi / 2 - arctan x = arctan(1 / x) < arctan y`
    have less : Less I Y := Precedes.of_sub_pos (Less.of_mul_pos (X := X)
      (excess.congr (convergentRingLaws.refl _)
        (proveOf convergentRingLaws (.cons X (.cons Y (.cons I (.nil convergentRing))))
          ((e0.mul e1).add Expr.one.neg) (e0.mul (e1.add e2.neg)) .one (e0.mul e2) .one unit
          rfl)) p)
    have sum := arctanOf_add_of_mul_one p unit
    have half_pi : convergentRing.eqv (convergentRing.add (convergentRing.neg piElement)
        halfElement) (convergentRing.neg halfElement) :=
      proveOf convergentRingLaws vars (e2.neg.add e3) e3.neg Expr.one.neg e2 (e3.add e3) pi_eq rfl
    have swap : convergentRing.eqv (convergentRing.add (convergentRing.neg piElement)
        (convergentRing.add A B)) T := convergentRingLaws.add_comm _ _
    have low : Less (convergentRing.neg halfElement) T :=
      (((((arctanOf_less_iff.mpr less).add_left A).congr sum (convergentRingLaws.refl _)).add_left
        (convergentRing.neg piElement)).congr half_pi swap)
    have negative : Less T convergentRing.zero :=
      ((add_less (arctanOf_less_halfPi X) (arctanOf_less_halfPi Y)).add_left
        (convergentRing.neg piElement)).congr swap (proveOf convergentRingLaws vars
          (e2.neg.add (e3.add e3)) .zero Expr.one.neg e2 (e3.add e3) pi_eq rfl)
    have high : Less T halfElement := negative.trans halfPi_pos
    have back : convergentRing.eqv (convergentRing.add A B) (convergentRing.add T piElement) :=
      prove convergentRing convergentRingLaws vars (e0.add e1)
        (((e0.add e1).add e2.neg).add e2) rfl
    let P := convergentRing.mul (cosOf A) (cosOf B)
    have sine : convergentRing.eqv (convergentRing.neg (sinOf T))
        (convergentRing.mul P (convergentRing.add X Y)) :=
      convergentRingLaws.trans (convergentRingLaws.symm (convergentRingLaws.trans
        (sinOf_congr back) (sinOf_add_pi T))) (sinOf_sum X Y)
    have cosine : convergentRing.eqv (convergentRing.neg (cosOf T))
        (convergentRing.mul P (convergentRing.add convergentRing.one
          (convergentRing.neg (convergentRing.mul X Y)))) :=
      convergentRingLaws.trans (convergentRingLaws.symm (convergentRingLaws.trans
        (cosOf_congr back) (cosOf_add_pi T))) (cosOf_sum X Y)
    have value : convergentRing.eqv (sinOf T) (convergentRing.mul Z (cosOf T)) :=
      let d : Expr := Expr.one.add (e0.mul e1).neg
      LinearForms.proveOf₄ convergentRingLaws
        (.cons X (.cons Y (.cons Z (.cons P (.cons (sinOf T) (.cons (cosOf T)
          (.nil convergentRing))))))) e4 (e2.mul e5)
        Expr.one.neg e4.neg (e3.mul (e0.add e1)) e2 e5.neg (e3.mul d)
        e3 (e2.mul d) (e0.add e1) .zero .zero .zero sine cosine e (convergentRingLaws.refl _) rfl
    have eq := arctanOf_eq_iff.mpr (And.intro (And.intro low high) value)
    proveOf convergentRingLaws (.cons A (.cons B (.cons piElement (.cons (arctanOf Z)
      (.nil convergentRing))))) (e0.add e1) (e3.add e2) Expr.one.neg e3
      ((e0.add e1).add e2.neg) eq rfl

/-- If `x` is negative, `x y > 1` and `z (1 - x y) = x + y`, then
`arctan x + arctan y = arctan z - pi`. -/
theorem arctanOf_add_of_one_less_of_neg (p : Less X convergentRing.zero)
    (h : Less convergentRing.one (convergentRing.mul X Y))
    (e : convergentRing.eqv (convergentRing.mul Z (convergentRing.add convergentRing.one
      (convergentRing.neg (convergentRing.mul X Y)))) (convergentRing.add X Y)) :
    convergentRing.eqv (convergentRing.add (arctanOf X) (arctanOf Y))
      (convergentRing.add (arctanOf Z) (convergentRing.neg piElement)) :=
  let N := convergentRing.neg
  let vars := Variables.cons X (.cons Y (.cons Z (.nil convergentRing)))
  have positive : Less convergentRing.zero (N X) := p.neg.congr
    (prove convergentRing convergentRingLaws (.nil convergentRing) Expr.zero.neg .zero rfl)
    (convergentRingLaws.refl _)
  have product : convergentRing.eqv (convergentRing.mul X Y) (convergentRing.mul (N X) (N Y)) :=
    prove convergentRing convergentRingLaws vars (e0.mul e1) (e0.neg.mul e1.neg) rfl
  have given : convergentRing.eqv (convergentRing.mul (N Z) (convergentRing.add convergentRing.one
      (N (convergentRing.mul (N X) (N Y))))) (convergentRing.add (N X) (N Y)) :=
    proveOf convergentRingLaws vars (e2.neg.mul (Expr.one.add (e0.neg.mul e1.neg).neg))
      (e0.neg.add e1.neg) Expr.one.neg (e2.mul (Expr.one.add (e0.mul e1).neg)) (e0.add e1) e rfl
  have sum : convergentRing.eqv (convergentRing.add (arctanOf (N X)) (arctanOf (N Y)))
      (convergentRing.add (arctanOf (N Z)) piElement) :=
    arctanOf_add_of_one_less positive (h.congr (convergentRingLaws.refl _) product) given
  have turned : convergentRing.eqv (convergentRing.add (N (arctanOf X)) (N (arctanOf Y)))
      (convergentRing.add (N (arctanOf Z)) piElement) :=
    convergentRingLaws.trans (convergentRingLaws.symm
      (convergentRingLaws.add_congr (arctanOf_neg X) (arctanOf_neg Y)))
      (convergentRingLaws.trans sum
        (convergentRingLaws.add_congr (arctanOf_neg Z) (convergentRingLaws.refl _)))
  proveOf convergentRingLaws (.cons (arctanOf X) (.cons (arctanOf Y) (.cons (arctanOf Z)
    (.cons piElement (.nil convergentRing))))) (e0.add e1) (e2.add e3.neg) Expr.one.neg
    (e0.neg.add e1.neg) (e2.neg.add e3) turned rfl

end Omega.Pi
