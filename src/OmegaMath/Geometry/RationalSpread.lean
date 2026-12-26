/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Geometry.BargmannGram.RankOneTrace
import OmegaMath.Matrix.LagrangeSchur.CauchyEquality

/-!
Omega original.

The spread of two rational vectors and the vertex spread of three, in every finite dimension: the
Cauchy–Schwarz and Gram inequalities, the range of the vertex spread, and the right-angle laws.
-/

noncomputable section

@[expose] public section

namespace Omega.Geometry.BargmannGram.RankOne

open Omega.Polynomial
open Omega.FiniteRatio

private theorem law : rationalRing.Laws := rationalRingLaws

/-- The vector `x u - y v`. -/
def combine (x y : FiniteRatio) (u v : Nat → FiniteRatio) : Nat → FiniteRatio :=
  fun i => (x.mul (u i)).sub (y.mul (v i))

/-- The pairing of two vectors is bilinear. -/
theorem dot_combine (n : Nat) (x y z t : FiniteRatio) (u v w m : Nat → FiniteRatio) :
    (dot n (combine x y u v) (combine z t w m)).Equivalent
      ((((x.mul z).mul (dot n u w)).sub ((x.mul t).mul (dot n u m))).sub
        (((y.mul z).mul (dot n v w)).sub ((y.mul t).mul (dot n v m)))) :=
  let r := rationalRing
  let term := fun (k : FiniteRatio) (f g : Nat → FiniteRatio) (i : Nat) => k.mul ((f i).mul (g i))
  let xz := term (x.mul z) u w
  let xt := term (x.mul t) u m
  let yz := term (y.mul z) v w
  let yt := term (y.mul t) v m
  have pull := fun (k : FiniteRatio) (f g : Nat → FiniteRatio) =>
    RangeBilinear.sum_mul_left r law k (fun i => (f i).mul (g i)) n
  law.trans (RangeRing.sum_congr r law _
      (fun i => ((xz i).sub (xt i)).sub ((yz i).sub (yt i)))
      (fun i => prove r law (.cons x (.cons y (.cons z (.cons t (.cons (u i) (.cons (v i)
          (.cons (w i) (.cons (m i) (Variables.nil r)))))))))
        (((e0.mul e4).sub (e1.mul e5)).mul ((e2.mul e6).sub (e3.mul e7)))
        ((((e0.mul e2).mul (e4.mul e6)).sub ((e0.mul e3).mul (e4.mul e7))).sub
          (((e1.mul e2).mul (e5.mul e6)).sub ((e1.mul e3).mul (e5.mul e7)))) rfl) n)
    (law.trans (RangeRing.sum_sub r law (fun i => (xz i).sub (xt i))
        (fun i => (yz i).sub (yt i)) n)
      (law.sub_congr
        (law.trans (RangeRing.sum_sub r law xz xt n)
          (law.sub_congr (pull (x.mul z) u w) (pull (x.mul t) u m)))
        (law.trans (RangeRing.sum_sub r law yz yt n)
          (law.sub_congr (pull (y.mul z) v w) (pull (y.mul t) v m)))))

private theorem square_nonneg (x : FiniteRatio) : Le zero x.square :=
  LagrangeSchur.rational_square_domain.square_mem x

private theorem pos_of_nonneg {x : FiniteRatio} (h : Le zero x) (g : Not (x.Equivalent zero)) :
    Lt zero x := And.intro h (fun e => g (law.symm e))

private theorem cauchy_of_right (n : Nat) (u v : Nat → FiniteRatio)
    (h : Not ((normSq n v).Equivalent zero)) :
    Le (dot n u v).square ((normSq n u).mul (normSq n v)) :=
  let U := normSq n u
  let V := normSq n v
  let P := dot n u v
  have expand : (normSq n (combine V P u v)).Equivalent (V.mul ((U.mul V).sub P.square)) :=
    law.trans (dot_combine n V P V P u v u v)
      (law.trans (law.sub_congr (law.refl _) (law.sub_congr
          (law.mul_congr (law.refl (P.mul V)) (RangeMatrix.dot_comm rationalRing law n v u))
          (law.refl _)))
        (prove rationalRing law (.cons V (.cons P (.cons U (Variables.nil rationalRing))))
          ((((e0.mul e0).mul e2).sub ((e0.mul e1).mul e1)).sub
            (((e1.mul e0).mul e1).sub ((e1.mul e1).mul e0)))
          (e0.mul ((e2.mul e0).sub e1.square)) rfl))
  sub_nonneg_iff.mp (le_of_mul_le_mul_left (pos_of_nonneg (zero_le_normSq n v) h)
    (le_congr (law.symm (law.mul_zero V)) expand (zero_le_normSq n (combine V P u v))))

/-- In every dimension `⟨u,v⟩² ≤ ⟨u,u⟩⟨v,v⟩` for rational vectors. -/
theorem cauchy_schwarz (n : Nat) (u v : Nat → FiniteRatio) :
    Le (dot n u v).square ((normSq n u).mul (normSq n v)) :=
  let U := normSq n u
  let V := normSq n v
  let P := dot n u v
  have comm := RangeMatrix.dot_comm rationalRing law n v u
  (equivalent_or_not V zero).elim
    (fun hV => (equivalent_or_not U zero).elim
      (fun hU =>
        have expand : (normSq n (combine one P u v)).Equivalent (P.square.add P.square).neg :=
          law.trans (dot_combine n one P one P u v u v)
            (law.trans (law.sub_congr
                (law.sub_congr (law.mul_congr (law.refl (one.mul one)) hU) (law.refl _))
                (law.sub_congr (law.mul_congr (law.refl (P.mul one)) comm)
                  (law.mul_congr (law.refl (P.mul P)) hV)))
              (prove rationalRing law (.cons P (Variables.nil rationalRing))
                ((((Expr.one.mul .one).mul .zero).sub ((Expr.one.mul e0).mul e0)).sub
                  (((e0.mul .one).mul e0).sub ((e0.mul e0).mul .zero)))
                (e0.square.add e0.square).neg rfl))
        have upper : Le (P.square.add P.square) zero :=
          le_congr (neg_neg _) neg_zero (neg_le_neg
            (le_congr (equivalent_refl zero) expand (zero_le_normSq n (combine one P u v))))
        have half : Le P.square (P.square.add P.square) :=
          le_congr (law.add_zero P.square) (equivalent_refl _)
            (add_le_add_left (square_nonneg P) P.square)
        le_congr (equivalent_refl P.square) (law.symm (mul_eq_zero_iff.mpr (Or.inl hU)))
          (le_trans half upper))
      (fun hU => le_congr (law.mul_congr comm comm) (law.mul_comm V U)
        (cauchy_of_right n v u hU)))
    (cauchy_of_right n u v)

/-- The spread `1 - ⟨a,b⟩² / (⟨a,a⟩⟨b,b⟩)` of two rational vectors. -/
def spread (n : Nat) (a b : Nat → FiniteRatio) : FiniteRatio := one.sub (overlap n a b)

/-- The spread at vertex `a` between the sides toward `b` and `c`. -/
def vertexSpread (n : Nat) (a b c : Nat → FiniteRatio) : FiniteRatio :=
  (gram n a b c).mul ((spread n a b).mul (spread n c a)).inv

/-- The reciprocal of the product of the two squared lengths. -/
private def weight (n : Nat) (a b : Nat → FiniteRatio) : FiniteRatio :=
  ((normSq n a).mul (normSq n b)).inv

private theorem product_ne_zero {x y : FiniteRatio} (hx : Not (x.Equivalent zero))
    (hy : Not (y.Equivalent zero)) : Not ((x.mul y).Equivalent zero) :=
  fun e => (mul_eq_zero_iff.mp e).elim hx hy

private theorem weight_nonneg (n : Nat) (a b : Nat → FiniteRatio) : Le zero (weight n a b) :=
  inv_nonneg (mul_nonneg (zero_le_normSq n a) (zero_le_normSq n b))

private theorem spread_weight (n : Nat) (a b : Nat → FiniteRatio)
    (ha : Not ((normSq n a).Equivalent zero)) (hb : Not ((normSq n b).Equivalent zero)) :
    (spread n a b).Equivalent
      ((((normSq n a).mul (normSq n b)).sub (dot n a b).square).mul (weight n a b)) :=
  law.symm (law.trans (sub_mul _ (dot n a b).square (weight n a b))
    (law.sub_congr (mul_inv_cancel_of_ne (product_ne_zero ha hb)) (law.refl _)))

/-- The spread of two rational vectors of nonzero length is nonnegative. -/
theorem spread_nonneg (n : Nat) (a b : Nat → FiniteRatio)
    (ha : Not ((normSq n a).Equivalent zero)) (hb : Not ((normSq n b).Equivalent zero)) :
    Le zero (spread n a b) :=
  le_congr (equivalent_refl zero) (law.symm (spread_weight n a b ha hb))
    (mul_nonneg (sub_nonneg_iff.mpr (cauchy_schwarz n a b)) (weight_nonneg n a b))

private def raw (n : Nat) (a b c : Nat → FiniteRatio) : FiniteRatio :=
  GramDeterminant.symmetricValue rationalRing (normSq n a) (normSq n b) (normSq n c)
    (dot n a b) (dot n b c) (dot n c a)

/-- The deviation `⟨a,a⟩⟨b,c⟩ - ⟨a,b⟩⟨c,a⟩` from a right angle at `a`. -/
def deviation (n : Nat) (a b c : Nat → FiniteRatio) : FiniteRatio :=
  ((normSq n a).mul (dot n b c)).sub ((dot n a b).mul (dot n c a))

private theorem raw_gap (n : Nat) (a b c : Nat → FiniteRatio) :
    ((((normSq n a).mul (normSq n b)).sub (dot n a b).square).mul
        (((normSq n c).mul (normSq n a)).sub (dot n c a).square)).Equivalent
      (((normSq n a).mul (raw n a b c)).add (deviation n a b c).square) :=
  prove rationalRing law (.cons (normSq n a) (.cons (normSq n b) (.cons (normSq n c)
      (.cons (dot n a b) (.cons (dot n b c) (.cons (dot n c a) (Variables.nil rationalRing)))))))
    (((e0.mul e1).sub e3.square).mul ((e2.mul e0).sub e5.square))
    ((e0.mul ((((e0.mul e1).mul e2).add (Expr.two.mul ((e3.mul e4).mul e5))).sub
      (((e3.square.mul e2).add (e4.square.mul e0)).add (e5.square.mul e1)))).add
      ((e0.mul e4).sub (e3.mul e5)).square) rfl

private theorem raw_nonneg (n : Nat) (a b c : Nat → FiniteRatio)
    (ha : Not ((normSq n a).Equivalent zero)) : Le zero (raw n a b c) :=
  let A := normSq n a
  let B := normSq n b
  let C := normSq n c
  let p := dot n a b
  let q := dot n b c
  let s := dot n c a
  let u := combine A p b a
  let v := combine A s c a
  let gap := deviation n a b c
  let X := (A.mul B).sub p.square
  let Y := (C.mul A).sub s.square
  have comm := RangeMatrix.dot_comm rationalRing law n
  let vars := fun x y z : FiniteRatio =>
    Variables.cons x (.cons y (.cons z (Variables.nil rationalRing)))
  have hu : (normSq n u).Equivalent (A.mul X) :=
    law.trans (dot_combine n A p A p b a b a)
      (law.trans (law.sub_congr
          (law.sub_congr (law.refl _) (law.mul_congr (law.refl (A.mul p)) (comm b a)))
          (law.refl _))
        (prove rationalRing law (vars A p B)
          ((((e0.mul e0).mul e2).sub ((e0.mul e1).mul e1)).sub
            (((e1.mul e0).mul e1).sub ((e1.mul e1).mul e0)))
          (e0.mul ((e0.mul e2).sub e1.square)) rfl))
  have hv : (normSq n v).Equivalent (A.mul Y) :=
    law.trans (dot_combine n A s A s c a c a)
      (law.trans (law.sub_congr (law.refl _)
          (law.sub_congr (law.mul_congr (law.refl (s.mul A)) (comm a c)) (law.refl _)))
        (prove rationalRing law (vars A s C)
          ((((e0.mul e0).mul e2).sub ((e0.mul e1).mul e1)).sub
            (((e1.mul e0).mul e1).sub ((e1.mul e1).mul e0)))
          (e0.mul ((e2.mul e0).sub e1.square)) rfl))
  have huv : (dot n u v).Equivalent (A.mul gap) :=
    law.trans (dot_combine n A p A s b a c a)
      (law.trans (law.sub_congr
          (law.sub_congr (law.refl _) (law.mul_congr (law.refl (A.mul s)) (comm b a)))
          (law.sub_congr (law.mul_congr (law.refl (p.mul A)) (comm a c)) (law.refl _)))
        (prove rationalRing law (.cons A (.cons p (.cons s (.cons q (Variables.nil rationalRing)))))
          ((((e0.mul e0).mul e3).sub ((e0.mul e2).mul e1)).sub
            (((e1.mul e0).mul e2).sub ((e1.mul e2).mul e0)))
          (e0.mul ((e0.mul e3).sub (e1.mul e2))) rfl))
  have bound : Le (A.square.mul gap.square) (A.square.mul (X.mul Y)) :=
    le_congr (law.trans (law.mul_congr huv huv) (mul_mul_mul_comm A gap A gap))
      (law.trans (law.mul_congr hu hv) (mul_mul_mul_comm A X A Y)) (cauchy_schwarz n u v)
  have posA := pos_of_nonneg (zero_le_normSq n a) ha
  have le : Le gap.square (X.mul Y) := le_of_mul_le_mul_left (mul_pos posA posA) bound
  have scaled : Le zero (A.mul (raw n a b c)) :=
    le_congr (equivalent_refl zero)
      (law.trans (law.sub_congr (raw_gap n a b c) (law.refl gap.square))
        (add_sub_cancel (A.mul (raw n a b c)) gap.square)) (sub_nonneg_iff.mpr le)
  le_of_mul_le_mul_left posA (le_congr (law.symm (law.mul_zero A)) (equivalent_refl _) scaled)

/-- In every dimension the normalized Gram determinant of three rational vectors, the first of
nonzero length, is nonnegative. -/
theorem gram_nonneg (n : Nat) (a b c : Nat → FiniteRatio)
    (ha : Not ((normSq n a).Equivalent zero)) : Le zero (gram n a b c) :=
  le_congr (equivalent_refl zero) (law.symm (gram_symmetric n a b c))
    (mul_nonneg (raw_nonneg n a b c ha) (inv_nonneg (mul_nonneg
      (mul_nonneg (zero_le_normSq n a) (zero_le_normSq n b)) (zero_le_normSq n c))))

private theorem gram_weight (n : Nat) (a b c : Nat → FiniteRatio)
    (ha : Not ((normSq n a).Equivalent zero)) :
    (gram n a b c).Equivalent
      (((normSq n a).mul (raw n a b c)).mul ((weight n a b).mul (weight n c a))) :=
  let A := normSq n a
  let B := normSq n b
  let C := normSq n c
  let D := raw n a b c
  have denominators : (A.mul ((weight n a b).mul (weight n c a))).Equivalent
      (((A.mul B).mul C).inv) :=
    law.trans (law.mul_congr (law.refl A) (law.mul_congr (inv_mul A B) (inv_mul C A)))
      (law.trans (prove rationalRing law (.cons A (.cons A.inv (.cons B.inv (.cons C.inv
          (Variables.nil rationalRing)))))
          (e0.mul ((e1.mul e2).mul (e3.mul e1))) ((e0.mul e1).mul ((e1.mul e2).mul e3)) rfl)
        (law.trans (law.mul_congr (mul_inv_cancel_of_ne ha) (law.refl _))
          (law.trans (law.one_mul _) (law.symm (law.trans (inv_mul (A.mul B) C)
            (law.mul_congr (inv_mul A B) (law.refl C.inv)))))))
  law.trans (gram_symmetric n a b c)
    (law.trans (law.mul_congr (law.refl D) (law.symm denominators))
      (law.trans (law.symm (law.mul_assoc D A _))
        (law.mul_congr (law.mul_comm D A) (law.refl _))))

/-- In every dimension the product of the two spreads at `a` exceeds the normalized Gram
determinant by the square `(⟨a,a⟩⟨b,c⟩ - ⟨a,b⟩⟨c,a⟩)²` over `⟨a,a⟩⟨b,b⟩ · ⟨c,c⟩⟨a,a⟩`. -/
theorem spread_mul_sub_gram (n : Nat) (a b c : Nat → FiniteRatio)
    (ha : Not ((normSq n a).Equivalent zero)) (hb : Not ((normSq n b).Equivalent zero))
    (hc : Not ((normSq n c).Equivalent zero)) :
    (((spread n a b).mul (spread n c a)).sub (gram n a b c)).Equivalent
      ((deviation n a b c).square.mul
        (((normSq n a).mul (normSq n b)).mul ((normSq n c).mul (normSq n a))).inv) :=
  let w := weight n a b
  let v := weight n c a
  let D := (normSq n a).mul (raw n a b c)
  let g := (deviation n a b c).square
  have spreads := law.trans
    (law.mul_congr (spread_weight n a b ha hb) (spread_weight n c a hc ha))
    (law.trans (mul_mul_mul_comm _ w _ v) (law.mul_congr (raw_gap n a b c) (law.refl (w.mul v))))
  law.trans (law.sub_congr spreads (gram_weight n a b c ha))
    (law.trans (prove rationalRing law (.cons D (.cons g (.cons (w.mul v)
        (Variables.nil rationalRing))))
        (((e0.add e1).mul e2).sub (e0.mul e2)) (e1.mul e2) rfl)
      (law.mul_congr (law.refl g) (law.symm (inv_mul _ _))))

private theorem spreads_pos (n : Nat) (a b c : Nat → FiniteRatio)
    (ha : Not ((normSq n a).Equivalent zero)) (hb : Not ((normSq n b).Equivalent zero))
    (hc : Not ((normSq n c).Equivalent zero)) (sab : Not ((spread n a b).Equivalent zero))
    (sca : Not ((spread n c a).Equivalent zero)) :
    Lt zero ((spread n a b).mul (spread n c a)) :=
  mul_pos (pos_of_nonneg (spread_nonneg n a b ha hb) sab)
    (pos_of_nonneg (spread_nonneg n c a hc ha) sca)

/-- In every dimension, for rational vectors of nonzero length whose sides at `a` have nonzero
spread, the vertex spread at `a` lies between zero and one. -/
theorem vertexSpread_mem_unit (n : Nat) (a b c : Nat → FiniteRatio)
    (ha : Not ((normSq n a).Equivalent zero)) (hb : Not ((normSq n b).Equivalent zero))
    (hc : Not ((normSq n c).Equivalent zero)) (sab : Not ((spread n a b).Equivalent zero))
    (sca : Not ((spread n c a).Equivalent zero)) :
    And (Le zero (vertexSpread n a b c)) (Le (vertexSpread n a b c) one) :=
  have pos := spreads_pos n a b c ha hb hc sab sca
  have reciprocal := inv_nonneg pos.left
  have gap := le_congr (equivalent_refl zero) (law.symm (spread_mul_sub_gram n a b c ha hb hc))
    (mul_nonneg (square_nonneg (deviation n a b c)) (inv_nonneg
      (mul_nonneg (mul_nonneg (zero_le_normSq n a) (zero_le_normSq n b))
        (mul_nonneg (zero_le_normSq n c) (zero_le_normSq n a)))))
  And.intro (mul_nonneg (gram_nonneg n a b c ha) reciprocal)
    (le_congr (equivalent_refl _) (mul_inv_cancel_of_ne (ne_zero_of_pos pos))
      (mul_le_mul_of_nonneg_right reciprocal (sub_nonneg_iff.mp gap)))

private theorem sub_eq_zero_iff {x y : FiniteRatio} :
    Iff ((x.sub y).Equivalent zero) (x.Equivalent y) :=
  Iff.intro
    (fun h => law.trans (law.symm (sub_add_cancel x y))
      (law.trans (law.add_congr h (law.refl y)) (law.zero_add y)))
    (fun h => law.trans (law.sub_congr h (law.refl y)) (sub_self y))

/-- For nonzero rational vectors whose sides at `a` have nonzero spread, the vertex spread at `a`
is one exactly when the angle at `a` is right, that is, `⟨a,a⟩⟨b,c⟩ = ⟨a,b⟩⟨c,a⟩`. -/
theorem vertexSpread_eq_one_iff (n : Nat) (a b c : Nat → FiniteRatio)
    (ha : Not ((normSq n a).Equivalent zero)) (hb : Not ((normSq n b).Equivalent zero))
    (hc : Not ((normSq n c).Equivalent zero)) (sab : Not ((spread n a b).Equivalent zero))
    (sca : Not ((spread n c a).Equivalent zero)) :
    Iff ((vertexSpread n a b c).Equivalent one)
      (((normSq n a).mul (dot n b c)).Equivalent ((dot n a b).mul (dot n c a))) :=
  let S := (spread n a b).mul (spread n c a)
  let G := gram n a b c
  have hS := ne_zero_of_pos (spreads_pos n a b c ha hb hc sab sca)
  have gap := spread_mul_sub_gram n a b c ha hb hc
  have hw := fun e => product_ne_zero (product_ne_zero ha hb) (product_ne_zero hc ha)
    (inv_eq_zero_iff.mp e)
  Iff.intro
    (fun h =>
      have same : S.Equivalent G := law.symm (law.trans (law.symm (inv_mul_cancel_right hS G))
        (law.trans (law.mul_congr h (law.refl S)) (law.one_mul S)))
      sub_eq_zero_iff.mp ((mul_eq_zero_iff.mp
        (law.trans (law.symm gap) (sub_eq_zero_iff.mpr same))).elim
          (fun e => (mul_eq_zero_iff.mp e).elim (fun e => e) (fun e => e))
          (fun e => False.elim (hw e))))
    (fun h =>
      have flat := mul_eq_zero_iff.mpr (Or.inl (mul_eq_zero_iff.mpr
        (Or.inl (sub_eq_zero_iff.mpr h))))
      have same : S.Equivalent G := sub_eq_zero_iff.mp (law.trans gap flat)
      law.trans (law.mul_congr (law.symm same) (law.refl S.inv)) (mul_inv_cancel_of_ne hS))

/-- In every dimension, for rational vectors of nonzero length, the opposite spread is the sum of
the two spreads at `a` minus their product exactly when `⟨a,a⟩⟨b,c⟩` equals `⟨a,b⟩⟨c,a⟩` up to
sign. -/
theorem spread_pythagorean_iff (n : Nat) (a b c : Nat → FiniteRatio)
    (ha : Not ((normSq n a).Equivalent zero)) (hb : Not ((normSq n b).Equivalent zero))
    (hc : Not ((normSq n c).Equivalent zero)) :
    Iff ((spread n b c).Equivalent
        (((spread n a b).add (spread n c a)).sub ((spread n a b).mul (spread n c a))))
      (Or (((normSq n a).mul (dot n b c)).Equivalent ((dot n a b).mul (dot n c a)))
        (((normSq n a).mul (dot n b c)).Equivalent ((dot n a b).mul (dot n c a)).neg)) :=
  let A := normSq n a
  let B := normSq n b
  let C := normSq n c
  let q := dot n b c
  let p := dot n a b
  let s := dot n c a
  let W := (weight n a b).mul (weight n c a)
  let x := A.mul q
  let y := p.mul s
  let L := spread n b c
  let R := ((spread n a b).add (spread n c a)).sub ((spread n a b).mul (spread n c a))
  have unit := mul_inv_cancel_of_ne ha
  have hW : Not (W.Equivalent zero) := product_ne_zero
    (fun e => product_ne_zero ha hb (inv_eq_zero_iff.mp e))
    (fun e => product_ne_zero hc ha (inv_eq_zero_iff.mp e))
  have opposite : (overlap n b c).Equivalent (x.square.mul W) :=
    law.symm (law.trans
      (law.mul_congr (law.refl x.square) (law.mul_congr (inv_mul A B) (inv_mul C A)))
      (law.trans (prove rationalRing law (.cons A (.cons q (.cons A.inv (.cons B.inv
          (.cons C.inv (Variables.nil rationalRing))))))
          ((e0.mul e1).square.mul ((e2.mul e3).mul (e4.mul e2)))
          ((e0.mul e2).square.mul (e1.square.mul (e3.mul e4))) rfl)
        (law.trans (law.mul_congr (law.trans (law.mul_congr unit unit) (law.mul_one one))
            (law.refl _))
          (law.trans (law.one_mul _)
            (law.mul_congr (law.refl q.square) (law.symm (inv_mul B C)))))))
  have incident : ((overlap n a b).mul (overlap n c a)).Equivalent (y.square.mul W) :=
    prove rationalRing law (.cons p (.cons s (.cons (weight n a b) (.cons (weight n c a)
        (Variables.nil rationalRing)))))
      ((e0.square.mul e2).mul (e1.square.mul e3)) ((e0.mul e1).square.mul (e2.mul e3)) rfl
  have form : (R.sub L).Equivalent (((x.sub y).mul (x.add y)).mul W) :=
    law.trans (prove rationalRing law (.cons (overlap n a b) (.cons (overlap n c a)
        (.cons (overlap n b c) (Variables.nil rationalRing))))
        ((((Expr.one.sub e0).add (Expr.one.sub e1)).sub
          ((Expr.one.sub e0).mul (Expr.one.sub e1))).sub (Expr.one.sub e2))
        (e2.sub (e0.mul e1)) rfl)
      (law.trans (law.sub_congr opposite incident)
        (prove rationalRing law (.cons x (.cons y (.cons W (Variables.nil rationalRing))))
          ((e0.square.mul e2).sub (e1.square.mul e2))
          (((e0.sub e1).mul (e0.add e1)).mul e2) rfl))
  have plus : (x.sub y.neg).Equivalent (x.add y) := law.add_congr (law.refl x) (neg_neg y)
  Iff.intro
    (fun h => (mul_eq_zero_iff.mp (law.trans (law.symm form)
        (sub_eq_zero_iff.mpr (law.symm h)))).elim
      (fun e => (mul_eq_zero_iff.mp e).elim (fun e => Or.inl (sub_eq_zero_iff.mp e))
        (fun e => Or.inr (sub_eq_zero_iff.mp (law.trans plus e))))
      (fun e => False.elim (hW e)))
    (fun h => law.symm (sub_eq_zero_iff.mp (law.trans form (mul_eq_zero_iff.mpr (Or.inl
      (mul_eq_zero_iff.mpr (h.elim (fun e => Or.inl (sub_eq_zero_iff.mpr e))
        (fun e => Or.inr (law.trans (law.symm plus) (sub_eq_zero_iff.mpr e))))))))))

/-- In every dimension, at a right angle at `a` between rational vectors of nonzero length, the
opposite spread is the sum of the two spreads at `a` minus their product. -/
theorem spread_pythagorean (n : Nat) (a b c : Nat → FiniteRatio)
    (ha : Not ((normSq n a).Equivalent zero)) (hb : Not ((normSq n b).Equivalent zero))
    (hc : Not ((normSq n c).Equivalent zero))
    (right : ((normSq n a).mul (dot n b c)).Equivalent ((dot n a b).mul (dot n c a))) :
    (spread n b c).Equivalent
      (((spread n a b).add (spread n c a)).sub ((spread n a b).mul (spread n c a))) :=
  (spread_pythagorean_iff n a b c ha hb hc).mpr (Or.inl right)

end Omega.Geometry.BargmannGram.RankOne
