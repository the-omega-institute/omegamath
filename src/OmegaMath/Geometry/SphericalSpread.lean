/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Data.Int.Basic
import all OmegaInit.Prelude
import OmegaMath.Arithmetic.Euclidean.Division
public import OmegaMath.Geometry.SphericalLaws
public import OmegaMath.Geometry.BargmannGram.SquareLaw
import OmegaMath.Geometry.BargmannGram.Fractions

/-!
Omega original.

The range of the vertex spread of a rational spherical triangle, and the spread form of the
spherical Pythagorean law together with its exact converse.
-/

noncomputable section

@[expose] public section

namespace Omega.Geometry.SphericalLaws

open BargmannGram

private theorem mul_undefined (x : IntRatio) : Eq (x.mul .undefined) .undefined :=
  IntRatio.rec (motive := fun x => Eq (IntRatio.mul x .undefined) .undefined)
    rfl (fun _ _ => rfl) x

private theorem dot_eq_zero (a b : Quad4) (h : Eq a.normSq Nat.zero) : Eq (a.dot b) Int.zero :=
  let halves := Nat.eq_zero_of_add_eq_zero h
  let left := Nat.eq_zero_of_add_eq_zero halves.left
  let right := Nat.eq_zero_of_add_eq_zero halves.right
  have term := fun (v w : Int) (hv : Eq (v.natAbs.mul v.natAbs) Nat.zero) =>
    (congrArg (fun t : Int => t.mul w) (Int.natAbs_eq_zero.mp
      ((Nat.mul_eq_zero.mp hv).elim (fun e => e) (fun e => e)))).trans (Int.zero_mul w)
  have zeroSum : Eq (Int.zero.add Int.zero) Int.zero := Int.add_zero Int.zero
  (Eq.map₂ Int.add
    ((Eq.map₂ Int.add (term a.w b.w left.left) (term a.x b.x left.right)).trans zeroSum)
    ((Eq.map₂ Int.add (term a.y b.y right.left) (term a.z b.z right.right)).trans zeroSum)).trans
      zeroSum

private theorem edge_dot_zero (a b : Quad4) (h : Eq (edgeDenominator a b) Nat.zero) :
    Eq (a.dot b) Int.zero :=
  (Nat.mul_eq_zero.mp h).elim (dot_eq_zero a b)
    (fun hb => (a.dot_comm b).trans (dot_eq_zero b a hb))

private theorem edge_cast (a b : Quad4) :
    Eq (Int.ofNat (edgeDenominator a b)) ((a.dot a).mul (b.dot b)) :=
  Eq.map₂ Int.mul a.normSq_cast b.normSq_cast

private theorem spread_numerator_zero (a b : Quad4) (h : Eq (edgeDenominator a b) Nat.zero) :
    Eq (spreadNumerator a b) Int.zero :=
  have square := (congrArg Int.square (edge_dot_zero a b h)).trans (Int.zero_mul Int.zero)
  (Eq.map₂ Int.sub ((edge_cast a b).symm.trans (congrArg Int.ofNat h)) square).trans
    (Int.sub_self Int.zero)

private theorem edges_ne_zero (a b c : Quad4)
    (h : Not (Eq ((edgeDenominator a b).mul (edgeDenominator c a)) Nat.zero)) :
    And (Not (Eq (edgeDenominator a b) Nat.zero)) (Not (Eq (edgeDenominator c a) Nat.zero)) :=
  And.intro (fun e => h (Nat.mul_eq_zero.mpr (Or.inl e)))
    (fun e => h (Nat.mul_eq_zero.mpr (Or.inr e)))

private theorem gram_vertex_value (a b c : Quad4) (hA : Not (Eq a.normSq Nat.zero)) :
    IntRatio.Equivalent (detGram3 a b c)
      (IntRatio.value ((gramNumeratorOf a b c).mul (a.dot a))
        ((edgeDenominator a b).mul (edgeDenominator c a))) :=
  have scale := (IntRatio.value_scale_of_ne_zero (gramNumeratorOf a b c)
    (gramDenominator a b c) a.normSq hA).symm
  have change := Eq.map₂ IntRatio.value (congrArg (gramNumeratorOf a b c).mul a.normSq_cast)
    (vertex_denominator a b c).symm
  (detGram3_value_all a b c).trans (Eq.subst
    (motive := fun t => IntRatio.Equivalent
      (IntRatio.value (gramNumeratorOf a b c) (gramDenominator a b c)) t) change scale)

private theorem spread_undefined (a b : Quad4) (h : Eq (edgeDenominator a b) Nat.zero) :
    Eq (spread a b) .undefined :=
  congrArg (fun d => (IntRatio.ofInt Int.one).sub (IntRatio.value (Int.square (a.dot b)) d)) h

/-- The product of the two side spreads at `a` exceeds the normalized Gram determinant by the
square of `⟨a,a⟩⟨b,c⟩ - ⟨a,b⟩⟨c,a⟩` over the product of the four squared norms. This holds for
every triple; both sides are undefined exactly when some vector is zero. -/
theorem spread_mul_sub_detGram3 (a b c : Quad4) :
    IntRatio.Equivalent (((spread a b).mul (spread c a)).sub (detGram3 a b c))
      (IntRatio.value (Int.square (((a.dot a).mul (b.dot c)).sub ((a.dot b).mul (c.dot a))))
        ((a.normSq.mul b.normSq).mul (c.normSq.mul a.normSq))) :=
  let d := (edgeDenominator a b).mul (edgeDenominator c a)
  let s := Int.square (((a.dot a).mul (b.dot c)).sub ((a.dot b).mul (c.dot a)))
  Arithmetic.natEq_cases d Nat.zero (fun _ => _)
    (fun h =>
      have product : Eq ((spread a b).mul (spread c a)) .undefined :=
        (Nat.mul_eq_zero.mp h).elim
          (fun e => congrArg (fun x : IntRatio => x.mul (spread c a)) (spread_undefined a b e))
          (fun e => (congrArg (spread a b).mul (spread_undefined c a e)).trans (mul_undefined _))
      have left := congrArg (fun x : IntRatio => x.sub (detGram3 a b c)) product
      have right := congrArg (IntRatio.value s) h
      Eq.subst (motive := fun x => IntRatio.Equivalent x (IntRatio.value s d)) left.symm
        (Eq.subst (motive := fun y => IntRatio.Equivalent .undefined y) right.symm True.intro))
    (fun h =>
      have edges := edges_ne_zero a b c h
      have hA := fun e => edges.left (Nat.mul_eq_zero.mpr (Or.inl e))
      have difference := (IntRatio.sub_congr (spread_mul_value a b c edges.left edges.right)
        (gram_vertex_value a b c hA)).trans (value_sub_same _ _ d)
      Eq.subst (motive := fun n => IntRatio.Equivalent
        (((spread a b).mul (spread c a)).sub (detGram3 a b c)) (IntRatio.value n d))
        (gram_deficit a b c) difference)

/-- When the product of the two edge Gram determinants at `a` is the nonzero natural number `M`,
the vertex spread is `⟨a,a⟩` times the raw three-point Gram determinant, over `M`. -/
theorem vertexSpread_value (a b c : Quad4) (M : Nat)
    (hM : Eq ((spreadNumerator a b).mul (spreadNumerator c a)) (Int.ofNat M))
    (h0 : Not (Eq M Nat.zero)) :
    IntRatio.Equivalent (vertexSpread a b c)
      (IntRatio.value ((gramNumeratorOf a b c).mul (a.dot a)) M) :=
  let d := (edgeDenominator a b).mul (edgeDenominator c a)
  let n := (gramNumeratorOf a b c).mul (a.dot a)
  let m := (spreadNumerator a b).mul (spreadNumerator c a)
  let s := (spread a b).mul (spread c a)
  have hm : Not (Eq m Int.zero) := fun e => h0 (Int.ofNat_inj.mp (hM.symm.trans e))
  have hd : Not (Eq d Nat.zero) := fun e => hm ((Nat.mul_eq_zero.mp e).elim
    (fun e => (congrArg (fun t : Int => t.mul (spreadNumerator c a))
      (spread_numerator_zero a b e)).trans (Int.zero_mul _))
    (fun e => (congrArg (spreadNumerator a b).mul (spread_numerator_zero c a e)).trans
      (Int.mul_zero _)))
  have edges := edges_ne_zero a b c hd
  have hA := fun e => edges.left (Nat.mul_eq_zero.mpr (Or.inl e))
  have spreads := spread_mul_value a b c edges.left edges.right
  have unit := value_mul_inv_cancel spreads hm hd
  have product : Eq ((IntRatio.value n M).mul (IntRatio.value m d))
      (IntRatio.value (n.mul (Int.ofNat M)) (d.mul M)) :=
    (IntRatio.value_mul n m M d).trans
      (Eq.map₂ IntRatio.value (congrArg n.mul hM) (Nat.mul_comm M d))
  have scaled : IntRatio.Equivalent ((IntRatio.value n M).mul (IntRatio.value m d))
      (IntRatio.value n d) :=
    Eq.subst (motive := fun x => IntRatio.Equivalent x (IntRatio.value n d)) product.symm
      (IntRatio.value_scale_of_ne_zero n d M h0)
  (quotient_eq_iff (detGram3 a b c) (IntRatio.value n M) s unit).mpr
    ((gram_vertex_value a b c hA).trans (scaled.symm.trans
      (IntRatio.mul_congr (IntRatio.equivalent_refl _) spreads.symm)))

private theorem value_le_one (n : Int) (d : Nat) (hd : Not (Eq d Nat.zero))
    (h : Int.NonNeg ((Int.ofNat d).sub n)) :
    IntRatio.Le (IntRatio.value n d) (IntRatio.ofInt Int.one) :=
  (Nat.rec (motive := fun d => Not (Eq d Nat.zero) → Int.NonNeg ((Int.ofNat d).sub n) →
      IntRatio.Le (IntRatio.value n d) (IntRatio.ofInt Int.one))
    (fun h _ => False.elim (h rfl))
    (fun k _ _ h => Eq.subst (motive := Int.NonNeg) (Eq.map₂ Int.sub
      (Int.one_mul (Int.ofNat k.succ)).symm (Int.mul_one n).symm) h) d) hd h

private theorem range_of_nondegenerate (a b c : Quad4)
    (hab : Not (Eq (spreadNumerator a b) Int.zero))
    (hca : Not (Eq (spreadNumerator c a) Int.zero)) :
    And (IntRatio.Le (IntRatio.ofInt Int.zero) (vertexSpread a b c))
      (IntRatio.Le (vertexSpread a b c) (IntRatio.ofInt Int.one)) :=
  let n := (gramNumeratorOf a b c).mul (a.dot a)
  let m := (spreadNumerator a b).mul (spreadNumerator c a)
  have normNonneg : Int.NonNeg (a.dot a) :=
    Eq.subst (motive := Int.NonNeg) a.normSq_cast (Int.NonNeg.mk a.normSq)
  have hn : Int.NonNeg n := Int.nonneg_mul (gram_squares_nonneg a b c) normNonneg
  have gap : Int.NonNeg (m.sub n) :=
    Eq.subst (motive := Int.NonNeg) (gram_deficit a b c).symm (Int.square_nonneg _)
  have total : Eq ((m.sub n).add n) m := Int.sub_add_cancel m n
  have hm : Int.NonNeg m := Eq.subst (motive := Int.NonNeg) total (Int.nonneg_add gap hn)
  (Int.nonneg_def.mp hm).elim (fun M hM =>
    have h0 : Not (Eq M Nat.zero) := fun e =>
      Int.mul_ne_zero hab hca (hM.trans (congrArg Int.ofNat e))
    have value := vertexSpread_value a b c M hM h0
    And.intro
      ((IntRatio.le_congr (IntRatio.equivalent_refl _) value).mpr (zero_le_value n M h0 hn))
      ((IntRatio.le_congr value (IntRatio.equivalent_refl _)).mpr (value_le_one n M h0
        (Eq.subst (motive := fun t => Int.NonNeg (Int.sub t n)) hM gap))))

private theorem inverse_undefined (x y : IntRatio)
    (h : IntRatio.Equivalent x (IntRatio.ofInt Int.zero)) :
    IntRatio.Equivalent (x.mul y).inv .undefined :=
  (IntRatio.inv_congr (IntRatio.mul_congr_left h y)).trans
    (IntRatio.rec (motive := fun y =>
        IntRatio.Equivalent (((IntRatio.ofInt Int.zero).mul y).inv) .undefined)
      True.intro
      (fun c e => Eq.subst (motive := fun t => IntRatio.Equivalent
        (IntRatio.fraction t (IntRatio.mulDenPred Nat.zero e)).inv .undefined)
        (Int.zero_mul c).symm True.intro) y)

private theorem degenerate_inverse (a b : Quad4) (y : IntRatio)
    (h : Eq (spreadNumerator a b) Int.zero) :
    IntRatio.Equivalent ((spread a b).mul y).inv .undefined :=
  Arithmetic.natEq_cases (edgeDenominator a b) Nat.zero (fun _ => _)
    (fun e => Eq.subst (motive := fun x => IntRatio.Equivalent (IntRatio.mul x y).inv .undefined)
      (spread_undefined a b e).symm True.intro)
    (fun e => inverse_undefined (spread a b) y ((spread_value a b e).trans
      (Eq.subst (motive := fun n => IntRatio.Equivalent
        (IntRatio.value n (edgeDenominator a b)) (IntRatio.ofInt Int.zero)) h.symm
        (IntRatio.value_zero _ e))))

private theorem not_nonneg_of_undefined (a b c : Quad4)
    (h : IntRatio.Equivalent ((spread a b).mul (spread c a)).inv .undefined)
    (le : IntRatio.Le (IntRatio.ofInt Int.zero) (vertexSpread a b c)) : False :=
  have undefined : IntRatio.Equivalent (vertexSpread a b c) .undefined :=
    Eq.subst (motive := fun x => IntRatio.Equivalent (vertexSpread a b c) x)
      (mul_undefined (detGram3 a b c)) (IntRatio.mul_congr (IntRatio.equivalent_refl _) h)
  (IntRatio.le_congr (IntRatio.equivalent_refl _) undefined).mp le

/-- The vertex spread at `a` lies between zero and one exactly when neither side at `a`
degenerates, that is, when equality fails in Cauchy–Schwarz for `(a, b)` and for `(c, a)`. -/
theorem vertexSpread_mem_unit_iff (a b c : Quad4) :
    Iff (And (IntRatio.Le (IntRatio.ofInt Int.zero) (vertexSpread a b c))
        (IntRatio.Le (vertexSpread a b c) (IntRatio.ofInt Int.one)))
      (And (Not (Eq ((a.dot a).mul (b.dot b)) (Int.square (a.dot b))))
        (Not (Eq ((c.dot c).mul (a.dot a)) (Int.square (c.dot a))))) :=
  Iff.intro
    (fun h => And.intro
      (fun e => not_nonneg_of_undefined a b c
        (degenerate_inverse a b (spread c a) (Int.sub_eq_zero.mpr e)) h.left)
      (fun e => not_nonneg_of_undefined a b c
        ((IntRatio.inv_congr (IntRatio.mul_comm (spread a b) (spread c a))).trans
          (degenerate_inverse c a (spread a b) (Int.sub_eq_zero.mpr e))) h.left))
    (fun h => range_of_nondegenerate a b c (fun e => h.left (Int.sub_eq_zero.mp e))
      (fun e => h.right (Int.sub_eq_zero.mp e)))

/-- For nonzero vectors whose sides at `a` have nonzero spread, the vertex spread at `a` lies
between zero and one. -/
theorem vertexSpread_mem_unit (a b c : Quad4)
    (ha : Not (Eq a Quad4.zero)) (hb : Not (Eq b Quad4.zero)) (hc : Not (Eq c Quad4.zero))
    (sab : Not (IntRatio.Equivalent (spread a b) (IntRatio.ofInt Int.zero)))
    (sca : Not (IntRatio.Equivalent (spread c a) (IntRatio.ofInt Int.zero))) :
    And (IntRatio.Le (IntRatio.ofInt Int.zero) (vertexSpread a b c))
      (IntRatio.Le (vertexSpread a b c) (IntRatio.ofInt Int.one)) :=
  have hA := a.normSq_ne_zero ha
  range_of_nondegenerate a b c
    (spread_numerator_ne_zero a b (nat_mul_ne_zero hA (b.normSq_ne_zero hb)) sab)
    (spread_numerator_ne_zero c a (nat_mul_ne_zero (c.normSq_ne_zero hc) hA) sca)

/-! ### The spread form of the Pythagorean law -/

/-- With `x = 1 - s` and `y = 1 - t`, the combination `s + t - s t` is `1 - x y`. -/
private theorem complement_product (x y : IntRatio) :
    let one := IntRatio.ofInt Int.one
    IntRatio.Equivalent (((one.sub x).add (one.sub y)).sub ((one.sub x).mul (one.sub y)))
      (one.sub (x.mul y)) :=
  let one := IntRatio.ofInt Int.one
  let P := fun x y : IntRatio => IntRatio.Equivalent
    (((one.sub x).add (one.sub y)).sub ((one.sub x).mul (one.sub y))) (one.sub (x.mul y))
  IntRatio.rec (motive := fun x => P x y) True.intro
    (fun a b => IntRatio.rec (motive := fun y => P (.fraction a b) y) True.intro
      (fun c d =>
        let s := Polynomial.Expr.one.sub Polynomial.e0
        let t := Polynomial.Expr.one.sub Polynomial.e1
        Polynomial.prove rationalRing rationalRingLaws
          (.cons ⟨a, b⟩ (.cons ⟨c, d⟩ (Polynomial.Variables.nil rationalRing)))
          ((s.add t).sub (s.mul t)) (Polynomial.Expr.one.sub (Polynomial.e0.mul Polynomial.e1))
          rfl) y) x

private theorem complement_twice (x : IntRatio) :
    let one := IntRatio.ofInt Int.one
    IntRatio.Equivalent (one.sub (one.sub x)) x :=
  let one := IntRatio.ofInt Int.one
  IntRatio.rec (motive := fun x => IntRatio.Equivalent (one.sub (one.sub x)) x) True.intro
    (fun a b => Polynomial.prove rationalRing rationalRingLaws
      (.cons ⟨a, b⟩ (Polynomial.Variables.nil rationalRing))
      (Polynomial.Expr.one.sub (Polynomial.Expr.one.sub Polynomial.e0)) Polynomial.e0 rfl) x

private theorem complement_iff (x y : IntRatio) :
    let one := IntRatio.ofInt Int.one
    Iff (IntRatio.Equivalent (one.sub x) (one.sub y)) (IntRatio.Equivalent x y) :=
  Iff.intro
    (fun h => (complement_twice x).symm.trans
      ((IntRatio.sub_congr (IntRatio.equivalent_refl _) h).trans (complement_twice y)))
    (fun h => IntRatio.sub_congr (IntRatio.equivalent_refl _) h)

private theorem square_eq_iff (x y : Int) :
    Iff (Eq (Int.square x) (Int.square y)) (Or (Eq x y) (Eq x y.neg)) :=
  have factor : Eq ((x.sub y).mul (y.add x)) ((Int.square x).sub (Int.square y)) :=
    Polynomial.prove intRing intRingLaws
      (.cons x (.cons y (Polynomial.Variables.nil intRing)))
      ((Polynomial.e0.sub Polynomial.e1).mul (Polynomial.e1.add Polynomial.e0))
      (Polynomial.e0.square.sub Polynomial.e1.square) rfl
  Iff.intro
    (fun h => (Int.mul_eq_zero.mp (factor.trans (Int.sub_eq_zero.mpr h))).elim
      (fun e => Or.inl (Int.sub_eq_zero.mp e))
      (fun e => Or.inr (intRingLaws.eq_neg_of_add_eq_zero e)))
    (fun h => h.elim (congrArg Int.square)
      (fun e => (congrArg Int.square e).trans (Int.neg_mul_neg y y)))

private theorem kappa_cross (A B C p q r : Int) :
    Iff (Eq ((Int.square q).mul ((A.mul B).mul (C.mul A)))
        (((Int.square p).mul (Int.square r)).mul (B.mul C)))
      (Eq ((Int.square (A.mul q)).mul (B.mul C)) ((Int.square (p.mul r)).mul (B.mul C))) :=
  open Polynomial in
  let vars := Variables.cons A (.cons B (.cons C (.cons p (.cons q (.cons r
    (Variables.nil intRing))))))
  have left : Eq ((Int.square q).mul ((A.mul B).mul (C.mul A)))
      ((Int.square (A.mul q)).mul (B.mul C)) :=
    prove intRing intRingLaws vars (e4.square.mul ((e0.mul e1).mul (e2.mul e0)))
      ((e0.mul e4).square.mul (e1.mul e2)) rfl
  have right : Eq (((Int.square p).mul (Int.square r)).mul (B.mul C))
      ((Int.square (p.mul r)).mul (B.mul C)) :=
    prove intRing intRingLaws vars ((e3.square.mul e5.square).mul (e1.mul e2))
      ((e3.mul e5).square.mul (e1.mul e2)) rfl
  Iff.intro (fun h => left.symm.trans (h.trans right)) (fun h => left.trans (h.trans right.symm))

/-- For a nonzero vertex `a`, the squared overlap of the opposite side is the product of the other
two exactly when `⟨a,a⟩⟨b,c⟩` equals `⟨a,b⟩⟨a,c⟩` up to sign. -/
theorem kappa_product_iff (a b c : Quad4) (ha : Not (Eq a Quad4.zero)) :
    Iff (IntRatio.Equivalent (kappa b c) ((kappa a b).mul (kappa c a)))
      (Or (Eq ((a.dot a).mul (b.dot c)) ((a.dot b).mul (a.dot c)))
        (Eq ((a.dot a).mul (b.dot c)) ((a.dot b).mul (a.dot c)).neg)) :=
  let p := a.dot b
  let q := b.dot c
  let r := c.dot a
  let opposite := edgeDenominator b c
  let incident := (edgeDenominator a b).mul (edgeDenominator c a)
  let oppositeNum := Int.square q
  let incidentNum := (Int.square p).mul (Int.square r)
  let fraction := IntRatio.value incidentNum incident
  let Target := fun t : Int =>
    Or (Eq ((a.dot a).mul q) (p.mul t)) (Eq ((a.dot a).mul q) (p.mul t).neg)
  have product : Eq ((kappa a b).mul (kappa c a)) fraction :=
    IntRatio.value_mul (Int.square p) (Int.square r) (edgeDenominator a b) (edgeDenominator c a)
  have hA := a.normSq_ne_zero ha
  have core : Iff (IntRatio.Equivalent (IntRatio.value oppositeNum opposite) fraction)
      (Target r) :=
    Arithmetic.natEq_cases opposite Nat.zero (fun _ => _)
      (fun h =>
        have parts : And (Eq (p.mul r) Int.zero) (Eq incident Nat.zero) :=
          (Nat.mul_eq_zero.mp h).elim
            (fun hb => And.intro
              ((congrArg (fun t : Int => t.mul r)
                ((a.dot_comm b).trans (dot_eq_zero b a hb))).trans (Int.zero_mul r))
              (Nat.mul_eq_zero.mpr (Or.inl (Nat.mul_eq_zero.mpr (Or.inr hb)))))
            (fun hc => And.intro
              ((congrArg p.mul (dot_eq_zero c a hc)).trans (Int.mul_zero p))
              (Nat.mul_eq_zero.mpr (Or.inr (Nat.mul_eq_zero.mpr (Or.inl hc)))))
        Iff.intro
          (fun _ => Or.inl (((congrArg (a.dot a).mul (edge_dot_zero b c h)).trans
            (Int.mul_zero _)).trans parts.left.symm))
          (fun _ => Eq.subst (motive := fun x => IntRatio.Equivalent x fraction)
            (congrArg (IntRatio.value oppositeNum) h).symm
            (Eq.subst (motive := fun y => IntRatio.Equivalent .undefined y)
              (congrArg (IntRatio.value incidentNum) parts.right).symm True.intro)))
      (fun h =>
        have hB := fun e => h (Nat.mul_eq_zero.mpr (Or.inl e))
        have hC := fun e => h (Nat.mul_eq_zero.mpr (Or.inr e))
        have cross := IntRatio.value_cross_iff oppositeNum incidentNum opposite incident h
          (nat_mul_ne_zero (nat_mul_ne_zero hA hB) (nat_mul_ne_zero hC hA))
        let N := Int.ofNat a.normSq
        have clear := kappa_cross N (Int.ofNat b.normSq) (Int.ofNat c.normSq) p q r
        have squares := square_eq_iff (N.mul q) (p.mul r)
        have sameNorm : Eq (N.mul q) ((a.dot a).mul q) :=
          congrArg (fun t : Int => t.mul q) a.normSq_cast
        Eq.subst (motive := fun t => Iff (IntRatio.Equivalent
            (IntRatio.value oppositeNum opposite) fraction)
            (Or (Eq t (p.mul r)) (Eq t (p.mul r).neg))) sameNorm
          (Iff.intro
            (fun e => squares.mp (Int.eq_of_mul_eq_mul_right
              (fun e => h (Int.ofNat_inj.mp e)) (clear.mp (cross.mp e))))
            (fun e => cross.mpr (clear.mpr (congrArg
              (fun t : Int => t.mul ((Int.ofNat b.normSq).mul (Int.ofNat c.normSq)))
              (squares.mpr e))))))
  Eq.subst (motive := fun x => Iff (IntRatio.Equivalent (kappa b c) x) (Target (a.dot c)))
    product.symm
    (Eq.subst (motive := fun t => Iff (IntRatio.Equivalent (kappa b c) fraction) (Target t))
      (c.dot_comm a) core)

/-- For a nonzero vertex `a`, the opposite spread is the sum of the two side spreads minus their
product exactly when `⟨a,a⟩⟨b,c⟩` equals `⟨a,b⟩⟨a,c⟩` up to sign. -/
theorem spread_pythagorean_iff (a b c : Quad4) (ha : Not (Eq a Quad4.zero)) :
    Iff (IntRatio.Equivalent (spread b c)
        (((spread a b).add (spread c a)).sub ((spread a b).mul (spread c a))))
      (Or (Eq ((a.dot a).mul (b.dot c)) ((a.dot b).mul (a.dot c)))
        (Eq ((a.dot a).mul (b.dot c)) ((a.dot b).mul (a.dot c)).neg)) :=
  have form := complement_product (kappa a b) (kappa c a)
  have strip := complement_iff (kappa b c) ((kappa a b).mul (kappa c a))
  have law := kappa_product_iff a b c ha
  Iff.intro (fun h => law.mp (strip.mp (h.trans form)))
    (fun h => (strip.mpr (law.mpr h)).trans form.symm)

/-- At a right vertex `a`, the opposite spread is the sum of the two side spreads minus their
product. Only the vertex `a` has to be nonzero; if `b` or `c` is zero, both sides are undefined and
the statement has no numerical content. -/
theorem rational_spherical_pythagorean_spread (a b c : Quad4) (ha : Not (Eq a Quad4.zero))
    (right : Eq ((a.dot a).mul (b.dot c)) ((a.dot b).mul (a.dot c))) :
    IntRatio.Equivalent (spread b c)
      (((spread a b).add (spread c a)).sub ((spread a b).mul (spread c a))) :=
  (spread_pythagorean_iff a b c ha).mpr (Or.inl right)

/-- At a right vertex of a triangle of three nonzero vectors, the opposite spread and the sum of
the two side spreads minus their product are both defined, and they are the same rational
number. -/
theorem rational_spherical_pythagorean_spread_defined (a b c : Quad4)
    (ha : Not (Eq a Quad4.zero)) (hb : Not (Eq b Quad4.zero)) (hc : Not (Eq c Quad4.zero))
    (right : Eq ((a.dot a).mul (b.dot c)) ((a.dot b).mul (a.dot c))) :
    And (Not (IntRatio.Equivalent (spread b c) .undefined))
      (And (Not (IntRatio.Equivalent
          (((spread a b).add (spread c a)).sub ((spread a b).mul (spread c a))) .undefined))
        (IntRatio.Equivalent (spread b c)
          (((spread a b).add (spread c a)).sub ((spread a b).mul (spread c a))))) :=
  have equal := rational_spherical_pythagorean_spread a b c ha right
  have den := nat_mul_ne_zero (b.normSq_ne_zero hb) (c.normSq_ne_zero hc)
  have left : Not (IntRatio.Equivalent (spread b c) .undefined) := fun e =>
    value_defined (spreadNumerator b c) (edgeDenominator b c) den
      ((spread_value b c den).symm.trans e)
  And.intro left (And.intro (fun e => left (equal.trans e)) equal)

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The vertex must be nonzero: the zero vector satisfies the right-angle identity with every
pair, yet for two equal unit vectors the opposite spread is zero while the other side is
undefined. -/
theorem spread_pythagorean_zero_vertex :
    And (Eq ((Quad4.zero.dot Quad4.zero).mul (Quad4.one.dot Quad4.one))
        ((Quad4.zero.dot Quad4.one).mul (Quad4.zero.dot Quad4.one)))
      (Not (IntRatio.Equivalent (spread Quad4.one Quad4.one)
        (((spread Quad4.zero Quad4.one).add (spread Quad4.one Quad4.zero)).sub
          ((spread Quad4.zero Quad4.one).mul (spread Quad4.one Quad4.zero))))) :=
  And.intro rfl (fun h => h)

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The spread law does not force a right angle: for `a = (1,0,0,0)`, `b = (1,1,0,0)` and
`c = (1,-2,1,0)` it holds, the Gram numerator is one, and the right-angle identity fails. -/
theorem spread_pythagorean_not_right :
    let a := Quad4.one
    let b : Quad4 := ⟨Int.one, Int.one, Int.zero, Int.zero⟩
    let c : Quad4 := ⟨Int.one, Int.two.neg, Int.one, Int.zero⟩
    And (IntRatio.Equivalent (spread b c)
        (((spread a b).add (spread c a)).sub ((spread a b).mul (spread c a))))
      (And (Eq (gramNumeratorOf a b c) Int.one)
        (Not (Eq ((a.dot a).mul (b.dot c)) ((a.dot b).mul (a.dot c))))) :=
  And.intro rfl (And.intro rfl (fun h =>
    False.elim (Eq.subst (motive := Int.rec (motive := fun _ => Prop) (fun _ => False)
      (fun _ => True)) h True.intro)))

end Omega.Geometry.SphericalLaws
