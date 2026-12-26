/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Data.Int.Basic
import all OmegaInit.Prelude
import OmegaMath.Arithmetic.Euclidean.Division
public import OmegaMath.Geometry.BargmannGram.Determinant
public import OmegaMath.Matrix.GramDeterminant
import OmegaMath.Geometry.BargmannGram.Fractions
import OmegaMath.Geometry.BargmannGram.Polynomial

/-!
Omega original.

The square of the cyclic three-point invariant, the value of the normalized Gram determinant for
all triples including those with a zero vector, and the raw Gram determinant as a determinant.
-/

noncomputable section

@[expose] public section

namespace Omega.Geometry.BargmannGram

open Omega.Geometry.BargmannGram.Polynomial

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem square_denominator (A B C : Nat) :
    Eq (((A.mul B).mul C).mul ((A.mul B).mul C))
      (((A.mul B).mul (B.mul C)).mul (C.mul A)) :=
  let v := Expr.bind (Int.ofNat A) (Expr.bind (Int.ofNat B)
    (Expr.bind (Int.ofNat C) (fun _ => Int.zero)))
  let x := Expr.var Nat.zero
  let y := Expr.var Nat.zero.succ
  let z := Expr.var Nat.zero.succ.succ
  Int.ofNat_inj.mp (Expr.certify v ((x.mul y).mul z).sq
    (((x.mul y).mul (y.mul z)).mul (z.mul x)) rfl)

/-- The square of the cyclic three-point invariant is the product of the three squared
overlaps, as an equality of fractions and for every triple, zero vectors included. -/
theorem bargmann3_sq (a b c : Quad4) :
    Eq ((bargmann3 a b c).mul (bargmann3 a b c))
      (((kappa a b).mul (kappa b c)).mul (kappa c a)) :=
  let p := a.dot b
  let q := b.dot c
  let r := c.dot a
  let A := a.normSq
  let B := b.normSq
  let C := c.normSq
  have num : Eq (Int.square ((p.mul q).mul r))
      (((Int.square p).mul (Int.square q)).mul (Int.square r)) :=
    (Int.square_mul (p.mul q) r).trans
      (congrArg (fun t : Int => t.mul (Int.square r)) (Int.square_mul p q))
  have left := IntRatio.value_mul ((p.mul q).mul r) ((p.mul q).mul r)
    ((A.mul B).mul C) ((A.mul B).mul C)
  have right := (congrArg (fun t : IntRatio => t.mul (kappa c a))
      (IntRatio.value_mul (Int.square p) (Int.square q) (A.mul B) (B.mul C))).trans
    (IntRatio.value_mul ((Int.square p).mul (Int.square q)) (Int.square r)
      ((A.mul B).mul (B.mul C)) (C.mul A))
  left.trans ((Eq.map₂ IntRatio.value num (square_denominator A B C)).trans right.symm)

/-- A quaternion of nonzero squared norm is not the zero quaternion. -/
theorem ne_zero_of_normSq (a : Quad4) (h : Not (Eq a.normSq Nat.zero)) :
    Not (Eq a Quad4.zero) :=
  have sq := Nat.mul_zero Nat.zero
  have pair := (Eq.map₂ Nat.add sq sq).trans (Nat.add_zero Nat.zero)
  have zeroNorm : Eq Quad4.zero.normSq Nat.zero :=
    (Eq.map₂ Nat.add pair pair).trans (Nat.add_zero _)
  fun e => h ((congrArg Quad4.normSq e).trans zeroNorm)

/-- A fraction with nonzero denominator has a value. -/
theorem value_defined (n : Int) (d : Nat) (h : Not (Eq d Nat.zero)) :
    Not (IntRatio.Equivalent (IntRatio.value n d) .undefined) :=
  Nat.rec (motive := fun d => Not (Eq d Nat.zero) →
      Not (IntRatio.Equivalent (IntRatio.value n d) .undefined))
    (fun h _ => h rfl) (fun _ _ _ e => e) d h

/-- For three nonzero vectors the normalized Gram determinant and the raw Gram determinant over the
product of the three squared norms are both defined, and they are the same rational number. -/
theorem detGram3_value_defined (a b c : Quad4) (ha : Not (Eq a Quad4.zero))
    (hb : Not (Eq b Quad4.zero)) (hc : Not (Eq c Quad4.zero)) :
    And (Not (IntRatio.Equivalent (detGram3 a b c) .undefined))
      (And (Not (IntRatio.Equivalent
          (IntRatio.value (gramNumeratorOf a b c) (gramDenominator a b c)) .undefined))
        (IntRatio.Equivalent (detGram3 a b c)
          (IntRatio.value (gramNumeratorOf a b c) (gramDenominator a b c)))) :=
  have equal := detGram3_value a b c ha hb hc
  have right := value_defined (gramNumeratorOf a b c) (gramDenominator a b c)
    (nat_mul_ne_zero (nat_mul_ne_zero (a.normSq_ne_zero ha) (b.normSq_ne_zero hb))
      (c.normSq_ne_zero hc))
  And.intro (fun e => right (equal.symm.trans e)) (And.intro right equal)

/-- The formula for the normalized Gram determinant without nonzero hypotheses. If some vector is
zero, both sides are undefined and the statement has no numerical content; for three nonzero
vectors it is the numerical identity `detGram3_value_defined`. -/
theorem detGram3_value_all (a b c : Quad4) :
    IntRatio.Equivalent (detGram3 a b c)
      (IntRatio.value (gramNumeratorOf a b c) (gramDenominator a b c)) :=
  let N := ((a.dot b).mul (b.dot c)).mul (c.dot a)
  let K := ((kappa a b).add (kappa b c)).add (kappa c a)
  let D := gramDenominator a b c
  Arithmetic.natEq_cases D Nat.zero (fun _ => _)
    (fun h => Eq.subst (motive := fun d => IntRatio.Equivalent
        (((IntRatio.ofInt Int.one).add ((IntRatio.ofInt Int.two).mul (IntRatio.value N d))).sub K)
        (IntRatio.value (gramNumeratorOf a b c) d)) h.symm True.intro)
    (fun h =>
      have hab := fun e => h (Nat.mul_eq_zero.mpr (Or.inl e))
      detGram3_value a b c
        (ne_zero_of_normSq a (fun e => hab (Nat.mul_eq_zero.mpr (Or.inl e))))
        (ne_zero_of_normSq b (fun e => hab (Nat.mul_eq_zero.mpr (Or.inr e))))
        (ne_zero_of_normSq c (fun e => h (Nat.mul_eq_zero.mpr (Or.inr e)))))

/-- The numerator of the normalized Gram determinant is the determinant of the matrix of the
nine pairings. -/
theorem gramNumerator_eq_det3 (a b c : Quad4) :
    Eq (gramNumeratorOf a b c)
      (GramDeterminant.det3 intRing (a.dot a) (a.dot b) (a.dot c) (b.dot a) (b.dot b) (b.dot c)
        (c.dot a) (c.dot b) (c.dot c)) :=
  let D := GramDeterminant.det3 intRing
  have reduce : Eq (D (a.dot a) (a.dot b) (c.dot a) (a.dot b) (b.dot b) (b.dot c) (c.dot a)
      (b.dot c) (c.dot c)) (gramNumeratorOf a b c) :=
    GramDeterminant.det3_symmetric intRing intRingLaws (a.dot a) (b.dot b) (c.dot c) (a.dot b)
      (b.dot c) (c.dot a)
  reduce.symm.trans
    ((Eq.map₂ (fun s p => D (a.dot a) (a.dot b) s p (b.dot b) (b.dot c) (c.dot a)
      (b.dot c) (c.dot c)) (c.dot_comm a) (a.dot_comm b)).trans
      (congrArg (fun q => D (a.dot a) (a.dot b) (a.dot c) (b.dot a) (b.dot b) (b.dot c) (c.dot a)
        q (c.dot c)) (b.dot_comm c)))

end Omega.Geometry.BargmannGram
