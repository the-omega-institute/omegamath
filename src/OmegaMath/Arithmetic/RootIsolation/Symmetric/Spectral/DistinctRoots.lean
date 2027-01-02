/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Matrix.Interpolation
public import OmegaMath.Arithmetic.RootIsolation.Symmetric.Eigenvalues
public import OmegaMath.Arithmetic.RootIsolation.Symmetric.RootsBelow
import OmegaInit.Data.List.Lemmas
import OmegaInit.Data.List.Pairwise

/-!
Omega original.

The different real roots of a rational polynomial as a list of real numbers in increasing order,
each written down once. The differences of two of them are invertible. If a polynomial has as many
different real roots as its degree, then it is a constant times the product of the factors `X - x`
over this list.

A rational matrix is called simply split if a rational polynomial with this property vanishes at it.
Every rational matrix that is symmetric for positive weights is simply split. For a simply split
matrix the product of the factors `X - x` over the different eigenvalues vanishes at the matrix.
-/

noncomputable section

@[expose] public section

namespace Omega

open CoeffList (Same coeff rootProduct)
open FiniteRatio (Equivalent)
open RatioInterval.Sequence (RealNumber Precedes)
open RatioInterval.Sequence.RealNumber (ofRatio ring ringLaws ofRatio_isHom Equal unit_of_precedes)

namespace RatioPolynomial

variable (p : List FiniteRatio) (hp : Not (Same ratios p List.nil))

/-- The different real roots of a nonzero polynomial in increasing order, each one written down
once. -/
def distinctRoots : List RealNumber := List.map Prod.fst (rootsWithMultiplicity p hp)

variable {p}
include hp

/-- Each member of the list occurs with its multiplicity in the list of roots with
multiplicities. -/
theorem exists_multiplicity_of_mem {x : RealNumber} (h : List.Mem x (distinctRoots p hp)) :
    Exists fun k => And (List.Mem (Prod.mk x k) (rootsWithMultiplicity p hp))
      (HasMultiplicity p x.val k) :=
  (List.mem_map.mp h).elim (fun a ha => Eq.subst (motive := fun x : RealNumber => Exists fun k =>
      And (List.Mem (Prod.mk x k) (rootsWithMultiplicity p hp)) (HasMultiplicity p x.val k))
    ha.right ⟨a.snd, ha.left, hasMultiplicity_of_mem hp ha.left⟩)

/-- The members of the list are roots. -/
theorem isRoot_of_mem_distinctRoots {x : RealNumber} (h : List.Mem x (distinctRoots p hp)) :
    IsRoot p x.val :=
  (List.mem_map.mp h).elim (fun _ ha => Eq.subst (motive := fun x : RealNumber => IsRoot p x.val)
    ha.right (((mem_rootsWithMultiplicity hp).mp ha.left).elim (fun _ hI =>
      Eq.subst (motive := IsRoot p) hI.right.left.symm
        (realRoots_root_unique hp hI.left).left.left)))

/-- Every root is equal to a member of the list. -/
theorem exists_mem_distinctRoots {x : Nat → RatioInterval} (h : IsRoot p x) :
    Exists fun y : RealNumber => And (List.Mem y (distinctRoots p hp))
      (RatioInterval.Sequence.Overlap x y.val) :=
  (exists_mem_repeatedRoots hp h).elim (fun y hy =>
    ⟨y, (CoeffList.exists_of_mem_withMultiplicity hy.left).elim (fun a ha =>
      List.mem_map.mpr ⟨a, ha.left, ha.right⟩), hy.right⟩)

/-- The members of the list increase strictly. -/
theorem precedes_distinctRoots :
    List.Pairwise (fun x y : RealNumber => Precedes x.val y.val) (distinctRoots p hp) :=
  List.pairwise_map.mpr (List.Pairwise.imp (fun h => ⟨Nat.zero, h Nat.zero Nat.zero⟩)
    (increasing_rootsWithMultiplicity hp))

/-- The differences of two members of the list are invertible. -/
theorem unit_distinctRoots : List.Pairwise (fun x y : RealNumber =>
    ring.Divides (ring.sub x y) ring.one) (distinctRoots p hp) :=
  List.Pairwise.imp unit_of_precedes (precedes_distinctRoots hp)

/-- The length of the list is the number of isolating intervals. -/
theorem length_distinctRoots :
    Eq (distinctRoots p hp).length (realRoots p hp).length :=
  have pairs : ∀ (L : List RatioInterval) (h : ∀ I, List.Mem I L →
      RatioInterval.Sequence.IsDyadic (realRoot p I)), Eq (rootPairs p L h).length L.length :=
    fun L => List.rec (motive := fun L => ∀ h : (∀ I, List.Mem I L →
        RatioInterval.Sequence.IsDyadic (realRoot p I)), Eq (rootPairs p L h).length L.length)
      (fun _ => rfl) (fun _ _ ih h => congrArg Nat.succ (ih (fun J m => h J (List.Mem.tail _ m)))) L
  (List.length_map _).trans (pairs (realRoots p hp) _)

/-- A polynomial that has as many different real roots as its degree is the coefficient of highest
degree times the product of the factors `X - x` over its different real roots `x`. -/
theorem eqv_rootProduct_distinctRoots (all : Eq (realRoots p hp).length (degree p)) :
    realPolynomials.eqv (toReal p) (realPolynomials.mul
      (CoeffList.C (coeff ring.toCommSemiringOps (toReal p) (degree p)))
      (rootProduct ring (distinctRoots p hp))) :=
  let s := ringLaws.toCommSemiringLaws
  have n : Eq (distinctRoots p hp).length (degree p) := (length_distinctRoots hp).trans all
  have above : ∀ k, Nat.lt (degree p) k →
      Equal (coeff ring.toCommSemiringOps (toReal p) k) ring.zero := fun k l =>
    ringLaws.trans (CoeffList.coeff_map s ofRatio_isHom p k)
      (ofRatio_isHom.congr (CoeffList.coeff_eq_zero_of_size_le ratiosLaws fieldTest
        (Nat.rec (motive := fun n => Nat.lt (Nat.pred n) k → Nat.le n k)
          (fun _ => Nat.zero_le k) (fun _ _ l => l) (size p) l)))
  CoeffList.IsMonic.eqv_of_divides ringLaws
    (Eq.subst (motive := CoeffList.IsMonic ring _) n
      (CoeffList.isMonic_rootProduct ringLaws (distinctRoots p hp)))
    (CoeffList.rootProduct_divides_of_roots ringLaws (unit_distinctRoots hp) (fun x hx =>
      ringLaws.trans (s.of_eq (CoeffList.eval_map ofRatio p x))
        ((isRoot_iff_realValue p x).mp (isRoot_of_mem_distinctRoots hp hx)))) above

end RatioPolynomial

namespace RationalMatrix

open RatioPolynomial (ratios polynomials polynomialsLaws degree realRoots distinctRoots toReal
  realPolynomials realPolynomialsLaws IsRoot isRoot_iff_realValue)
open RangeMatrix (matrixValue SymmetricFor)
open Determinant (charpoly)

/-- A rational matrix is simply split if a rational polynomial that has as many different real roots
as its degree vanishes at the matrix. In other words, the matrix is diagonalizable over the real
numbers. -/
def IsSimplySplit (n : Nat) (m : Nat → Nat → FiniteRatio) : Prop :=
  Exists fun f : List FiniteRatio => Exists fun hf : Not (Same ratios f List.nil) =>
    And (Annihilates n m f) (Eq (realRoots f hf).length (degree f))

/-- Every rational matrix that is symmetric for positive weights is simply split. -/
theorem isSimplySplit_of_symmetricFor {n : Nat} {w : Nat → FiniteRatio}
    {m : Nat → Nat → FiniteRatio} (pos : PositiveWeights n w)
    (h : SymmetricFor rationalRing n w m) : IsSimplySplit n m :=
  ⟨minimalPolynomial n m, minimalPolynomial_ne_zero n m, annihilates_minimalPolynomial pos h,
    length_realRoots_minimalPolynomial pos h⟩

/-- The different eigenvalues of a rational matrix in increasing order, each one written down
once. -/
def distinctEigenvalues (n : Nat) (m : Nat → Nat → FiniteRatio) : List RealNumber :=
  distinctRoots (charpoly rationalRing n m) (charpoly_ne_zero n m)

/-- The matrix with the entries of a rational matrix as real numbers. -/
def realMatrix (m : Nat → Nat → FiniteRatio) (i j : Nat) : RealNumber := ofRatio (m i j)

/-- **The product over the different eigenvalues.** For a simply split matrix the product of the
factors `X - x` over the different eigenvalues `x` vanishes at the matrix. -/
theorem matrixValue_rootProduct_distinctEigenvalues {n : Nat} {m : Nat → Nat → FiniteRatio}
    (split : IsSimplySplit n m) {i j : Nat} (hi : Nat.lt i n) (hj : Nat.lt j n) :
    Equal (matrixValue ring n (realMatrix m) (rootProduct ring (distinctEigenvalues n m)) i j)
      ring.zero :=
  let c := charpoly rationalRing n m
  let K := distinctEigenvalues n m
  let s := ringLaws.toCommSemiringLaws
  have l := realPolynomialsLaws
  split.elim (fun f hs => hs.elim (fun hf h =>
    let g := RatioPolynomial.gcd f c
    have spec := RatioPolynomial.gcd_spec f c
    have dvd := (spec.right.left g).mp ⟨polynomials.one, polynomialsLaws.symm
      (polynomialsLaws.mul_one g)⟩
    have hg : Not (Same ratios g List.nil) := fun z =>
      dvd.left.elim (fun u hu => hf (polynomialsLaws.trans hu (polynomialsLaws.trans
        (polynomialsLaws.mul_congr (b := polynomials.zero) (polynomialsLaws.trans z
          (polynomialsLaws.symm (CoeffList.C_zero RatioPolynomial.ratiosLaws)))
          (polynomialsLaws.refl u))
        (polynomialsLaws.trans (polynomialsLaws.zero_mul u)
          (CoeffList.C_zero RatioPolynomial.ratiosLaws)))))
    have all := RatioPolynomial.length_realRoots_of_divides hf h.right dvd.left hg
    have vanishes : Annihilates n m g := fun i j hi hj =>
      let V := matrixValue rationalRing n m
      let E := RatioPolynomial.extendedGcd f c
      have part : ∀ (u v : List FiniteRatio), Annihilates n m v →
          Equivalent (V (polynomials.mul u v) i j) FiniteRatio.zero := fun u v hv =>
        hv.of_divides ⟨u, polynomialsLaws.mul_comm u v⟩ i j hi hj
      rationalRingLaws.trans (RangeMatrix.matrixValue_congr rationalRingLaws n
          (fun _ _ _ _ => rationalRingLaws.refl _) (polynomialsLaws.symm spec.left) hi j)
        (rationalRingLaws.trans (RangeMatrix.matrixValue_add rationalRingLaws n m
            (polynomials.mul E.left f) (polynomials.mul E.right c) i j)
          (rationalRingLaws.toCommSemiringLaws.add_eq_zero (part E.left f h.left)
            (part E.right c (annihilates_charpoly n m))))
    have product : realPolynomials.Divides (toReal g) (rootProduct ring K) :=
      let a := coeff ring.toCommSemiringOps (toReal g) (degree g)
      have factor := RatioPolynomial.eqv_rootProduct_distinctRoots hg all
      have unit : ring.Divides a ring.one :=
        ⟨ofRatio (coeff ratios g (degree g)).inv,
          ringLaws.symm (ringLaws.trans (ringLaws.mul_congr
              (CoeffList.coeff_map s ofRatio_isHom g (degree g)) (ringLaws.refl _))
            (ringLaws.trans (ringLaws.symm (ofRatio_isHom.map_mul _ _))
              (ofRatio_isHom.congr (rationalFieldLaws.mul_inv
                (CoeffList.coeff_ne_zero_of_size RatioPolynomial.ratiosLaws
                  RatioPolynomial.fieldTest (CoeffList.size_eq_succ_pred
                    RatioPolynomial.ratiosLaws RatioPolynomial.fieldTest hg))))))⟩
      have divides : realPolynomials.Divides
          (rootProduct ring (distinctRoots g hg)) (rootProduct ring K) :=
        CoeffList.rootProduct_divides_of_roots ringLaws
          (RatioPolynomial.unit_distinctRoots hg) (fun x hx =>
            have root : IsRoot c x.val :=
              (RatioPolynomial.isRoot_of_mem_distinctRoots hg hx).of_divides dvd.right
            (RatioPolynomial.exists_mem_distinctRoots (charpoly_ne_zero n m) root).elim
              (fun _ hy => CoeffList.eval_rootProduct_eq_zero ringLaws hy.left hy.right))
      unit.elim (fun b hb => divides.elim (fun q hq =>
        ⟨realPolynomials.mul (CoeffList.C b) q, l.symm (l.trans
          (l.mul_congr factor (l.refl _)) (l.trans
            (Polynomial.prove realPolynomials l (.cons (CoeffList.C a)
                (.cons (rootProduct ring (distinctRoots g hg)) (.cons (CoeffList.C b)
                  (.cons q (.nil realPolynomials)))))
              ((Polynomial.e0.mul Polynomial.e1).mul (Polynomial.e2.mul Polynomial.e3))
              ((Polynomial.e0.mul Polynomial.e2).mul (Polynomial.e1.mul Polynomial.e3)) rfl)
            (l.trans (l.mul_congr (l.trans
                (l.symm ((CoeffList.C_isRingHom ringLaws).map_mul a b))
                ((CoeffList.C_isRingHom ringLaws).congr (ringLaws.symm hb))) (l.symm hq))
              (l.one_mul _))))⟩))
    RangeMatrix.matrixValue_eq_zero_of_divides ringLaws n (realMatrix m) product
      (fun i j hi hj => ringLaws.trans
        (ringLaws.symm (RangeMatrix.map_matrixValue ringLaws ofRatio_isHom n m g i j))
        (ofRatio_isHom.congr (vanishes i j hi hj))) hi hj))

end RationalMatrix

end Omega
