/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.RootIsolation.Symmetric.Spectral.Projector
import OmegaInit.Data.List.Lemmas
import OmegaInit.Data.List.Pairwise
import OmegaInit.Data.Nat.Basic

/-!
Omega original.

The trace of the projection that belongs to an eigenvalue of a simply split rational matrix is the
multiplicity of this eigenvalue as a root of the characteristic polynomial.
-/

noncomputable section

@[expose] public section

namespace Omega.RationalMatrix

open CoeffList (Same eval rootProduct sumOver memberSum)
open FiniteRatio (Equivalent Lt one)
open RatioInterval.Sequence (RealNumber)
open RatioInterval.Sequence.RealNumber (ofRatio ring ringLaws ofRatio_isHom Equal)
open RatioPolynomial (ratios toReal realPolynomials realPolynomialsLaws HasMultiplicity
  rootsWithMultiplicity)
open RangeMatrix (matrixValue trace)
open Determinant (charpoly)

/-- A simply split rational matrix of size `n` has `n` real eigenvalues, counted with
multiplicity. -/
theorem IsSimplySplit.length_eigenvalueList {n : Nat} {m : Nat → Nat → FiniteRatio}
    (split : IsSimplySplit n m) : Eq (eigenvalueList n m).length n :=
  split.elim (fun f hs => hs.elim (fun hf h => (length_eigenvalueList_eq_total n m).trans
    ((RatioPolynomial.total_multiplicity_eq_degree_of_divides_pow hf h.right (charpoly_ne_zero n m)
      (RangeMatrix.charpoly_divides_pow rationalRingLaws n m f h.left)).trans
        (degree_charpoly n m))))

private theorem trace_of_rootProduct (L : List RealNumber) {n : Nat} (e : Eq L.length n)
    (M : Nat → Nat → RealNumber)
    (h : Same ring.toCommSemiringOps (charpoly ring n M) (rootProduct ring L))
    (p : List RealNumber) : Equal (trace ring n (matrixValue ring n M p))
      (memberSum ring (List.map (eval ring.toCommSemiringOps p) L)) :=
  Eq.subst (motive := fun n => Same ring.toCommSemiringOps (charpoly ring n M)
      (rootProduct ring L) → Equal (trace ring n (matrixValue ring n M p))
        (memberSum ring (List.map (eval ring.toCommSemiringOps p) L))) e
    (fun h => RangeMatrix.trace_matrixValue_of_rootProduct ringLaws M L h p) h

/-- If all eigenvalues are real, then the trace of the value of a real polynomial at the matrix is
the sum of its values at the eigenvalues, each repeated by its multiplicity. -/
theorem trace_matrixValue_realMatrix {n : Nat} {m : Nat → Nat → FiniteRatio}
    (all : Eq (eigenvalueList n m).length n) (p : List RealNumber) :
    Equal (trace ring n (matrixValue ring n (realMatrix m) p))
      (sumOver ring (eigenvalueList n m) (eval ring.toCommSemiringOps p)) :=
  have same : Same ring.toCommSemiringOps (charpoly ring n (realMatrix m))
      (rootProduct ring (eigenvalueList n m)) :=
    have map : realPolynomials.eqv (toReal (charpoly rationalRing n m))
        (charpoly ring n (realMatrix m)) :=
      RangeMatrix.map_charpoly rationalRingLaws ringLaws ofRatio_isHom n m
    realPolynomialsLaws.trans (realPolynomialsLaws.symm map) (charpoly_eqv_rootProduct all)
  ringLaws.trans (trace_of_rootProduct (eigenvalueList n m) all (realMatrix m) same p)
    (ringLaws.toCommSemiringLaws.of_eq (CoeffList.sumOver_eq_memberSum ring (eigenvalueList n m)
      (eval ring.toCommSemiringOps p)).symm)

/-- **The trace of a projection.** For an eigenvalue `x` of a simply split matrix the trace of the
matrix `E x` is the multiplicity of `x` as a root of the characteristic polynomial. -/
theorem trace_projector {n : Nat} {m : Nat → Nat → FiniteRatio} (split : IsSimplySplit n m)
    {x : RealNumber} (hx : IsEigenvalue n m x.val) {k : Nat}
    (h : HasMultiplicity (charpoly rationalRing n m) x.val k) :
    Equal (trace ring n (projector n m x)) (ring.toCommSemiringOps.nsmul k ring.one) :=
  let S := ring.toCommSemiringOps
  let l := ringLaws.toCommSemiringLaws
  let c := charpoly rationalRing n m
  let hc := charpoly_ne_zero n m
  let L := rootsWithMultiplicity c hc
  let g : Prod RealNumber Nat → Prod RealNumber Nat → RealNumber := fun b d =>
    S.nsmul b.snd (eval S (interpolant n m d.fst) b.fst)
  have root : ∀ a, List.Mem a L → IsEigenvalue n m a.fst.val := fun _ ha =>
    RatioPolynomial.isRoot_of_mem_distinctRoots hc (List.mem_map.mpr ⟨_, ha, rfl⟩)
  have pairs : List.Pairwise (fun b d : Prod RealNumber Nat => And (Equal (g b d) ring.zero)
      (Equal (g d b) ring.zero)) L :=
    List.Pairwise.imp_of_mem (fun mb md u =>
      ⟨l.nsmul_zero _ (eval_interpolant_other (root _ md) (root _ mb) u),
        l.nsmul_zero _ (eval_interpolant_other (root _ mb) (root _ md)
          (CommRingOps.Divides.sub_comm ringLaws u))⟩)
      (RatioPolynomial.Increasing.apart (RatioPolynomial.increasing_rootsWithMultiplicity hc))
  (RatioPolynomial.exists_mem_distinctRoots hc hx).elim (fun y hy =>
    (RatioPolynomial.exists_multiplicity_of_mem hc hy.left).elim (fun j hj =>
      have same : Eq j k := hj.right.unique (h.congr hx hc y.property hy.right)
      have hy' := RatioPolynomial.isRoot_of_mem_distinctRoots hc hy.left
      have single : Equal (sumOver ring L (fun b => g b (Prod.mk y j)))
          (g (Prod.mk y j) (Prod.mk y j)) :=
        CoeffList.sumOver_single ringLaws (g := g) pairs hj.left
      have listed : Equal (sumOver ring (eigenvalueList n m) (eval S (interpolant n m y)))
          (sumOver ring L (fun b => g b (Prod.mk y j))) :=
        CoeffList.sumOver_withMultiplicity ringLaws L (eval S (interpolant n m y))
      have entries : Equal (trace ring n (projector n m x))
          (trace ring n (matrixValue ring n (realMatrix m) (interpolant n m y))) :=
        RangeRing.sum_congr ring ringLaws (fun i => projector n m x i i) _ (fun i =>
          ringLaws.trans (projector_congr n m hy.right i i) (projector_eq n m y i i)) n
      have whole : Equal (trace ring n (projector n m x)) (g (Prod.mk y j) (Prod.mk y j)) :=
        ringLaws.trans entries (ringLaws.trans
          (trace_matrixValue_realMatrix split.length_eigenvalueList (interpolant n m y))
          (ringLaws.trans listed single))
      ringLaws.trans whole (Eq.subst (motive := fun k => Equal (g (Prod.mk y j) (Prod.mk y j))
        (S.nsmul k ring.one)) same (l.nsmul_congr j (eval_interpolant_self hy')))))

/-- Two natural numbers are equal if they are equal as real numbers. -/
theorem eq_of_real_nsmul_one {j k : Nat} (h : Equal (ring.toCommSemiringOps.nsmul j ring.one)
    (ring.toCommSemiringOps.nsmul k ring.one)) : Eq j k :=
  let N : Nat → FiniteRatio := fun k => ratios.nsmul k one
  have real : ∀ k, Equal (ofRatio (N k)) (ring.toCommSemiringOps.nsmul k ring.one) := fun k =>
    ringLaws.trans (ofRatio_isHom.map_nsmul ringLaws.toCommSemiringLaws k one)
      (ringLaws.toCommSemiringLaws.nsmul_congr k ofRatio_isHom.map_one)
  have same : Equivalent (N j) (N k) := RatioInterval.Sequence.RealNumber.ofRatio_injective
    (ringLaws.trans (real j) (ringLaws.trans h (ringLaws.symm (real k))))
  have grows : ∀ {j k : Nat}, Nat.lt j k → Lt (N j) (N k) := fun {j _} l =>
    Nat.le.rec (n := j.succ) (motive := fun k _ => Lt (N j) (N k))
      (FiniteRatio.lt_add_of_pos FiniteRatio.zero_lt_one (N j))
      (fun {k} _ ih => FiniteRatio.lt_of_lt_of_le ih
        (FiniteRatio.le_of_lt (FiniteRatio.lt_add_of_pos FiniteRatio.zero_lt_one (N k)))) l
  (Nat.lt_trichotomy j k).elim
    (fun l => False.elim (FiniteRatio.lt_iff_not_le.mp (grows l)
      (FiniteRatio.ge_of_equivalent same)))
    (fun h => h.elim (fun e => e) (fun l => False.elim (FiniteRatio.lt_iff_not_le.mp (grows l)
      (FiniteRatio.le_of_equivalent same))))

end Omega.RationalMatrix
