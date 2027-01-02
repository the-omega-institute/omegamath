/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.RootIsolation.RealEigenvector
public import OmegaMath.Arithmetic.RootIsolation.Symmetric.Spectral.PositiveForm
public import OmegaMath.Arithmetic.RootIsolation.Symmetric.Spectral.Trace
import OmegaInit.Data.List.Lemmas

/-!
Omega original.

Pairwise orthogonal eigenvectors of a symmetric rational matrix. For each eigenvalue `x` the program
goes through the columns of the projection that belongs to `x` and writes down pairwise orthogonal
vectors. It decides whether an entry is zero. This is possible because the entries are values of
rational polynomials at a root of a rational polynomial. The number of vectors for `x` is the
multiplicity of `x`. Eigenvectors for different eigenvalues are orthogonal. So for a matrix of size
`n` there are `n` pairwise orthogonal eigenvectors, none of them is zero, and every real vector is a
combination of them.

Instead of symmetry it is enough that the matrix becomes symmetric after its rows are multiplied by
positive numbers. The vectors are then orthogonal for these numbers as weights.
-/

noncomputable section

@[expose] public section

namespace Omega.RationalMatrix

open CoeffList (C sumOver withMultiplicity repeated)
open RatioInterval.Sequence (RealNumber IsDyadic)
open RatioInterval.Sequence.RealNumber (ring ringLaws ofRatio_isHom Equal)
open RatioPolynomial (polynomials polynomialsLaws realValue valuesAt EqualAt rootField rootFieldTest
  rootFieldLaws separablePart isRoot_iff_realValue realRoot rootPairs multiplicity
  hasMultiplicity_realRoot realRoots_root_unique)
open RangeMatrix (SymmetricFor product identity ScaledVector IsOrthogonalResolution
  orthogonalColumns weightedDot IsDefinite)
open Determinant (charpoly ScalesBy)

/-! ### Polynomials compared by their values -/

/-- Two rational polynomials are equal as values at a real number if and only if their real values
at this number are equal. -/
theorem equalAt_iff (x : RealNumber) (a b : List FiniteRatio) :
    Iff (EqualAt x.val a b) (Equal (realValue a x) (realValue b x)) :=
  have hom := CoeffList.aeval_isRingHom rationalRingLaws ringLaws ofRatio_isHom x
  have difference : Equal (realValue (polynomials.sub a b) x)
      (ring.sub (realValue a x) (realValue b x)) :=
    hom.map_sub polynomialsLaws ringLaws a b
  (isRoot_iff_realValue (polynomials.sub a b) x).trans (Iff.intro
    (fun h => ringLaws.sub_eq_zero_iff.mp (ringLaws.trans (ringLaws.symm difference) h))
    (fun h => ringLaws.trans difference (ringLaws.sub_eq_zero_iff.mpr h)))

/-- The value at a real number is a homomorphism from the polynomials that are compared by their
values at this number. -/
theorem realValue_isHom (x : RealNumber) : (valuesAt x.val).toCommSemiringOps.IsHom
    ring.toCommSemiringOps (fun a => realValue a x) :=
  have hom := CoeffList.aeval_isRingHom rationalRingLaws ringLaws ofRatio_isHom x
  ⟨fun a b e => (equalAt_iff x a b).mp e, ⟨hom.map_zero, hom.map_one⟩, hom.map_add, hom.map_mul⟩

/-! ### The vectors for one eigenvalue -/

/-- The real number in an interval of the list of eigenvalue intervals. -/
def eigenvalueAt (n : Nat) (m : Nat → Nat → FiniteRatio) {I : RatioInterval}
    (h : List.Mem I (eigenvalueIntervals n m)) : RealNumber :=
  ⟨realRoot (charpoly rationalRing n m) I,
    (hasMultiplicity_realRoot (charpoly_ne_zero n m) h).isDyadic⟩

/-- Pairwise orthogonal vectors for the eigenvalue in the interval `I`. The entries are rational
polynomials, and the vectors consist of their values at the eigenvalue. -/
def eigenspaceColumns (n : Nat) (w : Nat → FiniteRatio) (m : Nat → Nat → FiniteRatio)
    {I : RatioInterval} (h : List.Mem I (eigenvalueIntervals n m)) :
    List (ScaledVector (List FiniteRatio)) :=
  orthogonalColumns (f := rootField (separablePart (charpoly rationalRing n m)) I)
    (rootFieldTest _ h) (fun i => C (w i)) n (projectorPolynomial n m)

/-- Pairwise orthogonal real vectors for the eigenvalue in the interval `I`. -/
def eigenspaceBasis (n : Nat) (w : Nat → FiniteRatio) (m : Nat → Nat → FiniteRatio)
    {I : RatioInterval} (h : List.Mem I (eigenvalueIntervals n m)) :
    List (ScaledVector RealNumber) :=
  List.map (fun v => ⟨fun i => realValue (v.vector i) (eigenvalueAt n m h),
    realValue v.scale (eigenvalueAt n m h)⟩) (eigenspaceColumns n w m h)

section Columns

variable {n : Nat} {w : Nat → FiniteRatio} {m : Nat → Nat → FiniteRatio}
variable (pos : PositiveWeights n w) (sym : SymmetricFor rationalRing n w m)

/-- The matrix with real entries is symmetric for the real weights. -/
theorem symmetricFor_realMatrix (sym : SymmetricFor rationalRing n w m) :
    SymmetricFor ring n (realWeights w) (realMatrix m) := fun i j hi hj =>
  ringLaws.trans (ringLaws.symm (ofRatio_isHom.map_mul (w i) (m i j)))
    (ringLaws.trans (ofRatio_isHom.congr (sym i j hi hj)) (ofRatio_isHom.map_mul (w j) (m j i)))

/-- The number in an interval of the list is an eigenvalue. -/
theorem isEigenvalue_eigenvalueAt {I : RatioInterval}
    (h : List.Mem I (eigenvalueIntervals n m)) : IsEigenvalue n m (eigenvalueAt n m h).val :=
  (realRoots_root_unique (charpoly_ne_zero n m) h).left.left

include pos sym

/-- The vectors for one eigenvalue resolve the projection that belongs to this eigenvalue. -/
theorem isOrthogonalResolution_eigenspaceBasis {I : RatioInterval}
    (h : List.Mem I (eigenvalueIntervals n m)) :
    IsOrthogonalResolution ring n (realWeights w) (projector n m (eigenvalueAt n m h))
      (eigenspaceBasis n w m h) :=
  let x := eigenvalueAt n m h
  let F := rootField (separablePart (charpoly rationalRing n m)) I
  let W : Nat → List FiniteRatio := fun i => C (w i)
  let R := projectorPolynomial n m
  have hom : F.ring.toCommSemiringOps.IsHom ring.toCommSemiringOps (fun a => realValue a x) :=
    realValue_isHom x
  have weights : ∀ i, Equal (realValue (W i) x) (realWeights w i) := fun i =>
    CoeffList.aeval_C ringLaws.toCommSemiringLaws (w i) x
  have symmetric : SymmetricFor F.ring n W R := fun i j hi hj =>
    (equalAt_iff x (F.ring.mul (W i) (R i j)) (F.ring.mul (W j) (R j i))).mpr
      (ringLaws.trans (hom.map_mul (W i) (R i j)) (ringLaws.trans
        (ringLaws.mul_congr (weights i) (ringLaws.refl _))
        (ringLaws.trans (symmetricFor_projector sym x i j hi hj) (ringLaws.symm
          (ringLaws.trans (hom.map_mul (W j) (R j i))
            (ringLaws.mul_congr (weights j) (ringLaws.refl _)))))))
  have idempotent : ∀ i j, Nat.lt i n → Nat.lt j n →
      F.ring.eqv (product F.ring n R R i j) (R i j) := fun i j hi hj =>
    (equalAt_iff x (product F.ring n R R i j) (R i j)).mpr
      (ringLaws.trans (Determinant.map_product hom ringLaws n R R i j)
        (projector_mul_self (isSimplySplit_of_symmetricFor pos sym)
          (isEigenvalue_eigenvalueAt h) hi hj))
  have definite : IsDefinite F.ring n W := fun v e i hi =>
    (equalAt_iff x (v i) F.ring.zero).mpr (ringLaws.trans
      (isDefinite_realWeights pos (fun i => realValue (v i) x)
        (ringLaws.trans (ringLaws.symm (RangeMatrix.map_weightedDot ringLaws hom
          (fun i _ => weights i) v v)) (ringLaws.trans (hom.congr e) hom.map_zero)) i hi)
      (ringLaws.symm hom.map_zero))
  (RangeMatrix.isOrthogonalResolution_columns (rootFieldTest _ h) (rootFieldLaws _ h) definite
    symmetric idempotent).map ringLaws hom (fun i _ => weights i)

/-- The number of vectors for one eigenvalue is its multiplicity as a root of the characteristic
polynomial. -/
theorem length_eigenspaceBasis {I : RatioInterval}
    (h : List.Mem I (eigenvalueIntervals n m)) :
    Eq (eigenspaceBasis n w m h).length (multiplicity (charpoly rationalRing n m) I) :=
  eq_of_real_nsmul_one (ringLaws.trans
    (ringLaws.symm ((isOrthogonalResolution_eigenspaceBasis pos sym h).trace_eq ringLaws))
    (trace_projector (isSimplySplit_of_symmetricFor pos sym) (isEigenvalue_eigenvalueAt h)
      (hasMultiplicity_realRoot (charpoly_ne_zero n m) h)))

end Columns

/-! ### All eigenvectors -/

/-- The vectors for the eigenvalues in the intervals of a list, each one together with its
eigenvalue. -/
def eigenvectorsFrom (n : Nat) (w : Nat → FiniteRatio) (m : Nat → Nat → FiniteRatio)
    (L : List RatioInterval) : (∀ I, List.Mem I L → List.Mem I (eigenvalueIntervals n m)) →
      List (Prod RealNumber (ScaledVector RealNumber)) :=
  List.rec (motive := fun L => (∀ I, List.Mem I L → List.Mem I (eigenvalueIntervals n m)) →
      List (Prod RealNumber (ScaledVector RealNumber))) (fun _ => List.nil)
    (fun I L rest h => List.append
      (List.map (Prod.mk (eigenvalueAt n m (h I (List.Mem.head L))))
        (eigenspaceBasis n w m (h I (List.Mem.head L))))
      (rest (fun J k => h J (List.Mem.tail I k)))) L

/-- Computed eigenvectors of the matrix, each one together with its eigenvalue and with the inverse
of its inner product with itself. -/
def eigenbasis (n : Nat) (w : Nat → FiniteRatio) (m : Nat → Nat → FiniteRatio) :
    List (Prod RealNumber (ScaledVector RealNumber)) :=
  eigenvectorsFrom n w m (eigenvalueIntervals n m) (fun _ h => h)

/-- The list `L` consists of eigenvectors with their eigenvalues. The eigenvalues are the members of
the list of eigenvalues in the same order. The vectors are pairwise orthogonal for the weights `w`,
each one comes with the inverse of its inner product with itself, and the projections to them add up
to the identity matrix. -/
structure IsEigenbasis (n : Nat) (w : Nat → FiniteRatio) (m : Nat → Nat → FiniteRatio)
    (L : List (Prod RealNumber (ScaledVector RealNumber))) : Prop where
  values : Eq (List.map Prod.fst L) (eigenvalueList n m)
  scales : ∀ b : Prod RealNumber (ScaledVector RealNumber), List.Mem b L →
    ScalesBy ring n (realMatrix m) b.fst b.snd.vector
  resolution : IsOrthogonalResolution ring n (realWeights w) (identity ring) (List.map Prod.snd L)

section Basis

variable {n : Nat} {w : Nat → FiniteRatio} {m : Nat → Nat → FiniteRatio}
variable (pos : PositiveWeights n w) (sym : SymmetricFor rationalRing n w m)

private theorem dyadic {L : List RatioInterval}
    (h : ∀ I, List.Mem I L → List.Mem I (eigenvalueIntervals n m)) (I : RatioInterval)
    (k : List.Mem I L) : IsDyadic (realRoot (charpoly rationalRing n m) I) :=
  (hasMultiplicity_realRoot (charpoly_ne_zero n m) (h I k)).isDyadic

private theorem map_snd_mk (x : RealNumber) (B : List (ScaledVector RealNumber)) :
    Eq (List.map Prod.snd (List.map (Prod.mk x) B)) B :=
  List.rec (motive := fun B => Eq (List.map Prod.snd (List.map (Prod.mk x) B)) B) rfl
    (fun b _ ih => congrArg (List.cons b) ih) B

private theorem map_fst_append (x : RealNumber) (B : List (ScaledVector RealNumber))
    (L : List (Prod RealNumber (ScaledVector RealNumber))) :
    Eq (List.map Prod.fst (List.append (List.map (Prod.mk x) B) L))
      (repeated x B.length (List.map Prod.fst L)) :=
  List.rec (motive := fun B => Eq (List.map Prod.fst (List.append (List.map (Prod.mk x) B) L))
      (repeated x B.length (List.map Prod.fst L))) rfl
    (fun _ _ ih => congrArg (List.cons x) ih) B

include pos sym

private theorem eigenvectorsFrom_spec (L : List RatioInterval) :
    ∀ h : (∀ I, List.Mem I L → List.Mem I (eigenvalueIntervals n m)),
      let P := rootPairs (charpoly rationalRing n m) L (dyadic h)
      let K := List.map Prod.fst P
      let B := eigenvectorsFrom n w m L h
      List.Pairwise (fun x y : RealNumber => ring.Divides (ring.sub x y) ring.one) K →
        And (IsOrthogonalResolution ring n (realWeights w)
            (fun i j => sumOver ring K (fun x => projector n m x i j)) (List.map Prod.snd B))
          (And (∀ b : Prod RealNumber (ScaledVector RealNumber), List.Mem b B →
              And (List.Mem b.fst K) (ScalesBy ring n (realMatrix m) b.fst b.snd.vector))
            (Eq (List.map Prod.fst B) (withMultiplicity P))) :=
  let c := charpoly rationalRing n m
  let Basis := Prod RealNumber (ScaledVector RealNumber)
  List.rec (motive := fun L => ∀ h : (∀ I, List.Mem I L → List.Mem I (eigenvalueIntervals n m)),
      let P := rootPairs (charpoly rationalRing n m) L (dyadic h)
      let K := List.map Prod.fst P
      let B := eigenvectorsFrom n w m L h
      List.Pairwise (fun x y : RealNumber => ring.Divides (ring.sub x y) ring.one) K →
        And (IsOrthogonalResolution ring n (realWeights w)
            (fun i j => sumOver ring K (fun x => projector n m x i j)) (List.map Prod.snd B))
          (And (∀ b : Prod RealNumber (ScaledVector RealNumber), List.Mem b B →
              And (List.Mem b.fst K) (ScalesBy ring n (realMatrix m) b.fst b.snd.vector))
            (Eq (List.map Prod.fst B) (withMultiplicity P))))
    (fun _ _ => ⟨⟨List.Pairwise.nil, fun _ k => False.elim (List.not_mem_nil k),
      fun _ _ _ _ => ringLaws.refl _⟩, fun _ k => False.elim (List.not_mem_nil k), rfl⟩)
    (fun I L ih h apart =>
      let hI := h I (List.Mem.head L)
      let h' : ∀ J, List.Mem J L → List.Mem J (eigenvalueIntervals n m) :=
        fun J k => h J (List.Mem.tail I k)
      let x := eigenvalueAt n m hI
      let E := eigenspaceBasis n w m hI
      let K := List.map Prod.fst (rootPairs c L (dyadic h'))
      let B := eigenvectorsFrom n w m L h'
      have split := List.pairwise_cons.mp apart
      have rest := ih h' split.right
      have first := isOrthogonalResolution_eigenspaceBasis pos sym hI
      have scale : ∀ v : ScaledVector RealNumber, List.Mem v E →
          ScalesBy ring n (realMatrix m) x v.vector := fun _ hv =>
        first.scales_member ringLaws (fun _ _ hi hj => product_projector_eq
          (isSimplySplit_of_symmetricFor pos sym) (isEigenvalue_eigenvalueAt hI) hi hj) hv
      have whole := first.append ringLaws rest.left (fun u _ hu hv =>
        (List.mem_map.mp hv).elim (fun b hb =>
          Eq.subst (motive := fun v : ScaledVector RealNumber =>
              Equal (weightedDot ring n (realWeights w) u.vector v.vector) ring.zero) hb.right
            (SymmetricFor.weightedDot_eq_zero ringLaws (symmetricFor_realMatrix sym)
              (split.left b.fst (rest.right.left b hb.left).left) (scale u hu)
              (rest.right.left b hb.left).right)))
      have vectors : Eq (List.map Prod.snd (List.append (List.map (Prod.mk x) E) B))
          (List.append E (List.map Prod.snd B)) :=
        List.map_append.trans (congrArg (fun T => List.append T (List.map Prod.snd B))
          (map_snd_mk x E))
      ⟨Eq.subst (motive := IsOrthogonalResolution ring n (realWeights w) _) vectors.symm whole,
        fun b hb => (List.mem_append.mp hb).elim
          (fun hb => (List.mem_map.mp hb).elim (fun v hv => Eq.subst (motive := fun b : Basis =>
              And (List.Mem b.fst (List.cons x K)) (ScalesBy ring n (realMatrix m) b.fst
                b.snd.vector)) hv.right ⟨List.Mem.head K, scale v hv.left⟩))
          (fun hb => ⟨List.Mem.tail x (rest.right.left b hb).left, (rest.right.left b hb).right⟩),
        (map_fst_append x E B).trans (Eq.map₂ (repeated x) (length_eigenspaceBasis pos sym hI)
          rest.right.right)⟩) L

/-- **Orthogonal eigenvectors.** For a rational matrix that is symmetric for positive weights the
computed vectors are an orthogonal basis of eigenvectors. -/
theorem isEigenbasis_eigenbasis : IsEigenbasis n w m (eigenbasis n w m) :=
  have spec := eigenvectorsFrom_spec pos sym (eigenvalueIntervals n m) (fun _ h => h)
    (RatioPolynomial.unit_distinctRoots (charpoly_ne_zero n m))
  ⟨spec.right.right, fun b hb => (spec.right.left b hb).right, spec.left.congr ringLaws
    (fun _ _ hi hj => ringLaws.symm
      (sum_projector (isSimplySplit_of_symmetricFor pos sym) hi hj))⟩

end Basis

end Omega.RationalMatrix
