/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.RootIsolation.Symmetric.Spectral.Rayleigh
import OmegaInit.Data.List.Lemmas
import OmegaInit.Data.Nat.Basic

/-!
Omega original.

The smallest and the largest eigenvalue of a symmetric rational matrix are the first and the last
member of the list of its eigenvalues. The quadratic form at a real vector `v` lies between these
two numbers times `⟨v, v⟩`, and eigenvectors attain both bounds.

A symmetric rational matrix is positive definite, that is, the form is positive at every vector that
is not zero, if and only if all eigenvalues are positive. It is positive semidefinite, that is, the
form is nowhere negative, if and only if no eigenvalue is negative. In both cases it is enough to
test the rational vectors.
-/

noncomputable section

@[expose] public section

namespace Omega.RationalMatrix

open FiniteRatio (Equivalent Le Lt)
open RatioInterval.Sequence (RealNumber Precedes)
open RatioInterval.Sequence.RealNumber (ofRatio ring ringLaws ofRatio_isHom Equal AtMost atMost_refl
  atMost_trans atMost_congr atMost_of_precedes atMost_ofRatio_iff atMost_of_equal equal_iff_atMost
  precedes_of_precedes_of_atMost precedes_zero_mul)
open RangeMatrix (SymmetricFor)
open Determinant (ScalesBy NonzeroBelow)

/-! ### The first and the last member of a list -/

/-- The first member of a list of real numbers, and zero for the empty list. -/
def firstMember (L : List RealNumber) : RealNumber :=
  List.rec (motive := fun _ => RealNumber) ring.zero (fun x _ _ => x) L

/-- The last member of a list of real numbers, and the number `d` for the empty list. -/
def lastMember (L : List RealNumber) (d : RealNumber) : RealNumber :=
  List.rec (motive := fun _ => RealNumber → RealNumber) (fun d => d)
    (fun x _ last _ => last x) L d

private theorem atMost_of_listed {x y : RealNumber} (h : Or (Eq x y) (Precedes x.val y.val)) :
    AtMost x y :=
  h.elim (fun e => Eq.subst (motive := AtMost x) e (atMost_refl x)) atMost_of_precedes

/-- In a list in increasing order the first member is at most every member. -/
theorem firstMember_atMost {L : List RealNumber} (h : List.Pairwise
    (fun x y : RealNumber => Or (Eq x y) (Precedes x.val y.val)) L) {y : RealNumber}
    (hy : List.Mem y L) : AtMost (firstMember L) y :=
  List.Pairwise.rec (motive := fun L _ => List.Mem y L → AtMost (firstMember L) y)
    (fun m => False.elim (List.not_mem_nil m))
    (fun {x _} first _ _ m => (List.mem_cons.mp m).elim
      (fun e => Eq.subst (motive := fun y => AtMost x y) e.symm (atMost_refl x))
      (fun m => atMost_of_listed (first y m))) h hy

private theorem lastMember_spec {L : List RealNumber} (h : List.Pairwise
    (fun x y : RealNumber => Or (Eq x y) (Precedes x.val y.val)) L) : ∀ x : RealNumber,
      (∀ y : RealNumber, List.Mem y L → AtMost x y) →
        And (And (AtMost x (lastMember L x)) (List.Mem (lastMember L x) (List.cons x L)))
          (∀ y, List.Mem y L → AtMost y (lastMember L x)) :=
  List.Pairwise.rec (motive := fun L _ => ∀ x : RealNumber,
      (∀ y : RealNumber, List.Mem y L → AtMost x y) →
        And (And (AtMost x (lastMember L x)) (List.Mem (lastMember L x) (List.cons x L)))
          (∀ y, List.Mem y L → AtMost y (lastMember L x)))
    (fun x _ => ⟨⟨atMost_refl x, List.Mem.head _⟩, fun _ m => False.elim (List.not_mem_nil m)⟩)
    (fun {z L} first _ ih x below =>
      have rest := ih z (fun y m => atMost_of_listed (first y m))
      ⟨⟨atMost_trans (below z (List.Mem.head L)) rest.left.left, List.Mem.tail x rest.left.right⟩,
        fun y m => (List.mem_cons.mp m).elim
          (fun e => Eq.subst (motive := fun y => AtMost y (lastMember L z)) e.symm rest.left.left)
          (rest.right y)⟩) h

/-- In a list in increasing order every member is at most the last one. -/
theorem atMost_lastMember {L : List RealNumber} (h : List.Pairwise
    (fun x y : RealNumber => Or (Eq x y) (Precedes x.val y.val)) L) {y : RealNumber}
    (hy : List.Mem y L) (d : RealNumber) : AtMost y (lastMember L d) :=
  List.casesOn (motive := fun L => List.Pairwise
      (fun x y : RealNumber => Or (Eq x y) (Precedes x.val y.val)) L → List.Mem y L →
        AtMost y (lastMember L d)) L (fun _ m => False.elim (List.not_mem_nil m))
    (fun x L h m =>
      have split := List.pairwise_cons.mp h
      have spec := lastMember_spec split.right x (fun y m => atMost_of_listed (split.left y m))
      (List.mem_cons.mp m).elim
        (fun e => Eq.subst (motive := fun y => AtMost y (lastMember L x)) e.symm spec.left.left)
        (spec.right y)) h hy

private theorem mem_members {L : List RealNumber} (h : List.Pairwise
    (fun x y : RealNumber => Or (Eq x y) (Precedes x.val y.val)) L)
    (ne : Nat.lt Nat.zero L.length) (d : RealNumber) :
    And (List.Mem (firstMember L) L) (List.Mem (lastMember L d) L) :=
  List.casesOn (motive := fun L => List.Pairwise
      (fun x y : RealNumber => Or (Eq x y) (Precedes x.val y.val)) L → Nat.lt Nat.zero L.length →
        And (List.Mem (firstMember L) L) (List.Mem (lastMember L d) L)) L
    (fun _ l => False.elim (Nat.lt_irrefl _ l))
    (fun x L h _ =>
      have split := List.pairwise_cons.mp h
      ⟨List.Mem.head L, (lastMember_spec split.right x
        (fun y m => atMost_of_listed (split.left y m))).left.right⟩) h ne

/-! ### The smallest and the largest eigenvalue -/

/-- The first member of the list of the eigenvalues, and zero if the matrix has no real
eigenvalue. -/
def smallestEigenvalue (n : Nat) (m : Nat → Nat → FiniteRatio) : RealNumber :=
  firstMember (eigenvalueList n m)

/-- The last member of the list of the eigenvalues, and zero if the matrix has no real
eigenvalue. -/
def largestEigenvalue (n : Nat) (m : Nat → Nat → FiniteRatio) : RealNumber :=
  lastMember (eigenvalueList n m) ring.zero

section Extremes

variable {n : Nat} {w : Nat → FiniteRatio} {m : Nat → Nat → FiniteRatio}

/-- Every eigenvalue lies between the first and the last member of the list. -/
theorem eigenvalue_between {x : RealNumber} (hx : IsEigenvalue n m x.val) :
    And (AtMost (smallestEigenvalue n m) x) (AtMost x (largestEigenvalue n m)) :=
  have hc := charpoly_ne_zero n m
  (RatioPolynomial.exists_mem_repeatedRoots hc hx).elim (fun _ hy =>
    have order := RatioPolynomial.pairwise_repeatedRoots hc
    have same := equal_iff_atMost.mp hy.right
    ⟨atMost_trans (firstMember_atMost order hy.left) same.right,
      atMost_trans same.left (atMost_lastMember order hy.left ring.zero)⟩)

variable (pos : PositiveWeights n w) (sym : SymmetricFor rationalRing n w m)
include pos sym

/-- The first and the last member of the list are eigenvalues. -/
theorem isEigenvalue_extremes (some : Nat.lt Nat.zero n) :
    And (IsEigenvalue n m (smallestEigenvalue n m).val)
      (IsEigenvalue n m (largestEigenvalue n m).val) :=
  have hc := charpoly_ne_zero n m
  have members := mem_members (RatioPolynomial.pairwise_repeatedRoots hc)
    (Eq.subst (motive := Nat.lt Nat.zero) (length_eigenvalueList_of_symmetricFor pos sym).symm some)
    ring.zero
  ⟨RatioPolynomial.isRoot_of_mem_repeatedRoots hc members.left,
    RatioPolynomial.isRoot_of_mem_repeatedRoots hc members.right⟩

/-- **Bounds for the form.** For every real vector `v` the number `⟨v, m v⟩` lies between the
smallest and the largest eigenvalue times `⟨v, v⟩`. -/
theorem quadraticForm_between (v : Nat → RealNumber) :
    And (AtMost (ring.mul (smallestEigenvalue n m) (squaredNorm n w v)) (quadraticForm n w m v))
      (AtMost (quadraticForm n w m v) (ring.mul (largestEigenvalue n m) (squaredNorm n w v))) :=
  ⟨atMost_quadraticForm pos sym (fun _ hx => (eigenvalue_between hx).left) v,
    quadraticForm_atMost pos sym (fun _ hx => (eigenvalue_between hx).right) v⟩

/-- For every eigenvalue there is an eigenvector with an entry that is smaller or greater than zero,
and the form at this vector is the eigenvalue times the inner product of the vector with itself. -/
theorem exists_eigenvector {x : RealNumber} (hx : IsEigenvalue n m x.val) :
    Exists fun v : Nat → RealNumber => And (HasNonzeroEntry n v)
      (And (ScalesBy ring n (realMatrix m) x v)
        (Equal (quadraticForm n w m v) (ring.mul x (squaredNorm n w v)))) :=
  have basis := isEigenbasis_eigenbasis pos sym
  (basis.exists_member hx).elim (fun b hb =>
    have scales : ScalesBy ring n (realMatrix m) x b.snd.vector := fun i hi =>
      ringLaws.trans (basis.scales b hb.left i hi)
        (ringLaws.mul_congr (ringLaws.symm hb.right) (ringLaws.refl _))
    ⟨b.snd.vector, basis.hasNonzeroEntry pos hb.left, scales, quadraticForm_of_scales w scales⟩)

/-- **The bounds are attained.** If the matrix has at least one row, then there are vectors `u` and
`v`, both with an entry that is smaller or greater than zero, at which the form is the smallest
eigenvalue times `⟨u, u⟩` and the largest eigenvalue times `⟨v, v⟩`. -/
theorem exists_extreme_vectors (some : Nat.lt Nat.zero n) :
    And (Exists fun u : Nat → RealNumber => And (HasNonzeroEntry n u)
        (Equal (quadraticForm n w m u) (ring.mul (smallestEigenvalue n m) (squaredNorm n w u))))
      (Exists fun v : Nat → RealNumber => And (HasNonzeroEntry n v)
        (Equal (quadraticForm n w m v) (ring.mul (largestEigenvalue n m) (squaredNorm n w v)))) :=
  have eigen := isEigenvalue_extremes pos sym some
  ⟨(exists_eigenvector pos sym eigen.left).elim (fun u hu => ⟨u, hu.left, hu.right.right⟩),
    (exists_eigenvector pos sym eigen.right).elim (fun v hv => ⟨v, hv.left, hv.right.right⟩)⟩

/-! ### Positive definite and semidefinite matrices -/

/-- **Positive semidefinite matrices.** The following three statements are equivalent: all
eigenvalues are at least zero, `⟨v, m v⟩` is at least zero for every real vector `v`, and the same
for every rational vector `v`. -/
theorem eigenvalues_nonneg_iff :
    And (Iff (∀ x : RealNumber, IsEigenvalue n m x.val → AtMost ring.zero x)
        (∀ v : Nat → RealNumber, AtMost ring.zero (quadraticForm n w m v)))
      (Iff (∀ x : RealNumber, IsEigenvalue n m x.val → AtMost ring.zero x)
        (∀ v : Nat → FiniteRatio, Le FiniteRatio.zero (rationalForm n w m v))) :=
  have main := atMost_eigenvalues_iff pos sym ring.zero
  have drop : ∀ {c y : RealNumber}, Iff (AtMost (ring.mul ring.zero c) y) (AtMost ring.zero y) :=
    fun {c _} => ⟨atMost_congr (ringLaws.zero_mul c) (ringLaws.refl _),
      atMost_congr (ringLaws.symm (ringLaws.zero_mul c)) (ringLaws.refl _)⟩
  ⟨main.left.trans ⟨fun h v => drop.mp (h v), fun h v => drop.mpr (h v)⟩,
    main.right.trans ⟨fun h v => atMost_ofRatio_iff.mp (drop.mp (h v)),
      fun h v => drop.mpr (atMost_ofRatio_iff.mpr (h v))⟩⟩

/-- **Positive definite matrices.** The following three statements are equivalent: all eigenvalues
are positive, `⟨v, m v⟩` is positive for every real vector `v` with an entry that is smaller or
greater than zero, and `⟨v, m v⟩` is positive for every rational vector `v` that is not zero. -/
theorem eigenvalues_positive_iff :
    And (Iff (∀ x : RealNumber, IsEigenvalue n m x.val → Precedes ring.zero.val x.val)
        (∀ v : Nat → RealNumber, HasNonzeroEntry n v →
          Precedes ring.zero.val (quadraticForm n w m v).val))
      (Iff (∀ x : RealNumber, IsEigenvalue n m x.val → Precedes ring.zero.val x.val)
        (∀ v : Nat → FiniteRatio, NonzeroBelow rationalRing n v →
          Lt FiniteRatio.zero (rationalForm n w m v))) :=
  have hc := charpoly_ne_zero n m
  have real : (∀ x : RealNumber, IsEigenvalue n m x.val → Precedes ring.zero.val x.val) →
      ∀ v : Nat → RealNumber, HasNonzeroEntry n v →
        Precedes ring.zero.val (quadraticForm n w m v).val := fun h v hv =>
    have some : Nat.lt Nat.zero n :=
      hv.elim (fun i hi => Nat.lt_of_le_of_lt (Nat.zero_le i) hi.left)
    precedes_of_precedes_of_atMost (y := ring.mul (smallestEigenvalue n m) (squaredNorm n w v))
      (precedes_zero_mul (h _ (isEigenvalue_extremes pos sym some).left)
        ((precedes_weightedDot_self_iff pos v).mpr hv)) (quadraticForm_between pos sym v).left
  have rational : (∀ v : Nat → RealNumber, HasNonzeroEntry n v →
        Precedes ring.zero.val (quadraticForm n w m v).val) →
      ∀ v : Nat → FiniteRatio, NonzeroBelow rationalRing n v →
        Lt FiniteRatio.zero (rationalForm n w m v) := fun h v hv =>
    have entry : HasNonzeroEntry n (fun i => ofRatio (v i)) := hv.elim (fun i hi => ⟨i, hi.left,
      (FiniteRatio.lt_or_le (v i) FiniteRatio.zero).elim (fun l => Or.inl ⟨Nat.zero, l⟩)
        (fun l => (FiniteRatio.equivalent_or_lt_of_le l).elim
          (fun e => False.elim (hi.right (FiniteRatio.equivalent_symm e)))
          (fun l => Or.inr ⟨Nat.zero, l⟩))⟩)
    (precedes_of_precedes_of_atMost (h _ entry)
      (atMost_of_equal (quadraticForm_ofRatio n w m v))).elim (fun _ l => l)
  have back : (∀ v : Nat → FiniteRatio, NonzeroBelow rationalRing n v →
        Lt FiniteRatio.zero (rationalForm n w m v)) →
      ∀ x : RealNumber, IsEigenvalue n m x.val → Precedes ring.zero.val x.val := fun h x hx =>
    have weak : ∀ v : Nat → FiniteRatio, Le FiniteRatio.zero (rationalForm n w m v) := fun v =>
      FiniteRatio.le_stable (fun no =>
        have none : ∀ i, Nat.lt i n → Equivalent (v i) FiniteRatio.zero := fun i hi =>
          (FiniteRatio.equivalent_or_not (v i) FiniteRatio.zero).elim (fun e => e)
            (fun ne => False.elim (no (FiniteRatio.le_of_lt (h v ⟨i, hi, ne⟩))))
        no (FiniteRatio.ge_of_equivalent (rationalRingLaws.toCommSemiringLaws.sum_eq_zero n
          (fun i hi => rationalRingLaws.toCommSemiringLaws.mul_of_right_zero _
            (rationalRingLaws.toCommSemiringLaws.mul_of_left_zero (none i hi) _)))))
    have nonneg : AtMost ring.zero x := (eigenvalues_nonneg_iff pos sym).right.mpr weak x hx
    have root : RatioPolynomial.IsRoot (CoeffList.X RatioPolynomial.ratios) ring.zero.val :=
      (RatioPolynomial.isRoot_iff_realValue _ ring.zero).mpr
        (CoeffList.aeval_X ringLaws.toCommSemiringLaws ofRatio_isHom ring.zero)
    have hX : Not (CoeffList.Same RatioPolynomial.ratios (CoeffList.X RatioPolynomial.ratios)
        List.nil) := fun z => rationalFieldLaws.one_ne_zero (z Nat.zero.succ)
    ((RatioPolynomial.IsRoot.atMost_iff hX hc root hx).mp nonneg).elim
      (fun e =>
        have zero : IsEigenvalue n m ring.zero.val :=
          (RatioPolynomial.isRoot_iff_realValue _ ring.zero).mpr (ringLaws.trans
            (realValue_congr _ e) ((RatioPolynomial.isRoot_iff_realValue _ x).mp hx))
        ((isEigenvalue_const_iff n m FiniteRatio.zero).mp zero).elim (fun v hv =>
          False.elim (FiniteRatio.ne_zero_of_pos (h v hv.nonzero)
            (rationalRingLaws.trans
              (RangeMatrix.weightedDot_apply_of_scales rationalRingLaws hv.scales w v)
              (rationalRingLaws.zero_mul _)))))
      (fun l => l)
  ⟨⟨real, fun h => back (rational h)⟩, ⟨fun h => rational (real h), back⟩⟩

end Extremes

end Omega.RationalMatrix
