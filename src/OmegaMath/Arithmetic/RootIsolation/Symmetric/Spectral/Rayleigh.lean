/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.RootIsolation.Symmetric.Spectral.Coordinates
import OmegaInit.Data.List.Lemmas

/-!
Omega original.

The quadratic form of a symmetric rational matrix and its eigenvalues. A real number `c` is at most
every eigenvalue if and only if `c ⟨v, v⟩` is at most `⟨v, m v⟩` for every real vector `v`, and it
is enough to know this for the rational vectors. The same holds for upper bounds.
-/

noncomputable section

@[expose] public section

namespace Omega.RationalMatrix

open CoeffList (sumOver)
open RatioInterval.Sequence (RealNumber Approximates)
open RatioInterval.Sequence.RealNumber (ofRatio ring ringLaws ofRatio_isHom Equal approximates_add
  approximates_mul approximates_neg AtMost atMost_refl atMost_trans atMost_congr atMost_add
  atMost_iff_sub atMost_ofRatio_iff atMost_zero_mul atMost_zero_square atMost_mul_left
  atMost_mul_right atMost_of_precedes atMost_zero_of_approximates atMost_upper lower_atMost)
open RangeMatrix (SymmetricFor ScaledVector weightedDot apply)
open Determinant (ScalesBy)
open Polynomial (prove e0 e1 e2)

/-! ### The quadratic form -/

/-- The inner product `⟨v, m v⟩` of a real vector with its product with the matrix. -/
def quadraticForm (n : Nat) (w : Nat → FiniteRatio) (m : Nat → Nat → FiniteRatio)
    (v : Nat → RealNumber) : RealNumber :=
  weightedDot ring n (realWeights w) v (apply ring n (realMatrix m) v)

/-- The inner product `⟨v, v⟩` of a real vector with itself. -/
def squaredNorm (n : Nat) (w : Nat → FiniteRatio) (v : Nat → RealNumber) : RealNumber :=
  weightedDot ring n (realWeights w) v v

/-- The inner product `⟨v, m v⟩` for a rational vector. -/
def rationalForm (n : Nat) (w : Nat → FiniteRatio) (m : Nat → Nat → FiniteRatio)
    (v : Nat → FiniteRatio) : FiniteRatio :=
  weightedDot rationalRing n w v (apply rationalRing n m v)

section Rational

variable (n : Nat) (w : Nat → FiniteRatio) (m : Nat → Nat → FiniteRatio) (v : Nat → FiniteRatio)

/-- The inner product of a rational vector with itself is the real one. -/
theorem squaredNorm_ofRatio : Equal (squaredNorm n w (fun i => ofRatio (v i)))
    (ofRatio (weightedDot rationalRing n w v v)) :=
  ringLaws.symm (RangeMatrix.map_weightedDot ringLaws ofRatio_isHom
    (fun _ _ => ringLaws.refl _) v v)

/-- The form at a rational vector is the real one. -/
theorem quadraticForm_ofRatio : Equal (quadraticForm n w m (fun i => ofRatio (v i)))
    (ofRatio (rationalForm n w m v)) :=
  ringLaws.trans (RangeMatrix.weightedDot_congr ringLaws (fun _ _ => ringLaws.refl _)
      (fun i _ => ringLaws.symm
        (Determinant.map_product ofRatio_isHom ringLaws n m (fun k _ => v k) i Nat.zero)))
    (ringLaws.symm (RangeMatrix.map_weightedDot ringLaws ofRatio_isHom
      (fun _ _ => ringLaws.refl _) v (apply rationalRing n m v)))

end Rational

/-- For an eigenvector with the eigenvalue `y` the form is `y ⟨v, v⟩`. -/
theorem quadraticForm_of_scales {n : Nat} (w : Nat → FiniteRatio) {m : Nat → Nat → FiniteRatio}
    {y : RealNumber} {v : Nat → RealNumber} (h : ScalesBy ring n (realMatrix m) y v) :
    Equal (quadraticForm n w m v) (ring.mul y (squaredNorm n w v)) :=
  RangeMatrix.weightedDot_apply_of_scales ringLaws h (realWeights w) v

/-! ### Approximation by rational vectors -/

private theorem approximates_sum {s : Nat → Nat → FiniteRatio} {f : Nat → RealNumber} (n : Nat)
    (h : ∀ i, Approximates (s i) (f i).val) :
    Approximates (fun k => rationalRing.toCommSemiringOps.sum (fun i => s i k) n)
      (ring.toCommSemiringOps.sum f n).val :=
  Nat.rec (motive := fun n =>
      Approximates (fun k => rationalRing.toCommSemiringOps.sum (fun i => s i k) n)
        (ring.toCommSemiringOps.sum f n).val) (Approximates.const FiniteRatio.zero)
    (fun n ih => approximates_add (x := ring.toCommSemiringOps.sum f n) (y := f n) ih (h n)) n

private theorem approximates_weightedDot (n : Nat) (w : Nat → FiniteRatio)
    {s t : Nat → Nat → FiniteRatio} {u v : Nat → RealNumber}
    (hu : ∀ i, Approximates (s i) (u i).val) (hv : ∀ i, Approximates (t i) (v i).val) :
    Approximates (fun k => weightedDot rationalRing n w (fun i => s i k) (fun i => t i k))
      (weightedDot ring n (realWeights w) u v).val :=
  approximates_sum n (s := fun i k => (w i).mul ((s i k).mul (t i k)))
    (f := fun i => ring.mul (realWeights w i) (ring.mul (u i) (v i))) (fun i =>
      approximates_mul (x := realWeights w i) (y := ring.mul (u i) (v i))
        (Approximates.const (w i)) (approximates_mul (hu i) (hv i)))

private theorem approximates_apply (n : Nat) (m : Nat → Nat → FiniteRatio)
    {s : Nat → Nat → FiniteRatio} {u : Nat → RealNumber}
    (hu : ∀ i, Approximates (s i) (u i).val) (i : Nat) :
    Approximates (fun k => apply rationalRing n m (fun i => s i k) i)
      (apply ring n (realMatrix m) u i).val :=
  approximates_sum n (s := fun j k => (m i j).mul (s j k))
    (f := fun j => ring.mul (realMatrix m i j) (u j)) (fun j =>
      approximates_mul (x := realMatrix m i j) (Approximates.const (m i j)) (hu j))

private theorem approximates_forms (n : Nat) (w : Nat → FiniteRatio) (m : Nat → Nat → FiniteRatio)
    (v : Nat → RealNumber) :
    And (Approximates (fun k => rationalForm n w m (fun i => (v i).approximation k))
        (quadraticForm n w m v).val)
      (Approximates (fun k => weightedDot rationalRing n w (fun i => (v i).approximation k)
        (fun i => (v i).approximation k)) (squaredNorm n w v).val) :=
  have entries : ∀ i, Approximates (v i).approximation (v i).val := fun i => (v i).approximates
  ⟨approximates_weightedDot n w entries (approximates_apply n m entries),
    approximates_weightedDot n w entries entries⟩

private theorem approximates_upper (x : RealNumber) :
    Approximates (fun n => (x.val n).upper) x.val := fun k => ⟨k, fun n l =>
  ⟨FiniteRatio.le_trans (x.property.nested k n l).left (x.property.ordered n),
    (x.property.nested k n l).right⟩⟩

/-! ### Bounds -/

/-- If each term of a sum over a list is at most the term of a second sum, then the first sum is at
most the second one. -/
theorem atMost_sumOver {B : Type} {f g : B → RealNumber} {L : List B}
    (h : ∀ b, List.Mem b L → AtMost (f b) (g b)) : AtMost (sumOver ring L f) (sumOver ring L g) :=
  List.rec (motive := fun L => (∀ b, List.Mem b L → AtMost (f b) (g b)) →
      AtMost (sumOver ring L f) (sumOver ring L g)) (fun _ => atMost_refl _)
    (fun b L ih h => atMost_add (h b (List.Mem.head L)) (ih (fun c m => h c (List.Mem.tail b m))))
    L h

section Bounds

variable {n : Nat} {w : Nat → FiniteRatio} {m : Nat → Nat → FiniteRatio}
variable (pos : PositiveWeights n w) (sym : SymmetricFor rationalRing n w m)

private theorem atMost_zero_ratio (pos : PositiveWeights n w) (v : Nat → FiniteRatio) :
    AtMost ring.zero (ofRatio (weightedDot rationalRing n w v v)) :=
  atMost_congr (ringLaws.refl _) (squaredNorm_ofRatio n w v)
    (atMost_zero_weightedDot_self pos (fun i => ofRatio (v i)))

/-- A lower bound for the form at the rational vectors holds at all real vectors. -/
theorem atMost_quadraticForm_of_rational (pos : PositiveWeights n w) {c : RealNumber}
    (h : ∀ v : Nat → FiniteRatio, AtMost (ring.mul c
      (ofRatio (weightedDot rationalRing n w v v))) (ofRatio (rationalForm n w m v)))
    (v : Nat → RealNumber) :
    AtMost (ring.mul c (squaredNorm n w v)) (quadraticForm n w m v) :=
  have near := approximates_forms n w m v
  atMost_iff_sub.mpr (atMost_zero_of_approximates
    (approximates_add (x := quadraticForm n w m v) (y := ring.neg (ring.mul c (squaredNorm n w v)))
      near.left (approximates_neg (x := ring.mul c (squaredNorm n w v))
        (approximates_mul c.approximates near.right)))
    (fun k => FiniteRatio.sub_nonneg_iff.mpr (atMost_ofRatio_iff.mp (atMost_trans
      (atMost_congr (ringLaws.symm (ofRatio_isHom.map_mul _ _)) (ringLaws.refl _)
        (atMost_mul_right (atMost_zero_ratio pos _) (lower_atMost c k))) (h _)))))

/-- An upper bound for the form at the rational vectors holds at all real vectors. -/
theorem quadraticForm_atMost_of_rational (pos : PositiveWeights n w) {c : RealNumber}
    (h : ∀ v : Nat → FiniteRatio, AtMost (ofRatio (rationalForm n w m v)) (ring.mul c
      (ofRatio (weightedDot rationalRing n w v v)))) (v : Nat → RealNumber) :
    AtMost (quadraticForm n w m v) (ring.mul c (squaredNorm n w v)) :=
  have near := approximates_forms n w m v
  atMost_iff_sub.mpr (atMost_zero_of_approximates
    (approximates_add (x := ring.mul c (squaredNorm n w v)) (y := ring.neg (quadraticForm n w m v))
      (approximates_mul (approximates_upper c) near.right) (approximates_neg near.left))
    (fun k => FiniteRatio.sub_nonneg_iff.mpr (atMost_ofRatio_iff.mp (atMost_trans (h _)
      (atMost_congr (ringLaws.refl _) (ringLaws.symm (ofRatio_isHom.map_mul _ _))
        (atMost_mul_right (atMost_zero_ratio pos _) (atMost_upper c k)))))))

/-- Every eigenvalue is equal to the number of a member of an orthogonal basis of eigenvectors. -/
theorem IsEigenbasis.exists_member {L : List (Prod RealNumber (ScaledVector RealNumber))}
    (h : IsEigenbasis n w m L) {x : RealNumber} (hx : IsEigenvalue n m x.val) :
    Exists fun b : Prod RealNumber (ScaledVector RealNumber) =>
      And (List.Mem b L) (Equal x b.fst) :=
  (RatioPolynomial.exists_mem_repeatedRoots (charpoly_ne_zero n m) hx).elim (fun y hy =>
    (List.mem_map.mp (Eq.subst (motive := List.Mem y) h.values.symm hy.left)).elim (fun b hb =>
      ⟨b, hb.left, Eq.subst (motive := fun y : RealNumber => Equal x y) hb.right.symm hy.right⟩))

include pos sym

private theorem term_nonneg {b : Prod RealNumber (ScaledVector RealNumber)}
    (hb : List.Mem b (eigenbasis n w m)) (v : Nat → RealNumber) :
    AtMost ring.zero (ring.mul b.snd.scale
      (ring.mul (weightedDot ring n (realWeights w) b.snd.vector v)
        (weightedDot ring n (realWeights w) b.snd.vector v))) :=
  atMost_zero_mul (atMost_of_precedes
    ((isEigenbasis_eigenbasis pos sym).precedes_self pos hb).right) (atMost_zero_square _)

/-- If `c` is at most every eigenvalue, then `c ⟨v, v⟩` is at most `⟨v, m v⟩` for every real vector
`v`. -/
theorem atMost_quadraticForm {c : RealNumber}
    (h : ∀ x : RealNumber, IsEigenvalue n m x.val → AtMost c x) (v : Nat → RealNumber) :
    AtMost (ring.mul c (squaredNorm n w v)) (quadraticForm n w m v) :=
  have basis := isEigenbasis_eigenbasis pos sym
  atMost_congr (ringLaws.trans (CoeffList.sumOver_mul_left ringLaws _ c _)
      (ringLaws.mul_congr (ringLaws.refl c) (ringLaws.symm (basis.weightedDot_eq v v))))
    (ringLaws.symm (basis.weightedDot_apply_eq sym v))
    (atMost_sumOver (fun b hb => atMost_mul_right (term_nonneg pos sym hb v)
      (h b.fst (basis.isEigenvalue hb))))

/-- If every eigenvalue is at most `c`, then `⟨v, m v⟩` is at most `c ⟨v, v⟩` for every real vector
`v`. -/
theorem quadraticForm_atMost {c : RealNumber}
    (h : ∀ x : RealNumber, IsEigenvalue n m x.val → AtMost x c) (v : Nat → RealNumber) :
    AtMost (quadraticForm n w m v) (ring.mul c (squaredNorm n w v)) :=
  have basis := isEigenbasis_eigenbasis pos sym
  atMost_congr (ringLaws.symm (basis.weightedDot_apply_eq sym v))
    (ringLaws.trans (CoeffList.sumOver_mul_left ringLaws _ c _)
      (ringLaws.mul_congr (ringLaws.refl c) (ringLaws.symm (basis.weightedDot_eq v v))))
    (atMost_sumOver (fun b hb => atMost_mul_right (term_nonneg pos sym hb v)
      (h b.fst (basis.isEigenvalue hb))))

/-- **Lower bounds for the eigenvalues.** For a real number `c` the following three statements are
equivalent: `c` is at most every eigenvalue, `c ⟨v, v⟩` is at most `⟨v, m v⟩` for every real vector
`v`, and the same for every rational vector `v`. -/
theorem atMost_eigenvalues_iff (c : RealNumber) :
    And (Iff (∀ x : RealNumber, IsEigenvalue n m x.val → AtMost c x)
        (∀ v : Nat → RealNumber, AtMost (ring.mul c (squaredNorm n w v)) (quadraticForm n w m v)))
      (Iff (∀ x : RealNumber, IsEigenvalue n m x.val → AtMost c x)
        (∀ v : Nat → FiniteRatio, AtMost (ring.mul c (ofRatio (weightedDot rationalRing n w v v)))
          (ofRatio (rationalForm n w m v)))) :=
  have basis := isEigenbasis_eigenbasis pos sym
  have back : (∀ v : Nat → RealNumber,
      AtMost (ring.mul c (squaredNorm n w v)) (quadraticForm n w m v)) →
        ∀ x : RealNumber, IsEigenvalue n m x.val → AtMost c x := fun h _ hx =>
    (basis.exists_member hx).elim (fun b hb =>
      let N := squaredNorm n w b.snd.vector
      have unit : Equal (ring.mul b.snd.scale N) ring.one := basis.scale_mul_self hb.left
      have cancel : ∀ y : RealNumber, Equal (ring.mul b.snd.scale (ring.mul y N)) y := fun y =>
        ringLaws.trans (prove ring ringLaws (.cons b.snd.scale (.cons y (.cons N (.nil ring))))
            (e0.mul (e1.mul e2)) (e1.mul (e0.mul e2)) rfl)
          (ringLaws.trans (ringLaws.mul_congr (ringLaws.refl y) unit) (ringLaws.mul_one y))
      atMost_congr (cancel c) (ringLaws.trans (cancel b.fst) (ringLaws.symm hb.right))
        (atMost_mul_left (atMost_of_precedes (basis.precedes_self pos hb.left).right)
          (atMost_congr (ringLaws.refl _) (quadraticForm_of_scales w (basis.scales b hb.left))
            (h b.snd.vector))))
  have rational : (∀ v : Nat → RealNumber,
      AtMost (ring.mul c (squaredNorm n w v)) (quadraticForm n w m v)) →
        ∀ v : Nat → FiniteRatio, AtMost (ring.mul c (ofRatio (weightedDot rationalRing n w v v)))
          (ofRatio (rationalForm n w m v)) := fun h v =>
    atMost_congr (ringLaws.mul_congr (ringLaws.refl c) (squaredNorm_ofRatio n w v))
      (quadraticForm_ofRatio n w m v) (h (fun i => ofRatio (v i)))
  ⟨⟨atMost_quadraticForm pos sym, back⟩,
    ⟨fun h => rational (atMost_quadraticForm pos sym h),
      fun h => back (atMost_quadraticForm_of_rational pos h)⟩⟩

/-- **Upper bounds for the eigenvalues.** For a real number `c` the following three statements are
equivalent: every eigenvalue is at most `c`, `⟨v, m v⟩` is at most `c ⟨v, v⟩` for every real vector
`v`, and the same for every rational vector `v`. -/
theorem eigenvalues_atMost_iff (c : RealNumber) :
    And (Iff (∀ x : RealNumber, IsEigenvalue n m x.val → AtMost x c)
        (∀ v : Nat → RealNumber, AtMost (quadraticForm n w m v) (ring.mul c (squaredNorm n w v))))
      (Iff (∀ x : RealNumber, IsEigenvalue n m x.val → AtMost x c)
        (∀ v : Nat → FiniteRatio, AtMost (ofRatio (rationalForm n w m v))
          (ring.mul c (ofRatio (weightedDot rationalRing n w v v))))) :=
  have basis := isEigenbasis_eigenbasis pos sym
  have back : (∀ v : Nat → RealNumber,
      AtMost (quadraticForm n w m v) (ring.mul c (squaredNorm n w v))) →
        ∀ x : RealNumber, IsEigenvalue n m x.val → AtMost x c := fun h _ hx =>
    (basis.exists_member hx).elim (fun b hb =>
      let N := squaredNorm n w b.snd.vector
      have unit : Equal (ring.mul b.snd.scale N) ring.one := basis.scale_mul_self hb.left
      have cancel : ∀ y : RealNumber, Equal (ring.mul b.snd.scale (ring.mul y N)) y := fun y =>
        ringLaws.trans (prove ring ringLaws (.cons b.snd.scale (.cons y (.cons N (.nil ring))))
            (e0.mul (e1.mul e2)) (e1.mul (e0.mul e2)) rfl)
          (ringLaws.trans (ringLaws.mul_congr (ringLaws.refl y) unit) (ringLaws.mul_one y))
      atMost_congr (ringLaws.trans (cancel b.fst) (ringLaws.symm hb.right)) (cancel c)
        (atMost_mul_left (atMost_of_precedes (basis.precedes_self pos hb.left).right)
          (atMost_congr (quadraticForm_of_scales w (basis.scales b hb.left)) (ringLaws.refl _)
            (h b.snd.vector))))
  have rational : (∀ v : Nat → RealNumber,
      AtMost (quadraticForm n w m v) (ring.mul c (squaredNorm n w v))) →
        ∀ v : Nat → FiniteRatio, AtMost (ofRatio (rationalForm n w m v))
          (ring.mul c (ofRatio (weightedDot rationalRing n w v v))) := fun h v =>
    atMost_congr (quadraticForm_ofRatio n w m v)
      (ringLaws.mul_congr (ringLaws.refl c) (squaredNorm_ofRatio n w v))
      (h (fun i => ofRatio (v i)))
  ⟨⟨quadraticForm_atMost pos sym, back⟩,
    ⟨fun h => rational (quadraticForm_atMost pos sym h),
      fun h => back (quadraticForm_atMost_of_rational pos h)⟩⟩

end Bounds

end Omega.RationalMatrix
