/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Matrix.LinearQuotient
public import OmegaMath.Algebra.Matrix.WeightedProduct
public import OmegaMath.Arithmetic.RootIsolation.Symmetric.Spectral.DistinctRoots
import OmegaInit.Data.List.Pairwise

/-!
Omega original.

The projections to the eigenspaces of a rational matrix. Let `q` be the product of the different
irreducible factors of the characteristic polynomial, and let `u q' = 1` modulo `q`. The entries of
the matrix `u (X) (q (X) 1 - q (m)) / (X 1 - m)` are rational polynomials. Their values at an
eigenvalue `x` form the matrix `E x`. It is the value at the matrix of a polynomial that is one at
`x` and zero at the other eigenvalues.

For a simply split matrix, in particular for a symmetric one, `E x E x = E x`, the product of two
different matrices `E x` and `E y` is zero, and for every real polynomial `f` the sum of the
matrices `f (x) E x` is `f (m)`. For `f = 1` this is a decomposition of the identity matrix, for
`f = X` one of the matrix itself.
-/

noncomputable section

@[expose] public section

namespace Omega.RationalMatrix

open CoeffList (eval smul linearQuotient sumOver sumOver_congr X)
open RatioInterval.Sequence (RealNumber)
open RatioInterval.Sequence.RealNumber (ofRatio ring ringLaws ofRatio_isHom Equal one_ne_zero)
open RatioPolynomial (ratiosLaws polynomials polynomialsLaws toReal realValue realPolynomials
  realPolynomialsLaws separablePart separation derivative isRoot_iff_realValue)
open RangeMatrix (matrixValue quotientMatrix SymmetricFor identity product apply)
open Determinant (charpoly ScalesBy)

/-! ### Definition -/

/-- The rational polynomials whose values at an eigenvalue `x` are the entries of the projection to
the vectors that the matrix multiplies by `x`. -/
def projectorPolynomial (n : Nat) (m : Nat → Nat → FiniteRatio) (i j : Nat) : List FiniteRatio :=
  polynomials.mul (separation (charpoly rationalRing n m) (charpoly_ne_zero n m)).right
    (quotientMatrix rationalRing n m (separablePart (charpoly rationalRing n m)) i j)

/-- The projection to the vectors that the matrix `m` multiplies by the eigenvalue `x`. The
formula gives a matrix for every real number `x`, but it is meant for eigenvalues only. -/
def projector (n : Nat) (m : Nat → Nat → FiniteRatio) (x : RealNumber) (i j : Nat) : RealNumber :=
  realValue (projectorPolynomial n m i j) x

/-- A real polynomial that is one at the eigenvalue `x` and zero at the other eigenvalues. -/
def interpolant (n : Nat) (m : Nat → Nat → FiniteRatio) (x : RealNumber) : List RealNumber :=
  smul ring.toCommSemiringOps
    (realValue (separation (charpoly rationalRing n m) (charpoly_ne_zero n m)).right x)
    (linearQuotient ring x (toReal (separablePart (charpoly rationalRing n m))))

/-- The value of a rational polynomial depends only on the real number. -/
theorem realValue_congr (p : List FiniteRatio) {x y : RealNumber} (e : Equal x y) :
    Equal (realValue p x) (realValue p y) :=
  CoeffList.aeval_congr ratiosLaws ringLaws.toCommSemiringLaws ofRatio_isHom
    (polynomialsLaws.refl p) e

/-- Equal real numbers have equal projections. -/
theorem projector_congr (n : Nat) (m : Nat → Nat → FiniteRatio) {x y : RealNumber}
    (e : Equal x y) (i j : Nat) : Equal (projector n m x i j) (projector n m y i j) :=
  realValue_congr _ e

/-- The projection is the value of the interpolating polynomial at the matrix. -/
theorem projector_eq (n : Nat) (m : Nat → Nat → FiniteRatio) (x : RealNumber) (i j : Nat) :
    Equal (projector n m x i j) (matrixValue ring n (realMatrix m) (interpolant n m x) i j) :=
  let c := charpoly rationalRing n m
  let u := (separation c (charpoly_ne_zero n m)).right
  have hom := CoeffList.aeval_isRingHom rationalRingLaws ringLaws ofRatio_isHom x
  ringLaws.trans (hom.map_mul u (quotientMatrix rationalRing n m (separablePart c) i j))
    (ringLaws.trans (ringLaws.mul_congr (ringLaws.refl _) (RangeMatrix.aeval_quotientMatrix
        rationalRingLaws ringLaws ofRatio_isHom n m (separablePart c) x i j))
      (ringLaws.symm (RangeMatrix.matrixValue_smul ringLaws n (realMatrix m) (realValue u x)
        (linearQuotient ring x (toReal (separablePart c))) i j)))

/-! ### The values of the interpolating polynomial -/

section Values

variable {n : Nat} {m : Nat → Nat → FiniteRatio} {x y : RealNumber}

private theorem eval_separablePart (hx : IsEigenvalue n m x.val) :
    Equal (eval ring.toCommSemiringOps (toReal (separablePart (charpoly rationalRing n m))) x)
      ring.zero :=
  ringLaws.trans (ringLaws.toCommSemiringLaws.of_eq (CoeffList.eval_map ofRatio _ x))
    ((isRoot_iff_realValue _ x).mp
      ((RatioPolynomial.isRoot_separablePart_iff (charpoly_ne_zero n m) x.val).mpr hx))

/-- The interpolating polynomial is one at its eigenvalue. -/
theorem eval_interpolant_self (hx : IsEigenvalue n m x.val) :
    Equal (eval ring.toCommSemiringOps (interpolant n m x) x) ring.one :=
  let R := ring.toCommSemiringOps
  let l := ringLaws.toCommSemiringLaws
  let c := charpoly rationalRing n m
  let s := separation c (charpoly_ne_zero n m)
  let q := separablePart c
  have hom := CoeffList.aeval_isRingHom rationalRingLaws ringLaws ofRatio_isHom x
  have slope : Equal (eval R (linearQuotient ring x (toReal q)) x)
      (realValue (derivative q) x) :=
    ringLaws.trans (CoeffList.eval_linearQuotient_self ringLaws x (toReal q))
      (ringLaws.trans (CoeffList.aeval_congr l l (R.isHom_id l)
          (CoeffList.hasse_map l ofRatio_isHom ratiosLaws Nat.one q) (ringLaws.refl x))
        (l.of_eq (CoeffList.eval_map ofRatio (derivative q) x)))
  have zero : Equal (realValue q x) ring.zero := (isRoot_iff_realValue q x).mp
    ((RatioPolynomial.isRoot_separablePart_iff (charpoly_ne_zero n m) x.val).mpr hx)
  have whole : Equal (ring.add (ring.mul (realValue s.left x) (realValue q x))
      (ring.mul (realValue s.right x) (realValue (derivative q) x))) ring.one :=
    ringLaws.trans (ringLaws.symm (ringLaws.trans
        (hom.map_add (polynomials.mul s.left q) (polynomials.mul s.right (derivative q)))
        (ringLaws.add_congr (hom.map_mul s.left q) (hom.map_mul s.right (derivative q)))))
      (ringLaws.trans (hom.congr s.identity) hom.map_one)
  ringLaws.trans (CoeffList.aeval_smul l (R.isHom_id l) (realValue s.right x)
      (linearQuotient ring x (toReal q)) x)
    (ringLaws.trans (ringLaws.mul_congr (ringLaws.refl _) slope)
      (ringLaws.trans (ringLaws.symm (ringLaws.zero_add _))
        (ringLaws.trans (ringLaws.add_congr (ringLaws.symm (l.mul_of_right_zero _ zero))
          (ringLaws.refl _)) whole)))

/-- The interpolating polynomial is zero at every eigenvalue whose difference to its own eigenvalue
is invertible. -/
theorem eval_interpolant_other (hx : IsEigenvalue n m x.val) (hy : IsEigenvalue n m y.val)
    (unit : ring.Divides (ring.sub y x) ring.one) :
    Equal (eval ring.toCommSemiringOps (interpolant n m x) y) ring.zero :=
  let R := ring.toCommSemiringOps
  let l := ringLaws.toCommSemiringLaws
  ringLaws.trans (CoeffList.aeval_smul l (R.isHom_id l) _ _ y)
    (l.mul_of_right_zero _ (CoeffList.eval_linearQuotient_eq_zero ringLaws unit
      (ringLaws.trans (eval_separablePart hy) (ringLaws.symm (eval_separablePart hx)))))

/-- At an eigenvalue the interpolating polynomial is one or zero: one if the eigenvalue is equal to
its own, and zero otherwise. -/
theorem eval_interpolant (hx : IsEigenvalue n m x.val) (hy : IsEigenvalue n m y.val) :
    Or (And (Equal y x) (Equal (eval ring.toCommSemiringOps (interpolant n m x) y) ring.one))
      (And (Not (Equal y x))
        (Equal (eval ring.toCommSemiringOps (interpolant n m x) y) ring.zero)) :=
  let l := ringLaws.toCommSemiringLaws
  (RatioPolynomial.IsRoot.eqv_or_unit (charpoly_ne_zero n m) hy hx).elim
    (fun e => Or.inl ⟨e, ringLaws.trans (CoeffList.aeval_congr l l
      (ring.toCommSemiringOps.isHom_id l) (realPolynomialsLaws.refl _) e)
      (eval_interpolant_self hx)⟩)
    (fun u => Or.inr ⟨fun e => u.elim (fun c hc =>
      one_ne_zero (ringLaws.trans hc
        (l.mul_of_left_zero (ringLaws.sub_eq_zero_iff.mpr e) c))),
      eval_interpolant_other hx hy u⟩)

end Values

/-! ### Symmetry -/

/-- For every real number `x` the matrix `E x` is symmetric for the same weights as the matrix. -/
theorem symmetricFor_projector {n : Nat} {w : Nat → FiniteRatio} {m : Nat → Nat → FiniteRatio}
    (h : SymmetricFor rationalRing n w m) (x : RealNumber) :
    SymmetricFor ring n (fun i => ofRatio (w i)) (projector n m x) := fun i j hi hj =>
  have real : SymmetricFor ring n (fun i => ofRatio (w i)) (realMatrix m) := fun i j hi hj =>
    ringLaws.trans (ringLaws.symm (ofRatio_isHom.map_mul (w i) (m i j)))
      (ringLaws.trans (ofRatio_isHom.congr (h i j hi hj)) (ofRatio_isHom.map_mul (w j) (m j i)))
  ringLaws.trans (ringLaws.mul_congr (ringLaws.refl _) (projector_eq n m x i j))
    (ringLaws.trans (SymmetricFor.matrixValue ringLaws real (interpolant n m x) i j hi hj)
      (ringLaws.mul_congr (ringLaws.refl _) (ringLaws.symm (projector_eq n m x j i))))

/-! ### Vectors that are multiplied by the eigenvalue -/

/-- A real vector that the matrix multiplies by the eigenvalue `x` is kept by the matrix `E x`. -/
theorem projector_apply_of_scales {n : Nat} {m : Nat → Nat → FiniteRatio} {x : RealNumber}
    (hx : IsEigenvalue n m x.val) {v : Nat → RealNumber} (h : ScalesBy ring n (realMatrix m) x v)
    {i : Nat} (hi : Nat.lt i n) : Equal (apply ring n (projector n m x) v i) (v i) :=
  ringLaws.trans (RangeRing.sum_congr ring ringLaws _ _ (fun j =>
      ringLaws.mul_congr (projector_eq n m x i j) (ringLaws.refl (v j))) n)
    (ringLaws.trans (RangeMatrix.scalesBy_matrixValue ringLaws h (interpolant n m x) i hi)
      (ringLaws.trans (ringLaws.mul_congr (eval_interpolant_self hx) (ringLaws.refl (v i)))
        (ringLaws.one_mul (v i))))

/-! ### Simply split matrices -/

section Split

variable {n : Nat} {m : Nat → Nat → FiniteRatio} (split : IsSimplySplit n m)
include split

/-- Two real polynomials that agree at the eigenvalues have the same value at a simply split
matrix. -/
theorem matrixValue_eq_of_agree {p q : List RealNumber}
    (agree : ∀ c : RealNumber, IsEigenvalue n m c.val →
      Equal (eval ring.toCommSemiringOps p c) (eval ring.toCommSemiringOps q c)) {i j : Nat}
    (hi : Nat.lt i n) (hj : Nat.lt j n) :
    Equal (matrixValue ring n (realMatrix m) p i j) (matrixValue ring n (realMatrix m) q i j) :=
  RangeMatrix.matrixValue_eq_of_agree ringLaws
    (RatioPolynomial.unit_distinctRoots (charpoly_ne_zero n m))
    (fun _ _ hi hj => matrixValue_rootProduct_distinctEigenvalues split hi hj)
    (fun c hc => agree c (RatioPolynomial.isRoot_of_mem_distinctRoots _ hc)) hi hj

omit split in
private theorem product_projector (x y : RealNumber) {i : Nat} (hi : Nat.lt i n) (j : Nat) :
    Equal (product ring n (projector n m x) (projector n m y) i j)
      (matrixValue ring n (realMatrix m)
        (realPolynomials.mul (interpolant n m x) (interpolant n m y)) i j) :=
  ringLaws.trans (RangeMatrix.product_congr_of_lt ringLaws n
      (fun k _ => projector_eq n m x i k) (fun k _ => projector_eq n m y k j))
    (ringLaws.symm (RangeMatrix.matrixValue_mul ringLaws n (realMatrix m) _ _ hi j))

/-- **Projections.** For an eigenvalue `x` the product of the matrix `E x` with itself is `E x`. -/
theorem projector_mul_self {x : RealNumber} (hx : IsEigenvalue n m x.val) {i j : Nat}
    (hi : Nat.lt i n) (hj : Nat.lt j n) :
    Equal (product ring n (projector n m x) (projector n m x) i j) (projector n m x i j) :=
  let g := interpolant n m x
  ringLaws.trans (product_projector x x hi j) (ringLaws.trans
    (matrixValue_eq_of_agree split (q := g) (fun c hc =>
      let V := eval ring.toCommSemiringOps g c
      ringLaws.trans ((CoeffList.eval_isRingHom ringLaws c).map_mul g g)
        ((eval_interpolant hx hc).elim
          (fun h => ringLaws.trans (ringLaws.mul_congr h.right (ringLaws.refl V))
            (ringLaws.one_mul V))
          (fun h => ringLaws.trans (ringLaws.toCommSemiringLaws.mul_of_left_zero h.right V)
            (ringLaws.symm h.right)))) hi hj)
    (ringLaws.symm (projector_eq n m x i j)))

/-- **Orthogonal projections.** For two different eigenvalues `x` and `y` the product of the
matrices `E x` and `E y` is zero. -/
theorem projector_mul_eq_zero {x y : RealNumber} (hx : IsEigenvalue n m x.val)
    (hy : IsEigenvalue n m y.val) (ne : Not (Equal x y)) {i j : Nat} (hi : Nat.lt i n)
    (hj : Nat.lt j n) :
    Equal (product ring n (projector n m x) (projector n m y) i j) ring.zero :=
  let g := interpolant n m x
  let h := interpolant n m y
  let l := ringLaws.toCommSemiringLaws
  ringLaws.trans (product_projector x y hi j) (ringLaws.trans
    (matrixValue_eq_of_agree split (q := CoeffList.C ring.zero) (fun c hc =>
      ringLaws.trans ((CoeffList.eval_isRingHom ringLaws c).map_mul g h)
        (ringLaws.trans ((eval_interpolant hx hc).elim
            (fun a => (eval_interpolant hy hc).elim
              (fun b => False.elim (ne (ringLaws.trans (ringLaws.symm a.left) b.left)))
              (fun b => l.mul_of_right_zero _ b.right))
            (fun a => l.mul_of_left_zero a.right _))
          (ringLaws.symm (CoeffList.aeval_C l ring.zero c)))) hi hj)
    (ringLaws.trans (RangeMatrix.matrixValue_C ringLaws n (realMatrix m) ring.zero i j)
      (ringLaws.zero_mul _)))

/-- **Functions of the matrix.** For every real polynomial `f` the value of `f` at the matrix is the
sum of the matrices `f (x) E x` over the different eigenvalues `x`. -/
theorem matrixValue_eq_sum_projector (f : List RealNumber) {i j : Nat} (hi : Nat.lt i n)
    (hj : Nat.lt j n) : Equal (matrixValue ring n (realMatrix m) f i j)
      (sumOver ring (distinctEigenvalues n m)
        (fun x => ring.mul (eval ring.toCommSemiringOps f x) (projector n m x i j))) :=
  have root := fun {x : RealNumber} (h : List.Mem x (distinctEigenvalues n m)) =>
    RatioPolynomial.isRoot_of_mem_distinctRoots (charpoly_ne_zero n m) h
  have unit := RatioPolynomial.unit_distinctRoots (charpoly_ne_zero n m)
  ringLaws.trans (RangeMatrix.matrixValue_eq_sumOver ringLaws unit
      (fun _ _ hi hj => matrixValue_rootProduct_distinctEigenvalues split hi hj)
      (g := interpolant n m) (fun _ hc => eval_interpolant_self (root hc))
      (List.Pairwise.imp_of_mem (fun mx my u =>
        ⟨eval_interpolant_other (root mx) (root my) (CommRingOps.Divides.sub_comm ringLaws u),
          eval_interpolant_other (root my) (root mx) u⟩) unit) f hi hj)
    (sumOver_congr ringLaws (fun x _ => ringLaws.mul_congr (ringLaws.refl _)
      (ringLaws.symm (projector_eq n m x i j))))

/-- The sum of the projections over the different eigenvalues is the identity matrix. -/
theorem sum_projector {i j : Nat} (hi : Nat.lt i n) (hj : Nat.lt j n) :
    Equal (sumOver ring (distinctEigenvalues n m) (fun x => projector n m x i j))
      (identity ring i j) :=
  let l := ringLaws.toCommSemiringLaws
  ringLaws.symm (ringLaws.trans
    (ringLaws.symm (ringLaws.trans
      (RangeMatrix.matrixValue_C ringLaws n (realMatrix m) ring.one i j) (ringLaws.one_mul _)))
    (ringLaws.trans (matrixValue_eq_sum_projector split (CoeffList.C ring.one) hi hj)
      (sumOver_congr ringLaws (fun x _ => ringLaws.trans
        (ringLaws.mul_congr (CoeffList.aeval_C l ring.one x) (ringLaws.refl _))
        (ringLaws.one_mul _)))))

/-- **Decomposition of the matrix.** The matrix is the sum of the projections times their
eigenvalues. -/
theorem realMatrix_eq_sum_projector {i j : Nat} (hi : Nat.lt i n) (hj : Nat.lt j n) :
    Equal (realMatrix m i j) (sumOver ring (distinctEigenvalues n m)
      (fun x => ring.mul x (projector n m x i j))) :=
  let R := ring.toCommSemiringOps
  let l := ringLaws.toCommSemiringLaws
  ringLaws.trans (ringLaws.symm (RangeMatrix.matrixValue_X ringLaws n (realMatrix m) i hj))
    (ringLaws.trans (matrixValue_eq_sum_projector split (X R) hi hj)
      (sumOver_congr ringLaws (fun x _ => ringLaws.mul_congr
        (CoeffList.aeval_X l (R.isHom_id l) x) (ringLaws.refl _))))

/-- The matrix multiplies each column of `E x` by the eigenvalue `x`. -/
theorem product_projector_eq {x : RealNumber} (hx : IsEigenvalue n m x.val) {i j : Nat}
    (hi : Nat.lt i n) (hj : Nat.lt j n) :
    Equal (product ring n (realMatrix m) (projector n m x) i j)
      (ring.mul x (projector n m x i j)) :=
  let R := ring.toCommSemiringOps
  let l := ringLaws.toCommSemiringLaws
  let g := interpolant n m x
  let M := realMatrix m
  ringLaws.trans (RangeMatrix.product_congr_of_lt ringLaws n
      (fun _ hk => ringLaws.symm (RangeMatrix.matrixValue_X ringLaws n M i hk))
      (fun k _ => projector_eq n m x k j))
    (ringLaws.trans (ringLaws.symm (RangeMatrix.matrixValue_mul ringLaws n M (X R) g hi j))
      (ringLaws.trans (matrixValue_eq_of_agree split (q := smul R x g) (fun c hc =>
          ringLaws.trans ((CoeffList.eval_isRingHom ringLaws c).map_mul (X R) g)
            (ringLaws.trans (ringLaws.mul_congr (CoeffList.aeval_X l (R.isHom_id l) c)
                (ringLaws.refl _))
              (ringLaws.trans ((eval_interpolant hx hc).elim
                  (fun h => ringLaws.mul_congr h.left (ringLaws.refl _))
                  (fun h => ringLaws.trans (l.mul_of_right_zero _ h.right)
                    (ringLaws.symm (l.mul_of_right_zero _ h.right))))
                (ringLaws.symm (CoeffList.aeval_smul l (R.isHom_id l) x g c))))) hi hj)
        (ringLaws.trans (RangeMatrix.matrixValue_smul ringLaws n M x g i j)
          (ringLaws.mul_congr (ringLaws.refl x) (ringLaws.symm (projector_eq n m x i j))))))

/-- **Eigenvectors and projections.** For an eigenvalue `x` of a simply split matrix, the matrix
multiplies a real vector by `x` if and only if the matrix `E x` keeps the vector. -/
theorem scalesBy_iff_projector_apply {x : RealNumber} (hx : IsEigenvalue n m x.val)
    (v : Nat → RealNumber) : Iff (ScalesBy ring n (realMatrix m) x v)
      (∀ i, Nat.lt i n → Equal (apply ring n (projector n m x) v i) (v i)) :=
  Iff.intro (fun h _ hi => projector_apply_of_scales hx h hi)
    (fun h i hi =>
      let V : Nat → Nat → RealNumber := fun k _ => v k
      let E := projector n m x
      let M := realMatrix m
      have keep : ∀ k, Nat.lt k n → Equal (v k) (product ring n E V k Nat.zero) := fun k hk =>
        ringLaws.symm (h k hk)
      ringLaws.trans (RangeMatrix.product_congr_of_lt ringLaws n (i := i) (j := Nat.zero)
          (M := M) (M' := M) (N := V) (N' := product ring n E V) (fun _ _ => ringLaws.refl _) keep)
        (ringLaws.trans (ringLaws.symm (RangeMatrix.product_assoc ring ringLaws n M E V i Nat.zero))
          (ringLaws.trans (RangeMatrix.product_congr_of_lt ringLaws n
              (M' := fun i j => ring.mul x (E i j)) (N' := V)
              (fun _ hk => product_projector_eq split hx hi hk) (fun _ _ => ringLaws.refl _))
            (ringLaws.trans (RangeMatrix.smul_product ringLaws n x E V i Nat.zero)
              (ringLaws.mul_congr (ringLaws.refl x) (h i hi))))))

end Split

end Omega.RationalMatrix
