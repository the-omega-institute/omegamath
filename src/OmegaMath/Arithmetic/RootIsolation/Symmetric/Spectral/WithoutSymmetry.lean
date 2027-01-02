/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.RootIsolation.SmallEigenvalues
public import OmegaMath.Arithmetic.RootIsolation.Symmetric.Spectral.Decomposition
public import OmegaMath.Arithmetic.RootIsolation.Symmetric.Spectral.SymmetricCase
public import OmegaMath.Data.FiniteRatio.Comparison

/-!
Omega original.

A rational matrix with two different real eigenvalues and without orthogonal eigenvectors. The
matrix with the rows `(1, 3)` and `(0, 2)` has the eigenvalues one and two. The vector `(1, 0)`
belongs to one, the vector `(3, 1)` to two, and no eigenvector for one is orthogonal to an
eigenvector for two.

The bounds for the quadratic form fail, too. At the vector `(1, 1)` the form is six, which is more
than two times two. At the vector `(-3, 2)` it is minus one, although both eigenvalues are positive.
So symmetry cannot be dropped from the theorems on orthogonal eigenvectors, on the bounds for the
quadratic form and on positive definite matrices.
-/

noncomputable section

@[expose] public section

namespace Omega.RationalMatrix

open CoeffList (Same)
open FiniteRatio (Equivalent Lt one zero)
open RatioInterval.Sequence (RealNumber Precedes)
open RatioInterval.Sequence.RealNumber (ring ringLaws Equal precedes_zero_mul
  nonzero_of_precedes_zero_mul precedes_of_precedes_of_atMost atMost_of_equal)
open RatioPolynomial (ratios realValue isRoot_iff_realValue)
open RangeMatrix (apply dot identity ScaledVector IsOrthogonalResolution)
open Determinant (ScalesBy charpoly IsEigenvector rationalMat2Entries)
open Polynomial (prove e0 e1 e2)

/-- The matrix with the rows `(1, 3)` and `(0, 2)`. -/
def slantedMatrix : Nat → Nat → FiniteRatio :=
  rationalMat2Entries ⟨one, (one.add one).add one, zero, one.add one⟩

/-- The vector with the entries `a` and `b`. -/
def pairVector {A : Type} (a b : A) (i : Nat) : A :=
  Nat.casesOn (motive := fun _ => A) i a (fun _ => b)

private theorem below_two {P : Nat → Prop} (h0 : P Nat.zero) (h1 : P Nat.zero.succ) :
    ∀ i, Nat.lt i 2 → P i := fun i =>
  Nat.casesOn (motive := fun i => Nat.lt i 2 → P i) i (fun _ => h0) (fun i =>
    Nat.casesOn (motive := fun i => Nat.lt i.succ 2 → P i.succ) i (fun _ => h1)
      (fun _ l => False.elim
        (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ l)))))

/-- The vector `(1, 0)` is an eigenvector for the eigenvalue one, and the vector `(3, 1)` is one for
the eigenvalue two. -/
theorem isEigenvector_slantedMatrix :
    And (IsEigenvector rationalRing 2 slantedMatrix one (pairVector one zero))
      (IsEigenvector rationalRing 2 slantedMatrix (one.add one)
        (pairVector ((one.add one).add one) one)) :=
  ⟨⟨⟨Nat.zero, Nat.zero_lt_succ _, rationalFieldLaws.one_ne_zero⟩, below_two rfl rfl⟩,
    ⟨⟨Nat.zero.succ, Nat.lt_succ_self _, rationalFieldLaws.one_ne_zero⟩, below_two rfl rfl⟩⟩

/-- The eigenvalues of the matrix are the numbers one and two. -/
theorem isEigenvalue_slantedMatrix_iff (x : RealNumber) :
    Iff (IsEigenvalue 2 slantedMatrix x.val)
      (Or (Equal x ring.one) (Equal x (ring.add ring.one ring.one))) :=
  let T := ring.add ring.one ring.one
  have hc := charpoly_ne_zero 2 slantedMatrix
  have h1 : IsEigenvalue 2 slantedMatrix ring.one.val :=
    (isEigenvalue_const_iff 2 slantedMatrix one).mpr ⟨_, isEigenvector_slantedMatrix.left⟩
  have same : Same ratios (charpoly rationalRing 2 slantedMatrix)
      (.cons (one.add one) (.cons ((one.add one).add one).neg (.cons one .nil))) :=
    RatioPolynomial.polynomialsLaws.trans (Determinant.charpoly_rationalMat2 _) (fun k =>
      Nat.casesOn k rfl (fun k => Nat.casesOn k rfl (fun k => Nat.casesOn k rfl (fun _ => rfl))))
  have value : Equal (realValue (charpoly rationalRing 2 slantedMatrix) x)
      (ring.mul (ring.sub x ring.one) (ring.sub x T)) :=
    ringLaws.trans (CoeffList.aeval_congr RatioPolynomial.ratiosLaws ringLaws.toCommSemiringLaws
        RatioInterval.Sequence.RealNumber.ofRatio_isHom same (ringLaws.refl x))
      (prove ring ringLaws (.cons x (.nil ring))
        ((Polynomial.Expr.one.add .one).add (e0.mul
          (((Polynomial.Expr.one.add .one).add .one).neg.add
            (e0.mul (Polynomial.Expr.one.add (e0.mul .zero))))))
        ((e0.sub .one).mul (e0.sub (Polynomial.Expr.one.add .one))) rfl)
  Iff.intro (fun hx => (RatioPolynomial.IsRoot.eqv_or_unit hc hx h1).elim Or.inl (fun u =>
      u.elim (fun c hc => Or.inr (ringLaws.sub_eq_zero_iff.mp
        (ringLaws.trans (ringLaws.symm (ringLaws.one_mul _))
          (ringLaws.trans (ringLaws.mul_congr hc (ringLaws.refl (ring.sub x T)))
            (ringLaws.trans (prove ring ringLaws
                (.cons (ring.sub x ring.one) (.cons c (.cons (ring.sub x T) (.nil ring))))
                ((e0.mul e1).mul e2) (e1.mul (e0.mul e2)) rfl)
              (ringLaws.toCommSemiringLaws.mul_of_right_zero c (ringLaws.trans
                (ringLaws.symm value) ((isRoot_iff_realValue _ x).mp hx))))))))))
    (fun h => (isRoot_iff_realValue _ x).mpr (ringLaws.trans value (h.elim
      (fun e => ringLaws.toCommSemiringLaws.mul_of_left_zero (ringLaws.sub_eq_zero_iff.mpr e) _)
      (fun e => ringLaws.toCommSemiringLaws.mul_of_right_zero _
        (ringLaws.sub_eq_zero_iff.mpr e)))))

/-- The vectors that the matrix multiplies by one are the multiples of `(1, 0)`. -/
theorem scalesBy_one_slantedMatrix (u : Nat → RealNumber) :
    Iff (ScalesBy ring 2 (realMatrix slantedMatrix) ring.one u)
      (Equal (u Nat.zero.succ) ring.zero) :=
  let a := u Nat.zero
  let b := u Nat.zero.succ
  let M := realMatrix slantedMatrix
  let s := Polynomial.Expr.one.add .one
  have row0 : Equal (apply ring 2 M u Nat.zero)
      (ring.add a (ring.mul (ring.add (ring.add ring.one ring.one) ring.one) b)) :=
    prove ring ringLaws (.cons a (.cons b (.nil ring)))
      ((Polynomial.Expr.zero.add (Polynomial.Expr.one.mul e0)).add ((s.add .one).mul e1))
      (e0.add ((s.add .one).mul e1)) rfl
  have row1 : Equal (apply ring 2 M u Nat.zero.succ) (ring.mul (ring.add ring.one ring.one) b) :=
    prove ring ringLaws (.cons a (.cons b (.nil ring)))
      ((Polynomial.Expr.zero.add (Polynomial.Expr.zero.mul e0)).add (s.mul e1)) (s.mul e1) rfl
  have zero : Equal b ring.zero → ∀ c, Equal (ring.mul c b) ring.zero := fun h c =>
    ringLaws.toCommSemiringLaws.mul_of_right_zero c h
  Iff.intro
    (fun h =>
      have e : Equal (ring.mul (ring.add ring.one ring.one) b) (ring.mul ring.one b) :=
        ringLaws.trans (ringLaws.symm row1) (h Nat.zero.succ (Nat.lt_succ_self _))
      ringLaws.trans (prove ring ringLaws (.cons b (.nil ring)) e0
          ((s.mul e0).sub (Polynomial.Expr.one.mul e0)) rfl) (ringLaws.sub_eq_zero_iff.mpr e))
    (fun h => below_two
      (ringLaws.trans row0 (ringLaws.trans (ringLaws.add_congr (ringLaws.refl a) (zero h _))
        (ringLaws.trans (ringLaws.add_zero a) (ringLaws.symm (ringLaws.one_mul a)))))
      (ringLaws.trans row1 (ringLaws.trans (zero h _) (ringLaws.symm (zero h ring.one)))))

/-- The vectors that the matrix multiplies by two are the multiples of `(3, 1)`. -/
theorem scalesBy_two_slantedMatrix (v : Nat → RealNumber) :
    Iff (ScalesBy ring 2 (realMatrix slantedMatrix) (ring.add ring.one ring.one) v)
      (Equal (v Nat.zero)
        (ring.mul (ring.add (ring.add ring.one ring.one) ring.one) (v Nat.zero.succ))) :=
  let c := v Nat.zero
  let d := v Nat.zero.succ
  let M := realMatrix slantedMatrix
  let s := Polynomial.Expr.one.add .one
  let S := ring.add ring.one ring.one
  let T := ring.add S ring.one
  have row0 : Equal (apply ring 2 M v Nat.zero) (ring.add c (ring.mul T d)) :=
    prove ring ringLaws (.cons c (.cons d (.nil ring)))
      ((Polynomial.Expr.zero.add (Polynomial.Expr.one.mul e0)).add ((s.add .one).mul e1))
      (e0.add ((s.add .one).mul e1)) rfl
  have row1 : Equal (apply ring 2 M v Nat.zero.succ) (ring.mul S d) :=
    prove ring ringLaws (.cons c (.cons d (.nil ring)))
      ((Polynomial.Expr.zero.add (Polynomial.Expr.zero.mul e0)).add (s.mul e1)) (s.mul e1) rfl
  have double : Equal (ring.mul S c) (ring.add c c) :=
    prove ring ringLaws (.cons c (.nil ring)) (s.mul e0) (e0.add e0) rfl
  Iff.intro
    (fun h =>
      have e : Equal (ring.add c (ring.mul T d)) (ring.add c c) :=
        ringLaws.trans (ringLaws.symm row0)
          (ringLaws.trans (h Nat.zero (Nat.zero_lt_succ _)) double)
      ringLaws.symm (ringLaws.sub_eq_zero_iff.mp (ringLaws.trans
        (prove ring ringLaws (.cons c (.cons (ring.mul T d) (.nil ring)))
          (e1.sub e0) ((e0.add e1).sub (e0.add e0)) rfl) (ringLaws.sub_eq_zero_iff.mpr e))))
    (fun h => below_two
      (ringLaws.trans row0 (ringLaws.trans (ringLaws.add_congr (ringLaws.refl c)
        (ringLaws.symm h)) (ringLaws.symm double))) row1)

private theorem dots {u v : Nat → RealNumber} {T : RealNumber}
    (hb : Equal (u Nat.zero.succ) ring.zero)
    (hc : Equal (v Nat.zero) (ring.mul T (v Nat.zero.succ))) :
    And (Equal (dot ring 2 u v) (ring.mul T (ring.mul (u Nat.zero) (v Nat.zero.succ))))
      (And (Equal (dot ring 2 u u) (ring.mul (u Nat.zero) (u Nat.zero)))
        (Equal (dot ring 2 v v) (ring.mul (ring.add (ring.mul T T) ring.one)
          (ring.mul (v Nat.zero.succ) (v Nat.zero.succ))))) :=
  let a := u Nat.zero
  let d := v Nat.zero.succ
  ⟨ringLaws.trans (ringLaws.add_congr (ringLaws.add_congr (ringLaws.refl ring.zero)
        (ringLaws.mul_congr (ringLaws.refl a) hc)) (ringLaws.mul_congr hb (ringLaws.refl d)))
      (prove ring ringLaws (.cons a (.cons d (.cons T (.nil ring))))
        ((Polynomial.Expr.zero.add (e0.mul (e2.mul e1))).add (Polynomial.Expr.zero.mul e1))
        (e2.mul (e0.mul e1)) rfl),
    ringLaws.trans (ringLaws.add_congr (ringLaws.refl (ring.add ring.zero (ring.mul a a)))
        (ringLaws.mul_congr hb hb))
      (prove ring ringLaws (.cons a (.nil ring))
        ((Polynomial.Expr.zero.add (e0.mul e0)).add (Polynomial.Expr.zero.mul .zero))
        (e0.mul e0) rfl),
    ringLaws.trans (ringLaws.add_congr (ringLaws.add_congr (ringLaws.refl ring.zero)
        (ringLaws.mul_congr hc hc)) (ringLaws.refl (ring.mul d d)))
      (prove ring ringLaws (.cons d (.cons T (.nil ring)))
        ((Polynomial.Expr.zero.add ((e1.mul e0).mul (e1.mul e0))).add (e0.mul e0))
        (((e1.mul e1).add .one).mul (e0.mul e0)) rfl)⟩

/-- **The angle between the eigenvectors.** If the matrix multiplies the real vector `u` by one and
the real vector `v` by two, then `10 ⟨u, v⟩ ^ 2 = 9 ⟨u, u⟩ ⟨v, v⟩`. -/
theorem dot_square_slantedMatrix {u v : Nat → RealNumber}
    (hu : ScalesBy ring 2 (realMatrix slantedMatrix) ring.one u)
    (hv : ScalesBy ring 2 (realMatrix slantedMatrix) (ring.add ring.one ring.one) v) :
    let T := ring.add (ring.add ring.one ring.one) ring.one
    Equal (ring.mul (ring.add (ring.mul T T) ring.one)
        (ring.mul (dot ring 2 u v) (dot ring 2 u v)))
      (ring.mul (ring.mul T T) (ring.mul (dot ring 2 u u) (dot ring 2 v v))) :=
  let T := ring.add (ring.add ring.one ring.one) ring.one
  let a := u Nat.zero
  let d := v Nat.zero.succ
  have h := dots ((scalesBy_one_slantedMatrix u).mp hu) ((scalesBy_two_slantedMatrix v).mp hv)
  ringLaws.trans (ringLaws.mul_congr (ringLaws.refl (ring.add (ring.mul T T) ring.one))
      (ringLaws.mul_congr h.left h.left))
    (ringLaws.trans (prove ring ringLaws (.cons a (.cons d (.cons T (.nil ring))))
        (((e2.mul e2).add .one).mul ((e2.mul (e0.mul e1)).mul (e2.mul (e0.mul e1))))
        ((e2.mul e2).mul ((e0.mul e0).mul (((e2.mul e2).add .one).mul (e1.mul e1)))) rfl)
      (ringLaws.mul_congr (ringLaws.refl (ring.mul T T))
        (ringLaws.symm (ringLaws.mul_congr h.right.left h.right.right))))

private theorem lt_of_ble {a b : FiniteRatio} (h : Eq (FiniteRatio.ble b a) Bool.false) :
    Lt a b :=
  FiniteRatio.lt_iff_not_le.mpr (fun l =>
    Bool.ne_true_of_eq_false h (FiniteRatio.ble_iff.mpr l))

private theorem three_pos : Lt zero ((one.add one).add one) := lt_of_ble rfl

/-- **Eigenvectors that are not orthogonal.** If the matrix multiplies the real vector `u` by one
and the real vector `v` by two, and if each of them has an entry that is smaller or greater than
zero, then the inner product of `u` and `v` is smaller or greater than zero. -/
theorem not_orthogonal_slantedMatrix {u v : Nat → RealNumber}
    (hu : ScalesBy ring 2 (realMatrix slantedMatrix) ring.one u)
    (hv : ScalesBy ring 2 (realMatrix slantedMatrix) (ring.add ring.one ring.one) v)
    (nu : HasNonzeroEntry 2 u) (nv : HasNonzeroEntry 2 v) :
    Or (Precedes (dot ring 2 u v).val ring.zero.val)
      (Precedes ring.zero.val (dot ring 2 u v).val) :=
  let T := ring.add (ring.add ring.one ring.one) ring.one
  have positive : ∀ {z : Nat → RealNumber}, HasNonzeroEntry 2 z →
      Precedes ring.zero.val (dot ring 2 z z).val := fun {z} h =>
    precedes_of_precedes_of_atMost
      ((precedes_weightedDot_self_iff (positiveWeights_one 2) z).mpr h)
      (atMost_of_equal (weightedDot_unitWeights 2 z z))
  have three : Precedes ring.zero.val T.val := ⟨Nat.zero, three_pos⟩
  have whole : Precedes ring.zero.val (ring.mul (ring.mul (ring.add (ring.mul T T) ring.one)
      (dot ring 2 u v)) (dot ring 2 u v)).val :=
    precedes_of_precedes_of_atMost
      (precedes_zero_mul (precedes_zero_mul three three)
        (precedes_zero_mul (positive nu) (positive nv)))
      (atMost_of_equal (ringLaws.trans (ringLaws.symm (dot_square_slantedMatrix hu hv))
        (ringLaws.symm (ringLaws.mul_assoc _ _ _))))
  nonzero_of_precedes_zero_mul whole

/-- For no positive weights does the matrix have an orthogonal basis of real eigenvectors, in
whatever order the vectors are listed. -/
theorem not_exists_eigenbasis_slantedMatrix {w : Nat → FiniteRatio} (pos : PositiveWeights 2 w) :
    Not (Exists fun L : List (Prod RealNumber (ScaledVector RealNumber)) =>
      And (∀ b : Prod RealNumber (ScaledVector RealNumber), List.Mem b L →
          ScalesBy ring 2 (realMatrix slantedMatrix) b.fst b.snd.vector)
        (IsOrthogonalResolution ring 2 (realWeights w) (identity ring)
          (List.map Prod.snd L))) := fun h =>
  have sym := (symmetricFor_iff_exists_eigenbasis pos slantedMatrix).mpr h
  have zero : Equivalent ((w Nat.zero).mul ((one.add one).add one)) zero :=
    rationalRingLaws.trans (sym Nat.zero Nat.zero.succ (Nat.zero_lt_succ _) (Nat.lt_succ_self _))
      (rationalRingLaws.mul_zero (w Nat.zero.succ))
  FiniteRatio.ne_zero_of_pos (FiniteRatio.mul_pos (pos Nat.zero (Nat.zero_lt_succ _)) three_pos)
    zero

/-- **The bounds fail without symmetry.** Both eigenvalues are positive and at most two. But at the
vector `(1, 1)` the form is greater than two times the inner product of the vector with itself, and
at the vector `(-3, 2)` the form is negative. -/
theorem bounds_slantedMatrix :
    And (Lt ((one.add one).mul (dot rationalRing 2 (pairVector one one) (pairVector one one)))
        (dot rationalRing 2 (pairVector one one)
          (apply rationalRing 2 slantedMatrix (pairVector one one))))
      (Lt (dot rationalRing 2 (pairVector ((one.add one).add one).neg (one.add one))
        (apply rationalRing 2 slantedMatrix (pairVector ((one.add one).add one).neg (one.add one))))
        zero) :=
  ⟨lt_of_ble rfl, lt_of_ble rfl⟩

end Omega.RationalMatrix
