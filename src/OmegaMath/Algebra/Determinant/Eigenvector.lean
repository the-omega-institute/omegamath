/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Determinant.Kernel
public import OmegaMath.Algebra.Determinant.Similarity

/-!
Omega original.

An element `y` of a field with a Boolean test for zero is a root of the characteristic polynomial of
a square matrix if and only if the matrix has an eigenvector for `y`, and elimination computes this
vector. Over every commutative ring, an eigenvector for `y` is annihilated by the value of the
characteristic polynomial at `y`.
-/

noncomputable section

@[expose] public section

namespace Omega.Determinant

open CoeffList (eval Same)

section Ring

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)

/-- The matrix `m` of size `n` multiplies the vector `v` by `y`. -/
def ScalesBy (n : Nat) (m : Nat → Nat → A) (y : A) (v : Nat → A) : Prop :=
  ∀ i, Nat.lt i n → r.eqv (RangeMatrix.dot r n (m i) v) (r.mul y (v i))

/-- The vector `v` has a nonzero entry among the first `n`, and the matrix multiplies it by `y`. -/
structure IsEigenvector (n : Nat) (m : Nat → Nat → A) (y : A) (v : Nat → A) : Prop where
  nonzero : NonzeroBelow r n v
  scales : ScalesBy r n m y v

variable {r} (law : r.Laws)
include law

/-- The matrix `m` multiplies `v` by `y` if and only if the matrix `y 1 - m` sends `v` to zero. -/
theorem scalesBy_iff (n : Nat) (m : Nat → Nat → A) (y : A) (v : Nat → A) :
    Iff (ScalesBy r n m y v) (SendsToZero r n (shifted r y m) v) :=
  have e : ∀ i, Nat.lt i n → r.eqv (RangeMatrix.dot r n (shifted r y m i) v)
      (r.sub (r.mul y (v i)) (RangeMatrix.dot r n (m i) v)) := fun _ hi =>
    shifted_product law n y m (fun k _ => v k) hi Nat.zero
  Iff.intro
    (fun h i hi => law.trans (e i hi) (law.sub_eq_zero_iff.mpr (law.symm (h i hi))))
    (fun h i hi => law.symm (law.sub_eq_zero_iff.mp (law.trans (law.symm (e i hi)) (h i hi))))

/-- Over every commutative ring, if the matrix multiplies `v` by `y`, then the product of the value
of its characteristic polynomial at `y` with each entry of `v` is zero. -/
theorem eval_charpoly_mul (n : Nat) (m : Nat → Nat → A) {y : A} {v : Nat → A}
    (h : ScalesBy r n m y v) {j : Nat} (hj : Nat.lt j n) :
    r.eqv (r.mul (eval r.toCommSemiringOps (charpoly r n m) y) (v j)) r.zero :=
  law.trans (law.mul_congr (eval_charpoly law n m y) (law.refl _))
    (det_mul_of_sendsToZero law n (shifted r y m) ((scalesBy_iff law n m y v).mp h) hj)

end Ring

section Field

variable {A : Type} {relation : A → A → Prop} {f : FieldOps A relation}
variable (t : f.ring.toCommSemiringOps.ZeroTest)

/-- An eigenvector of the matrix `m` for a root `y` of its characteristic polynomial, computed by
elimination in the matrix `y 1 - m`. -/
def eigenvector (n : Nat) (m : Nat → Nat → A) (y : A) : Nat → A :=
  kernelVector f t n (shifted f.ring y m)

variable (law : f.Laws)
include law

/-- The computed vector is an eigenvector for `y` if and only if `y` is a root of the characteristic
polynomial. -/
theorem isEigenvector_eigenvector_iff (n : Nat) (m : Nat → Nat → A) (y : A) :
    Iff (IsEigenvector f.ring n m y (eigenvector t n m y))
      (f.ring.eqv (eval f.ring.toCommSemiringOps (charpoly f.ring n m) y) f.ring.zero) :=
  have e := eval_charpoly law.ring n m y
  have k := det_eq_zero_iff_kernelVector t law n (shifted f.ring y m)
  Iff.intro (fun h => law.ring.trans e (k.mpr h.nonzero))
    (fun h => ⟨k.mp (law.ring.trans (law.ring.symm e) h), (scalesBy_iff law.ring n m y _).mpr
      (kernelVector_sendsToZero t law n (shifted f.ring y m))⟩)

include t in
/-- An element `y` of a field with a Boolean test for zero is a root of the characteristic
polynomial if and only if the matrix has an eigenvector for `y`. -/
theorem eval_charpoly_eq_zero_iff (n : Nat) (m : Nat → Nat → A) (y : A) :
    Iff (f.ring.eqv (eval f.ring.toCommSemiringOps (charpoly f.ring n m) y) f.ring.zero)
      (Exists (IsEigenvector f.ring n m y)) :=
  Iff.intro (fun h => ⟨eigenvector t n m y, (isEigenvector_eigenvector_iff t law n m y).mpr h⟩)
    (fun ⟨_, h⟩ =>
      let ⟨_, hj, ne⟩ := h.nonzero
      law.eq_zero_of_mul ne (law.ring.trans (law.ring.mul_comm _ _)
        (eval_charpoly_mul law.ring n m h.scales hj)))

end Field

end Omega.Determinant
