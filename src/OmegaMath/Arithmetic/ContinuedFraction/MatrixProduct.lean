/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Arithmetic.ContinuedFraction.Convergents
public import OmegaMath.Arithmetic.Euclidean.Coprime
public import OmegaMath.Matrix.Mat2

/-!
Omega original.

Continued fractions with integer coefficients as products of two by two integer matrices.
A pair of successive continuants is stored as the matrix with rows `p(n), p(n-1)` and
`q(n), q(n-1)`.
-/

noncomputable section

@[expose] public section

namespace Omega.Arithmetic.ContinuedFraction

open Omega

/-- The matrix with rows `a, 1` and `1, 0`. -/
def coefficientMatrix (a : Int) : Mat2 := ⟨a, Int.one, Int.one, Int.zero⟩

/-- The product of the coefficient matrices of a list, from left to right. -/
def matrixProduct (coeffs : List Int) : Mat2 :=
  List.rec (motive := fun _ => Mat2) Mat2.one
    (fun a _ rest => (coefficientMatrix a).mul rest) coeffs

/-- One coefficient sends the pair `p, p'` to `a·p + p', p`, and the same for `q, q'`. -/
def continuantStep (pair : Mat2) (a : Int) : Mat2 :=
  ⟨(a.mul pair.a).add pair.b, pair.a, (a.mul pair.c).add pair.d, pair.c⟩

/-- Apply the coefficients from left to right to a pair of continuants. -/
def runContinuants (coeffs : List Int) : Mat2 → Mat2 :=
  List.rec (motive := fun _ => Mat2 → Mat2) (fun pair => pair)
    (fun a _ rest pair => rest (continuantStep pair a)) coeffs

/-- The last two continuants of an integer coefficient list, started from
`p(-1) = 1, p(-2) = 0` and `q(-1) = 0, q(-2) = 1`. -/
def continuants (coeffs : List Int) : Mat2 := runContinuants coeffs Mat2.one

/-- One step of the continuant recurrence is multiplication by the coefficient matrix. -/
theorem continuantStep_eq_mul (pair : Mat2) (a : Int) :
    Eq (continuantStep pair a) (pair.mul (coefficientMatrix a)) :=
  let next := fun x y : Int =>
    (Eq.map₂ Int.add (Int.mul_comm a x) (Int.mul_one y).symm)
  let shift := fun x y : Int =>
    ((Eq.map₂ Int.add (Int.mul_one x) (Int.mul_zero y)).trans (Int.add_zero x)).symm
  Mat2.ext (next pair.a pair.b) (shift pair.a pair.b) (next pair.c pair.d) (shift pair.c pair.d)

/-- Running the recurrence from any starting pair multiplies that pair by the product of the
coefficient matrices. -/
theorem runContinuants_eq_mul (coeffs : List Int) (pair : Mat2) :
    Eq (runContinuants coeffs pair) (pair.mul (matrixProduct coeffs)) :=
  List.rec (motive := fun coeffs => ∀ pair : Mat2,
      Eq (runContinuants coeffs pair) (pair.mul (matrixProduct coeffs)))
    (fun pair => (Mat2.mul_one pair).symm)
    (fun a rest ih pair => (ih (continuantStep pair a)).trans
      ((congrArg (fun M : Mat2 => M.mul (matrixProduct rest)) (continuantStep_eq_mul pair a)).trans
        (Mat2.mul_assoc pair (coefficientMatrix a) (matrixProduct rest)))) coeffs pair

/-- The last two continuants of an integer coefficient list `a₀, …, aₙ` are the entries of
the product of the matrices with rows `aₖ, 1` and `1, 0`. -/
theorem continuants_eq_matrixProduct (coeffs : List Int) :
    Eq (continuants coeffs) (matrixProduct coeffs) :=
  (runContinuants_eq_mul coeffs Mat2.one).trans (Mat2.one_mul (matrixProduct coeffs))

/-- The product of the first `n` coefficient matrices of a sequence. -/
def prefixProduct (a : Nat → Int) (n : Nat) : Mat2 :=
  Nat.rec (motive := fun _ => Mat2) Mat2.one (fun k M => M.mul (coefficientMatrix (a k))) n

/-- Let `p` and `q` solve `x(n+2) = a(n)·x(n+1) + x(n)` with `p(0) = 0, p(1) = 1` and
`q(0) = 1, q(1) = 0`. Then the product of the first `n` coefficient matrices has rows
`p(n+1), p(n)` and `q(n+1), q(n)`. The usual indices are smaller by two. -/
theorem prefixProduct_eq (a p q : Nat → Int)
    (p0 : Eq (p Nat.zero) Int.zero) (p1 : Eq (p Nat.one) Int.one)
    (q0 : Eq (q Nat.zero) Int.one) (q1 : Eq (q Nat.one) Int.zero)
    (hp : ∀ n : Nat, Eq (p n.succ.succ) (((a n).mul (p n.succ)).add (p n)))
    (hq : ∀ n : Nat, Eq (q n.succ.succ) (((a n).mul (q n.succ)).add (q n))) (n : Nat) :
    Eq (prefixProduct a n) ⟨p n.succ, p n, q n.succ, q n⟩ :=
  Nat.rec (motive := fun n => Eq (prefixProduct a n) ⟨p n.succ, p n, q n.succ, q n⟩)
    (Mat2.ext p1.symm p0.symm q1.symm q0.symm)
    (fun n ih => (continuantStep_eq_mul (prefixProduct a n) (a n)).symm.trans
      ((congrArg (fun M => continuantStep M (a n)) ih).trans
        (Mat2.ext (hp n).symm rfl (hq n).symm rfl))) n

/-! ### Determinants -/

private theorem coefficientMatrix_det (a : Int) : Eq (coefficientMatrix a).det Int.one.neg :=
  (congrArg (fun t : Int => t.sub (Int.one.mul Int.one)) (Int.mul_zero a)).trans
    ((Int.zero_sub (Int.one.mul Int.one)).trans (congrArg Int.neg (Int.mul_one Int.one)))

private theorem neg_one_mul (z : Int) : Eq (Int.one.neg.mul z) z.neg :=
  (Int.neg_mul Int.one z).trans (congrArg Int.neg (Int.one_mul z))

/-- The product of `n` coefficient matrices has determinant `(-1)^n`. -/
theorem matrixProduct_det (coeffs : List Int) :
    Eq (matrixProduct coeffs).det (alternatingSign coeffs.length) :=
  List.rec (motive := fun coeffs =>
      Eq (matrixProduct coeffs).det (alternatingSign coeffs.length)) rfl
    (fun a rest ih => (Mat2.det_mul (coefficientMatrix a) (matrixProduct rest)).trans
      ((Eq.map₂ Int.mul (coefficientMatrix_det a) ih).trans (neg_one_mul _))) coeffs

/-- The Euler–Wallis identity for integer coefficients:
`p(n)·q(n-1) − p(n-1)·q(n) = (-1)^(n+1)` for a list with `n + 1` entries. -/
theorem continuants_det (coeffs : List Int) :
    Eq (continuants coeffs).det (alternatingSign coeffs.length) :=
  (congrArg Mat2.det (continuants_eq_matrixProduct coeffs)).trans (matrixProduct_det coeffs)

private theorem factor_of_dvd_natAbs {d : Nat} {z : Int} (h : Dvd d z.natAbs) :
    Exists (fun k : Int => Eq z ((Int.ofNat d).mul k)) :=
  h.elim (fun k hk =>
    Int.rec (motive := fun z => Eq z.natAbs (d.mul k) →
        Exists (fun k : Int => Eq z ((Int.ofNat d).mul k)))
      (fun _ hn => Exists.intro (Int.ofNat k) (congrArg Int.ofNat hn))
      (fun _ hn => Exists.intro (Int.ofNat k).neg
        ((congrArg (fun m => (Int.ofNat m).neg) hn).trans
          (Int.mul_neg (Int.ofNat d) (Int.ofNat k)).symm)) z hk)

/-- A common divisor of the two entries of the first column divides the determinant. -/
theorem dvd_det_of_dvd_column {d : Nat} (M : Mat2) (ha : Dvd d M.a.natAbs)
    (hc : Dvd d M.c.natAbs) : Dvd d M.det.natAbs :=
  (factor_of_dvd_natAbs ha).elim (fun x hx => (factor_of_dvd_natAbs hc).elim (fun y hy =>
    let D := Int.ofNat d
    have left : Eq (M.a.mul M.d) (D.mul (x.mul M.d)) :=
      (congrArg (fun t : Int => t.mul M.d) hx).trans (Int.mul_assoc D x M.d)
    have right : Eq (M.b.mul M.c) (D.mul (y.mul M.b)) :=
      (Int.mul_comm M.b M.c).trans
        ((congrArg (fun t : Int => t.mul M.b) hy).trans (Int.mul_assoc D y M.b))
    let z := (x.mul M.d).sub (y.mul M.b)
    Exists.intro z.natAbs ((congrArg Int.natAbs ((Eq.map₂ Int.sub left right).trans
      (Int.mul_sub D (x.mul M.d) (y.mul M.b)).symm)).trans (Int.natAbs_mul D z))))

private theorem alternatingSign_natAbs (n : Nat) : Eq (alternatingSign n).natAbs Nat.one :=
  Nat.rec (motive := fun n => Eq (alternatingSign n).natAbs Nat.one) rfl
    (fun n ih => (Int.natAbs_neg (alternatingSign n)).trans ih) n

/-- The numerator and denominator of a convergent with integer coefficients are coprime. -/
theorem continuants_coprime (coeffs : List Int) :
    Eq (gcd (continuants coeffs).a.natAbs (continuants coeffs).c.natAbs) Nat.one :=
  let M := continuants coeffs
  dvd_one (Eq.subst (motive := Dvd (gcd M.a.natAbs M.c.natAbs))
    ((congrArg Int.natAbs (continuants_det coeffs)).trans (alternatingSign_natAbs coeffs.length))
    (dvd_det_of_dvd_column M (gcd_dvd_left _ _) (gcd_dvd_right _ _)))

/-! ### Appended coefficients and sequences -/

/-- The matrix product of two joined lists is the product of their matrix products. -/
theorem matrixProduct_append (coeffs more : List Int) :
    Eq (matrixProduct (coeffs.append more)) ((matrixProduct coeffs).mul (matrixProduct more)) :=
  List.rec (motive := fun coeffs => Eq (matrixProduct (coeffs.append more))
      ((matrixProduct coeffs).mul (matrixProduct more)))
    (Mat2.one_mul (matrixProduct more)).symm
    (fun a rest ih => (congrArg (coefficientMatrix a).mul ih).trans
      (Mat2.mul_assoc (coefficientMatrix a) (matrixProduct rest) (matrixProduct more)).symm) coeffs

/-- One more coefficient at the end multiplies the matrix product on the right by its
coefficient matrix. -/
theorem matrixProduct_append_one (coeffs : List Int) (a : Int) :
    Eq (matrixProduct (coeffs.append (.cons a .nil)))
      ((matrixProduct coeffs).mul (coefficientMatrix a)) :=
  (matrixProduct_append coeffs (.cons a .nil)).trans
    (congrArg (matrixProduct coeffs).mul (Mat2.mul_one (coefficientMatrix a)))

/-- One more coefficient at the end makes one step of the continuant recurrence. -/
theorem continuants_append_one (coeffs : List Int) (a : Int) :
    Eq (continuants (coeffs.append (.cons a .nil))) (continuantStep (continuants coeffs) a) :=
  (continuants_eq_matrixProduct (coeffs.append (.cons a .nil))).trans
    ((matrixProduct_append_one coeffs a).trans
      ((congrArg (fun M : Mat2 => M.mul (coefficientMatrix a))
        (continuants_eq_matrixProduct coeffs)).symm.trans
        (continuantStep_eq_mul (continuants coeffs) a).symm))

/-- The first `n` coefficients of a sequence. -/
def prefixCoefficients (a : Nat → Int) (n : Nat) : List Int :=
  Nat.rec (motive := fun _ => List Int) .nil
    (fun k rest => rest.append (.cons (a k) .nil)) n

/-- The prefix product of a sequence is the matrix product of its first coefficients. -/
theorem prefixProduct_eq_matrixProduct (a : Nat → Int) (n : Nat) :
    Eq (prefixProduct a n) (matrixProduct (prefixCoefficients a n)) :=
  Nat.rec (motive := fun n => Eq (prefixProduct a n) (matrixProduct (prefixCoefficients a n))) rfl
    (fun n ih => (congrArg (fun M : Mat2 => M.mul (coefficientMatrix (a n))) ih).trans
      (matrixProduct_append_one (prefixCoefficients a n) (a n)).symm) n

/-- The product of the first `n` coefficient matrices of a sequence has determinant
`(-1)^n`. -/
theorem prefixProduct_det (a : Nat → Int) (n : Nat) :
    Eq (prefixProduct a n).det (alternatingSign n) :=
  Nat.rec (motive := fun n => Eq (prefixProduct a n).det (alternatingSign n)) rfl
    (fun n ih => (Mat2.det_mul (prefixProduct a n) (coefficientMatrix (a n))).trans
      ((Eq.map₂ Int.mul ih (coefficientMatrix_det (a n))).trans
        ((Int.mul_comm (alternatingSign n) Int.one.neg).trans (neg_one_mul (alternatingSign n))))) n

/-! ### Natural coefficients -/

/-- A pair of natural continuants as an integer matrix, current values in the first column. -/
def ConvergentPair.toMatrix (pair : ConvergentPair) : Mat2 :=
  ⟨Int.ofNat pair.current.numerator, Int.ofNat pair.previous.numerator,
    Int.ofNat pair.current.denominator, Int.ofNat pair.previous.denominator⟩

/-- The natural coefficients of a list, read as integers. -/
def integerCoefficients (coeffs : NatList) : List Int :=
  NatList.rec (motive := fun _ => List Int) .nil
    (fun a _ rest => .cons (Int.ofNat a) rest) coeffs

/-- Reading natural coefficients as integers keeps their number. -/
theorem length_integerCoefficients (coeffs : NatList) :
    Eq (integerCoefficients coeffs).length (coefficientCount coeffs) :=
  NatList.rec (motive := fun coeffs =>
      Eq (integerCoefficients coeffs).length (coefficientCount coeffs)) rfl
    (fun _ _ ih => congrArg Nat.succ ih) coeffs

/-- Appending a natural coefficient and then reading the list as integers appends the same
integer. -/
theorem integerCoefficients_appendCoefficient (coeffs : NatList) (a : Nat) :
    Eq (integerCoefficients (appendCoefficient coeffs a))
      ((integerCoefficients coeffs).append (.cons (Int.ofNat a) .nil)) :=
  NatList.rec (motive := fun coeffs => Eq (integerCoefficients (appendCoefficient coeffs a))
      ((integerCoefficients coeffs).append (.cons (Int.ofNat a) .nil))) rfl
    (fun b _ ih => congrArg (List.cons (Int.ofNat b)) ih) coeffs

/-- For natural coefficients, the last two convergents are the entries of the product of
the coefficient matrices. -/
theorem convergentPair_eq_matrixProduct (coeffs : NatList) :
    Eq (convergentPair coeffs).toMatrix (matrixProduct (integerCoefficients coeffs)) :=
  have run : ∀ pair : ConvergentPair, Eq (ConvergentPair.run coeffs pair).toMatrix
      (runContinuants (integerCoefficients coeffs) pair.toMatrix) :=
    NatList.rec (motive := fun coeffs => ∀ pair : ConvergentPair,
        Eq (ConvergentPair.run coeffs pair).toMatrix
          (runContinuants (integerCoefficients coeffs) pair.toMatrix))
      (fun _ => rfl) (fun a _ ih pair => ih (pair.step a)) coeffs
  (run ConvergentPair.initial).trans (continuants_eq_matrixProduct (integerCoefficients coeffs))

/-- The signed cross product of a pair of continuants is the determinant of its matrix. -/
theorem ConvergentPair.determinant_eq_det (pair : ConvergentPair) :
    Eq pair.determinant pair.toMatrix.det := @Int.subNatNat_eq_coe _ _

/-- Determinants of the matrix product give the Euler–Wallis identity for natural lists. -/
example (coeffs : NatList) :
    Eq (convergentPair coeffs).determinant (alternatingSign (coefficientCount coeffs)) :=
  (convergentPair coeffs).determinant_eq_det.trans
    ((congrArg Mat2.det (convergentPair_eq_matrixProduct coeffs)).trans
      ((matrixProduct_det (integerCoefficients coeffs)).trans
        (congrArg alternatingSign (length_integerCoefficients coeffs))))

end Omega.Arithmetic.ContinuedFraction
