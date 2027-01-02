/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Matrix.Annihilator
public import OmegaMath.Algebra.Matrix.Symmetric
public import OmegaMath.Data.FiniteRatio.Order

/-!
Omega original.

The trace of the square of a rational matrix that is symmetric, or becomes symmetric when its rows
are multiplied by positive weights. It is a sum of squares with positive factors, so it is zero only
for the zero matrix. The same holds for every value of a polynomial at such a matrix. Hence a power
of a polynomial vanishes at the matrix only if the polynomial itself does, and the only nilpotent
matrix of this kind is zero.
-/

noncomputable section

@[expose] public section

namespace Omega.RationalMatrix

open FiniteRatio (Le Lt Equivalent zero one equivalent_refl equivalent_symm equivalent_trans)
open RangeMatrix (trace product matrixValue IsSymmetric SymmetricFor identity)
open CoeffList (polyRing polyRingLaws X)
open Polynomial (Expr Variables prove e0 e1 e2 e3 e4 e5)

/-- The weights with indices below `n` are positive. -/
def PositiveWeights (n : Nat) (w : Nat → FiniteRatio) : Prop := ∀ i, Nat.lt i n → Lt zero (w i)

/-! ### Sums of ratios that are at least zero -/

private theorem square_nonneg (x : FiniteRatio) : Le zero (x.mul x) :=
  (FiniteRatio.le_total zero x).elim (fun h => FiniteRatio.mul_nonneg h h) (fun h =>
    FiniteRatio.le_congr (equivalent_refl zero)
      (prove rationalRing rationalRingLaws (.cons x (.nil rationalRing)) (e0.neg.mul e0.neg)
        (e0.mul e0) rfl)
      (FiniteRatio.mul_nonneg (FiniteRatio.neg_nonneg h) (FiniteRatio.neg_nonneg h)))

/-- A finite sum of ratios that are at least zero is at least zero. -/
theorem sumRange_nonneg {f : Nat → FiniteRatio} (n : Nat)
    (h : ∀ i, Nat.lt i n → Le zero (f i)) : Le zero (sumRange zero FiniteRatio.add f n) :=
  Nat.rec (motive := fun n => (∀ i, Nat.lt i n → Le zero (f i)) →
      Le zero (sumRange zero FiniteRatio.add f n)) (fun _ => FiniteRatio.le_refl _)
    (fun n ih h => FiniteRatio.le_congr (rationalRingLaws.add_zero zero) (equivalent_refl _)
      (FiniteRatio.add_le_add (ih (fun i l => h i (Nat.le.step l))) (h n (Nat.le_refl _)))) n h

/-- A finite sum of ratios that are at least zero is zero only if all its terms are zero. -/
theorem eq_zero_of_sumRange {f : Nat → FiniteRatio} (n : Nat)
    (h : ∀ i, Nat.lt i n → Le zero (f i))
    (e : Equivalent (sumRange zero FiniteRatio.add f n) zero) {i : Nat} (hi : Nat.lt i n) :
    Equivalent (f i) zero :=
  Nat.rec (motive := fun n => (∀ i, Nat.lt i n → Le zero (f i)) →
      Equivalent (sumRange zero FiniteRatio.add f n) zero → ∀ i, Nat.lt i n →
        Equivalent (f i) zero)
    (fun _ _ i l => False.elim (Nat.not_succ_le_zero i l))
    (fun n ih h e i l =>
      let s := sumRange zero FiniteRatio.add f n
      have before : ∀ i, Nat.lt i n → Le zero (f i) := fun i l => h i (Nat.le.step l)
      have hs : Le zero s := sumRange_nonneg n before
      have last : Le zero (f n) := h n (Nat.le_refl _)
      have sz : Equivalent s zero := FiniteRatio.le_antisymm
        (FiniteRatio.le_congr (rationalRingLaws.add_zero s) e
          (FiniteRatio.add_le_add (FiniteRatio.le_refl s) last)) hs
      have nz : Equivalent (f n) zero := FiniteRatio.le_antisymm
        (FiniteRatio.le_congr (rationalRingLaws.zero_add (f n)) e
          (FiniteRatio.add_le_add hs (FiniteRatio.le_refl (f n)))) last
      (Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ l)).elim
        (fun e => Eq.subst (motive := fun i => Equivalent (f i) zero) e.symm nz)
        (fun l => ih before sz i l)) n h e i hi

/-! ### The square of a symmetric matrix -/

section

variable {n : Nat} {w : Nat → FiniteRatio} {B : Nat → Nat → FiniteRatio}
variable (pos : PositiveWeights n w) (h : SymmetricFor rationalRing n w B)
include pos h

/-- A diagonal entry of the square of a matrix that is symmetric for positive weights `w` is the sum
of the squares of the entries in its row, each multiplied by the positive factor `w i / w j`. -/
theorem product_self_eq {i : Nat} (hi : Nat.lt i n) :
    Equivalent (product rationalRing n B B i i) (sumRange zero FiniteRatio.add
      (fun j => ((w i).mul (w j).inv).mul ((B i j).mul (B i j))) n) :=
  let law := rationalRingLaws
  law.toCommSemiringLaws.sum_congr n (fun j hj =>
    have unit : Equivalent ((w j).mul (w j).inv) one :=
      FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos (pos j hj))
    law.trans (law.symm (law.mul_one _)) (law.trans
      (law.mul_congr (law.refl _) (law.symm unit))
      (law.trans (prove rationalRing law (.cons (B i j) (.cons (B j i) (.cons (w j)
            (.cons (w j).inv (.nil rationalRing))))) ((e0.mul e1).mul (e2.mul e3))
          ((e2.mul e1).mul (e0.mul e3)) rfl)
        (law.trans (law.mul_congr (law.symm (h i j hi hj)) (law.refl _))
          (prove rationalRing law (.cons (B i j) (.cons (w i) (.cons (w j).inv
              (.nil rationalRing)))) ((e1.mul e0).mul (e0.mul e2))
            ((e1.mul e2).mul (e0.mul e0)) rfl)))))

omit h in
private theorem term_nonneg (x : FiniteRatio) {i j : Nat} (hi : Nat.lt i n) (hj : Nat.lt j n) :
    Le zero (((w i).mul (w j).inv).mul (x.mul x)) :=
  FiniteRatio.mul_nonneg (FiniteRatio.le_of_lt (FiniteRatio.mul_pos (pos i hi)
    (FiniteRatio.inv_pos_iff.mpr (pos j hj)))) (square_nonneg x)

/-- The diagonal entries of the square of a matrix that is symmetric for positive weights are at
least zero. -/
theorem product_self_nonneg {i : Nat} (hi : Nat.lt i n) :
    Le zero (product rationalRing n B B i i) :=
  FiniteRatio.le_congr (equivalent_refl zero) (equivalent_symm (product_self_eq pos h hi))
    (sumRange_nonneg n (fun j hj => term_nonneg pos (B i j) hi hj))

/-- A diagonal entry of the square of a matrix that is symmetric for positive weights is zero
exactly when all entries in its row are zero. -/
theorem product_self_eq_zero_iff {i : Nat} (hi : Nat.lt i n) :
    Iff (Equivalent (product rationalRing n B B i i) zero)
      (∀ j, Nat.lt j n → Equivalent (B i j) zero) :=
  let law := rationalRingLaws
  ⟨fun e j hj =>
    have entry := eq_zero_of_sumRange n (fun j hj => term_nonneg pos (B i j) hi hj)
      (law.trans (law.symm (product_self_eq pos h hi)) e) hj
    (FiniteRatio.mul_eq_zero_iff.mp entry).elim
      (fun z => False.elim (FiniteRatio.ne_zero_of_pos (FiniteRatio.mul_pos (pos i hi)
        (FiniteRatio.inv_pos_iff.mpr (pos j hj))) z))
      (fun z => (FiniteRatio.mul_eq_zero_iff.mp z).elim (fun z => z) (fun z => z)),
  fun e => law.toCommSemiringLaws.sum_eq_zero n (fun k hk =>
    law.toCommSemiringLaws.mul_of_left_zero (e k hk) _)⟩

/-- The trace of the square of a matrix that is symmetric for positive weights `w` is the sum of the
squares of its entries, each multiplied by the positive factor `w i / w j`. -/
theorem trace_square_eq :
    Equivalent (trace rationalRing n (product rationalRing n B B))
      (sumRange zero FiniteRatio.add (fun i => sumRange zero FiniteRatio.add
        (fun j => ((w i).mul (w j).inv).mul ((B i j).mul (B i j))) n) n) :=
  rationalRingLaws.toCommSemiringLaws.sum_congr n (fun _ hi => product_self_eq pos h hi)

/-- The trace of the square of a matrix that is symmetric for positive weights is at least zero. -/
theorem trace_square_nonneg : Le zero (trace rationalRing n (product rationalRing n B B)) :=
  sumRange_nonneg n (fun _ hi => product_self_nonneg pos h hi)

/-- The trace of the square of a matrix that is symmetric for positive weights is zero exactly when
all entries of the matrix are zero. -/
theorem trace_square_eq_zero_iff :
    Iff (Equivalent (trace rationalRing n (product rationalRing n B B)) zero)
      (∀ i j, Nat.lt i n → Nat.lt j n → Equivalent (B i j) zero) :=
  ⟨fun e _ j hi hj => (product_self_eq_zero_iff pos h hi).mp
      (eq_zero_of_sumRange n (fun _ hi => product_self_nonneg pos h hi) e hi) j hj,
    fun e => rationalRingLaws.toCommSemiringLaws.sum_eq_zero n
      (fun i hi => (product_self_eq_zero_iff pos h hi).mpr (fun j hj => e i j hi hj))⟩

end

/-! ### Values of polynomials -/

/-- The trace of the value of the polynomial `p` at a rational matrix of size `n`. -/
def traceValue (n : Nat) (m : Nat → Nat → FiniteRatio) (p : List FiniteRatio) : FiniteRatio :=
  trace rationalRing n (matrixValue rationalRing n m p)

/-- The trace of the value of a product `p * q` is the trace of the product of the two values. -/
theorem traceValue_mul (n : Nat) (m : Nat → Nat → FiniteRatio) (p q : List FiniteRatio) :
    Equivalent (traceValue n m ((polyRing rationalRing).mul p q))
      (trace rationalRing n (product rationalRing n (matrixValue rationalRing n m p)
        (matrixValue rationalRing n m q))) :=
  rationalRingLaws.toCommSemiringLaws.sum_congr n
    (fun i hi => RangeMatrix.matrixValue_mul rationalRingLaws n m p q hi i)

/-- For a rational matrix `m` that is symmetric for positive weights, the trace of `p (m) p (m)` is
at least zero for every polynomial `p`. -/
theorem traceValue_square_nonneg {n : Nat} {w : Nat → FiniteRatio} {m : Nat → Nat → FiniteRatio}
    (pos : PositiveWeights n w) (h : SymmetricFor rationalRing n w m) (p : List FiniteRatio) :
    Le zero (traceValue n m ((polyRing rationalRing).mul p p)) :=
  FiniteRatio.le_congr (equivalent_refl zero) (equivalent_symm (traceValue_mul n m p p))
    (trace_square_nonneg pos (SymmetricFor.matrixValue rationalRingLaws h p))

/-- For a rational matrix `m` that is symmetric for positive weights, the trace of `p (m) p (m)` is
zero exactly when `p (m) = 0`. -/
theorem traceValue_square_eq_zero_iff {n : Nat} {w : Nat → FiniteRatio}
    {m : Nat → Nat → FiniteRatio} (pos : PositiveWeights n w)
    (h : SymmetricFor rationalRing n w m) (p : List FiniteRatio) :
    Iff (Equivalent (traceValue n m ((polyRing rationalRing).mul p p)) zero)
      (∀ i j, Nat.lt i n → Nat.lt j n → Equivalent (matrixValue rationalRing n m p i j) zero) :=
  have value := traceValue_mul n m p p
  have main := trace_square_eq_zero_iff pos (SymmetricFor.matrixValue rationalRingLaws h p)
  ⟨fun e => main.mp (equivalent_trans (equivalent_symm value) e),
    fun e => equivalent_trans value (main.mpr e)⟩

/-- The weights one are positive. -/
theorem positiveWeights_one (n : Nat) : PositiveWeights n (fun _ => one) :=
  fun _ _ => FiniteRatio.zero_lt_one

/-- For a symmetric rational matrix `m`, the trace of `p (m) p (m)` is the sum of the squares of the
entries of `p (m)`. -/
theorem traceValue_square_eq {n : Nat} {m : Nat → Nat → FiniteRatio}
    (h : IsSymmetric rationalRing n m) (p : List FiniteRatio) :
    Equivalent (traceValue n m ((polyRing rationalRing).mul p p))
      (sumRange zero FiniteRatio.add (fun i => sumRange zero FiniteRatio.add
        (fun j => (matrixValue rationalRing n m p i j).square) n) n) :=
  equivalent_trans (traceValue_mul n m p p)
    (IsSymmetric.trace_product_self rationalRingLaws
      (IsSymmetric.matrixValue rationalRingLaws h p))

/-- If a power of a polynomial vanishes at a rational matrix that is symmetric for positive weights,
then the polynomial vanishes at the matrix. -/
theorem matrixValue_eq_zero_of_pow {n : Nat} {w : Nat → FiniteRatio} {m : Nat → Nat → FiniteRatio}
    (pos : PositiveWeights n w) (h : SymmetricFor rationalRing n w m) (p : List FiniteRatio)
    (k : Nat) (e : ∀ i j, Nat.lt i n → Nat.lt j n → Equivalent (matrixValue rationalRing n m
      ((polyRing rationalRing).toCommSemiringOps.pow p k) i j) zero) {i j : Nat}
    (hi : Nat.lt i n) (hj : Nat.lt j n) : Equivalent (matrixValue rationalRing n m p i j) zero :=
  let P := polyRing rationalRing
  let pow := P.toCommSemiringOps.pow p
  have lawP : P.Laws := polyRingLaws rationalRingLaws
  let Zero := fun q => ∀ i j, Nat.lt i n → Nat.lt j n →
    Equivalent (matrixValue rationalRing n m q i j) zero
  have mono : ∀ {q q'}, P.Divides q q' → Zero q → Zero q' := fun d z _ _ hi hj =>
    RangeMatrix.matrixValue_eq_zero_of_divides rationalRingLaws n m d z hi hj
  have all : ∀ k : Nat, Zero (pow k.succ) → Zero p := fun k =>
    Nat.rec (motive := fun k => Zero (pow k.succ) → Zero p)
      (fun z => mono (CommRingOps.Divides.of_eqv lawP (lawP.mul_one p)) z)
      (fun k ih z => ih ((traceValue_square_eq_zero_iff pos h (pow k.succ)).mp
        (rationalRingLaws.toCommSemiringLaws.sum_eq_zero n (fun i hi =>
          mono ⟨pow k, prove P lawP (.cons p (.cons (pow k) (.nil P)))
            ((e0.mul e1).mul (e0.mul e1)) ((e0.mul (e0.mul e1)).mul e1) rfl⟩ z i i hi hi)))) k
  all k (mono ⟨p, lawP.mul_comm p (pow k)⟩ e) i j hi hj

/-- If a power of a rational matrix that is symmetric for positive weights is zero, then the matrix
is zero. -/
theorem eq_zero_of_matrixPower {n : Nat} {w : Nat → FiniteRatio} {m : Nat → Nat → FiniteRatio}
    (pos : PositiveWeights n w) (h : SymmetricFor rationalRing n w m) (k : Nat)
    (e : ∀ i j, Nat.lt i n → Nat.lt j n →
      Equivalent (Determinant.matrixPower rationalRing n m k i j) zero) {i j : Nat}
    (hi : Nat.lt i n) (hj : Nat.lt j n) : Equivalent (m i j) zero :=
  let law := rationalRingLaws
  equivalent_trans (equivalent_symm (RangeMatrix.matrixValue_X law n m i hj))
    (matrixValue_eq_zero_of_pow pos h (X rationalRing.toCommSemiringOps) k (fun i j hi hj =>
      equivalent_trans (RangeMatrix.matrixValue_pow_X law n m k hi hj) (e i j hi hj)) hi hj)

end Omega.RationalMatrix
