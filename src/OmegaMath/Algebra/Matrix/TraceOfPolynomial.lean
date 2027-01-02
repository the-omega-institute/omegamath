/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import OmegaInit.Data.Nat.MinMax
public import OmegaMath.Algebra.Determinant.AdjugateTrace
public import OmegaMath.Algebra.Matrix.Annihilator
public import OmegaMath.Algebra.Semiring.Polynomial.LinearForm

/-!
Omega original.

The traces of all polynomials in a matrix depend only on the characteristic polynomial of the
matrix. The coefficients of the adjugate of `X 1 - m` are the values at `m` of the polynomials that
remain when the lowest coefficients of the characteristic polynomial are dropped. So two matrices
with the same characteristic polynomial have the same traces at monic polynomials of every degree
below the size. From the size on, multiples of the characteristic polynomial have the trace zero.
-/

noncomputable section

@[expose] public section

namespace Omega.RangeMatrix

open CoeffList
open Determinant (charpoly shifted adjugate sumFrom sumFrom_eq_sumRange pick pick_map pick_congr
  pick_eq_mul rel_of_eq coeff_product_C coeff_X_mul_succ)

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)

/-- The matrix of the coefficients of degree `k` in the adjugate of `X 1 - m`. -/
def adjugateCoefficient (n : Nat) (m : Nat → Nat → A) (k i j : Nat) : A :=
  coeff r.toCommSemiringOps (adjugate (polyRing r) n
    (shifted (polyRing r) (X r.toCommSemiringOps) (fun i j => C (m i j))) i j) k

variable {r} (law : r.Laws)
include law

/-! ### The coefficients of the adjugate -/

private theorem coeff_mul_identity (p : List A) (i j k : Nat) :
    r.eqv (coeff r.toCommSemiringOps ((polyRing r).mul p (identity (polyRing r) i j)) k)
      (r.mul (coeff r.toCommSemiringOps p k) (identity r i j)) :=
  let lawP := polyRingLaws law
  have zero : r.eqv (coeff r.toCommSemiringOps (polyRing r).zero k) r.zero :=
    Nat.casesOn (motive := fun k => r.eqv (coeff r.toCommSemiringOps (polyRing r).zero k) r.zero) k
      (law.refl _) (fun _ => law.refl _)
  law.trans (lawP.symm (pick_eq_mul lawP p i j) k)
    (law.trans (law.symm (rel_of_eq law
        (pick_map (fun q => coeff r.toCommSemiringOps q k) p (polyRing r).zero i j)))
      (law.trans (pick_congr (law.refl _) zero i j)
        (pick_eq_mul law (coeff r.toCommSemiringOps p k) i j)))

private theorem exists_degree_bound (n : Nat) (b : Nat → List A) :
    Exists fun N => ∀ k, Nat.le N k → ∀ i, Nat.lt i n →
      r.eqv (coeff r.toCommSemiringOps (b i) k) r.zero :=
  Nat.rec (motive := fun n => Exists fun N => ∀ k, Nat.le N k → ∀ i, Nat.lt i n →
      r.eqv (coeff r.toCommSemiringOps (b i) k) r.zero)
    ⟨Nat.zero, fun _ _ _ hi => False.elim (Nat.not_succ_le_zero _ hi)⟩
    (fun n ⟨N, h⟩ => ⟨Nat.max N (b n).length, fun k hk i hi =>
      (Nat.lt_or_ge i n).elim (fun l => h k (Nat.le_trans (Nat.le_max_left _ _) hk) i l)
        (fun g => Eq.subst (motive := fun t => r.eqv (coeff r.toCommSemiringOps (b t) k) r.zero)
          (Nat.le_antisymm g (Nat.le_of_lt_succ hi))
          (coeff_eq_zero_of_length_le law.toCommSemiringLaws (b n) k
            (Nat.le_trans (Nat.le_max_right _ _) hk)))⟩) n

/-- Each coefficient of the adjugate of `X 1 - m` is the product of `m` and the next one, plus the
identity matrix times a coefficient of the characteristic polynomial. -/
theorem adjugateCoefficient_step (n : Nat) (m : Nat → Nat → A) (k : Nat) {i j : Nat}
    (hi : Nat.lt i n) (hj : Nat.lt j n) : r.eqv (adjugateCoefficient r n m k i j)
      (r.add (r.mul (coeff r.toCommSemiringOps (charpoly r n m) k.succ) (identity r i j))
        (product r n m (adjugateCoefficient r n m k.succ) i j)) :=
  let P := polyRing r
  let lawP : P.Laws := polyRingLaws law
  let c := fun i j => C (m i j)
  let M := shifted P (X r.toCommSemiringOps) c
  let adj := adjugate P n M
  let T := product r n m (adjugateCoefficient r n m k.succ) i j
  have entry : P.eqv (P.sub (P.mul (X r.toCommSemiringOps) (adj i j)) (product P n c adj i j))
      (P.mul (charpoly r n m) (identity P i j)) :=
    lawP.trans (lawP.symm (Determinant.shifted_product lawP n (X r.toCommSemiringOps) c adj hi j))
      (Determinant.product_adjugate lawP n M hi hj)
  have read : r.eqv (r.sub (adjugateCoefficient r n m k i j) T)
      (r.mul (coeff r.toCommSemiringOps (charpoly r n m) k.succ) (identity r i j)) :=
    law.trans (law.symm (law.trans
        (coeff_sub law (P.mul (X r.toCommSemiringOps) (adj i j)) (product P n c adj i j) k.succ)
        (law.sub_congr (coeff_X_mul_succ law (adj i j) k)
          (coeff_product_C law n m adj i j k.succ))))
      (law.trans (entry k.succ) (coeff_mul_identity law (charpoly r n m) i j k.succ))
  law.trans (Polynomial.prove r law (.cons (adjugateCoefficient r n m k i j)
      (.cons T (.nil r))) Polynomial.e0 ((Polynomial.e0.sub Polynomial.e1).add Polynomial.e1) rfl)
    (law.add_congr read (law.refl T))

/-- Columns that satisfy the recursion of Horner's rule for the polynomial `p` at the matrix `m` and
vanish from some index on begin with the column of `p (m)`. -/
theorem eqv_matrixValue_of_recursion (n : Nat) (m : Nat → Nat → A) (j N : Nat) (p : List A)
    (b : Nat → Nat → Nat → A)
    (step : ∀ k i, Nat.lt i n → r.eqv (b k i j) (r.add
      (r.mul (coeff r.toCommSemiringOps p k) (identity r i j)) (product r n m (b k.succ) i j)))
    (bound : ∀ k, Nat.le N k → ∀ i, Nat.lt i n → r.eqv (b k i j) r.zero) {i : Nat}
    (hi : Nat.lt i n) : r.eqv (b Nat.zero i j) (matrixValue r n m p i j) :=
  List.rec (motive := fun p => ∀ b : Nat → Nat → Nat → A,
      (∀ k i, Nat.lt i n → r.eqv (b k i j) (r.add
        (r.mul (coeff r.toCommSemiringOps p k) (identity r i j)) (product r n m (b k.succ) i j))) →
      (∀ k, Nat.le N k → ∀ i, Nat.lt i n → r.eqv (b k i j) r.zero) → ∀ i, Nat.lt i n →
        r.eqv (b Nat.zero i j) (matrixValue r n m p i j))
    (fun b step bound =>
      have down : ∀ d k, Nat.le N (k.add d) → ∀ i, Nat.lt i n → r.eqv (b k i j) r.zero := fun d =>
        Nat.rec (motive := fun d => ∀ k, Nat.le N (k.add d) → ∀ i, Nat.lt i n →
            r.eqv (b k i j) r.zero) bound
          (fun d ih k h i hi =>
            have next := ih k.succ (Eq.subst (motive := Nat.le N) (Nat.succ_add k d).symm h)
            law.trans (step k i hi) (law.trans
              (law.add_congr (law.zero_mul _) (product_eq_zero law n next)) (law.add_zero _))) d
      fun i hi => down N Nat.zero
        (Eq.subst (motive := Nat.le N) (Nat.zero_add N).symm (Nat.le_refl N)) i hi)
    (fun _ _ ih b step bound i hi =>
      have next := ih (fun k => b k.succ) (fun k => step k.succ)
        (fun k hk => bound k.succ (Nat.le_trans hk (Nat.le_succ k)))
      law.trans (step Nat.zero i hi) (law.add_congr (law.refl _)
        (product_congr_of_lt law n (fun _ _ => law.refl _) next))) p b step bound i hi

/-- The coefficient of degree `k` in the adjugate of `X 1 - m` is the value at `m` of the
characteristic polynomial without its `k + 1` lowest coefficients. -/
theorem adjugateCoefficient_eqv (n : Nat) (m : Nat → Nat → A) (k : Nat) {i j : Nat}
    (hi : Nat.lt i n) (hj : Nat.lt j n) : r.eqv (adjugateCoefficient r n m k i j)
      (matrixValue r n m (drop k.succ (charpoly r n m)) i j) :=
  let R := r.toCommSemiringOps
  let p := charpoly r n m
  have same : ∀ l, Eq (coeff R (drop k.succ p) l) (coeff R p (k.add l).succ) := fun l =>
    (coeff_drop R k.succ p l).trans (congrArg (fun t : Nat => coeff R p t.succ) (Nat.add_comm l k))
  (exists_degree_bound law n (fun i => adjugate (polyRing r) n
      (shifted (polyRing r) (X R) (fun i j => C (m i j))) i j)).elim (fun N h =>
    eqv_matrixValue_of_recursion law n m j N (drop k.succ p)
      (fun l => adjugateCoefficient r n m (k.add l))
      (fun l _ hi => law.trans (adjugateCoefficient_step law n m (k.add l) hi hj)
        (law.add_congr (law.mul_congr (law.symm (rel_of_eq law (same l))) (law.refl _))
          (law.refl _)))
      (fun l hl => h (k.add l) (Nat.le_trans hl (Nat.le_add_left l k))) hi)

/-! ### Traces -/

/-- The trace of a matrix of size `n` depends only on its first `n` diagonal entries. -/
theorem trace_congr_of_lt (n : Nat) {M N : Nat → Nat → A}
    (h : ∀ i, Nat.lt i n → r.eqv (M i i) (N i i)) : r.eqv (trace r n M) (trace r n N) :=
  law.toCommSemiringLaws.sum_congr n h

/-- The trace of a polynomial in a matrix is a linear form on polynomials. -/
theorem isLinearForm_trace (n : Nat) (m : Nat → Nat → A) :
    IsLinearForm r (fun p => trace r n (matrixValue r n m p)) :=
  ⟨fun h => trace_congr_of_lt law n
      (fun i hi => matrixValue_congr law n (fun _ _ _ _ => law.refl _) h hi i),
    fun p q => law.trans (RangeRing.sum_congr r law _ _
        (fun i => matrixValue_add law n m p q i i) n)
      (RangeRing.sum_add r law (fun i => matrixValue r n m p i i)
        (fun i => matrixValue r n m q i i) n),
    fun c p => law.trans (RangeRing.sum_congr r law _ _
        (fun i => matrixValue_smul law n m c p i i) n)
      (RangeBilinear.sum_mul_left r law c (fun i => matrixValue r n m p i i) n)⟩

private theorem coeff_sumFrom (n a : Nat) (f : Nat → List A) (k : Nat) :
    r.eqv (coeff r.toCommSemiringOps (sumFrom (polyRing r) n a f) k)
      (sumFrom r n a (fun i => coeff r.toCommSemiringOps (f i) k)) :=
  Nat.rec (motive := fun n => ∀ a, r.eqv
      (coeff r.toCommSemiringOps (sumFrom (polyRing r) n a f) k)
        (sumFrom r n a (fun i => coeff r.toCommSemiringOps (f i) k)))
    (fun _ => Nat.casesOn (motive := fun k =>
        r.eqv (coeff r.toCommSemiringOps (polyRing r).zero k) r.zero) k
      (law.refl _) (fun _ => law.refl _))
    (fun _ ih a => law.trans (coeff_add law.toCommSemiringLaws _ _ k)
      (law.add_congr (law.refl _) (ih a.succ))) n a

private theorem trace_drop_charpoly (n : Nat) (m : Nat → Nat → A) (k : Nat) :
    r.eqv (trace r n (matrixValue r n m (drop k.succ (charpoly r n m))))
      (coeff r.toCommSemiringOps (sumFrom (polyRing r) n Nat.zero (fun i =>
        adjugate (polyRing r) n
          (shifted (polyRing r) (X r.toCommSemiringOps) (fun i j => C (m i j))) i i)) k) :=
  law.symm (law.trans (coeff_sumFrom law n Nat.zero _ k)
    (law.trans (sumFrom_eq_sumRange law n _)
      (trace_congr_of_lt law n (fun _ hi => adjugateCoefficient_eqv law n m k hi hi))))

/-- **Traces and the characteristic polynomial.** Over every commutative ring, if two matrices of
the same size have the same characteristic polynomial, then every polynomial has the same trace at
both matrices. -/
theorem trace_matrixValue_congr (n : Nat) {m m' : Nat → Nat → A}
    (h : Same r.toCommSemiringOps (charpoly r n m) (charpoly r n m')) (p : List A) :
    r.eqv (trace r n (matrixValue r n m p)) (trace r n (matrixValue r n m' p)) :=
  let R := r.toCommSemiringOps
  let χ := charpoly r n m
  let T := fun (m : Nat → Nat → A) p => trace r n (matrixValue r n m p)
  have linear := isLinearForm_trace law n
  have small : ∀ d k : Nat, Eq (d.add k.succ) n →
      Exists fun p => And (IsMonic r p d) (r.eqv (T m p) (T m' p)) := fun d k e =>
    have read : ∀ j, r.eqv (coeff R (drop k.succ χ) j) (coeff R χ (j.add k.succ)) :=
      fun j => rel_of_eq law (coeff_drop R k.succ χ j)
    have same : Same R (drop k.succ χ) (drop k.succ (charpoly r n m')) := fun j =>
      law.trans (read j) (law.trans (h (j.add k.succ))
        (law.symm (rel_of_eq law (coeff_drop R k.succ (charpoly r n m') j))))
    ⟨drop k.succ χ, ⟨law.trans (read d) (Eq.subst (motive := fun t => r.eqv (coeff R χ t) r.one)
          e.symm (Determinant.coeff_charpoly_size law n m)),
        fun j hj => law.trans (read j) (Determinant.coeff_charpoly_of_lt law
          (Nat.lt_of_le_of_lt (Nat.le_of_eq e.symm) (Nat.add_lt_add_right hj k.succ)) m)⟩,
      law.trans (trace_drop_charpoly law n m k)
        (law.trans (Determinant.sum_adjugate_shifted_congr law n h k)
          (law.trans (law.symm (trace_drop_charpoly law n m' k))
            (law.symm ((linear m').congr same))))⟩
  let Zero := fun (m : Nat → Nat → A) (p : List A) => ∀ i j, Nat.lt i n → Nat.lt j n →
    r.eqv (matrixValue r n m p i j) r.zero
  have next : ∀ m p, Zero m p → Zero m (List.cons r.zero p) := fun _ _ hp _ j _ hj =>
    law.trans (law.add_congr (law.zero_mul _)
      (product_eq_zero law n (fun k hk => hp k j hk hj))) (law.add_zero _)
  have large : ∀ e : Nat, Exists fun p => And (IsMonic r p (n.add e))
      (And (Zero m p) (Zero m' p)) := fun e =>
    Nat.rec (motive := fun e => Exists fun p => And (IsMonic r p (n.add e))
        (And (Zero m p) (Zero m' p)))
      ⟨χ, ⟨Determinant.coeff_charpoly_size law n m,
          fun _ hk => Determinant.coeff_charpoly_of_lt law hk m⟩,
        fun _ _ hi hj => matrixValue_charpoly law n m hi hj,
        fun _ j hi hj => law.trans
          (matrixValue_congr law n (fun _ _ _ _ => law.refl _) h hi j)
          (matrixValue_charpoly law n m' hi hj)⟩
      (fun _ ih => ih.elim (fun p hp => ⟨List.cons r.zero p, hp.left.cons_zero law,
        next m p hp.right.left, next m' p hp.right.right⟩)) e
  have vanish : ∀ m p, Zero m p → r.eqv (T m p) r.zero := fun _ _ hp =>
    law.toCommSemiringLaws.sum_eq_zero n (fun i hi => hp i i hi hi)
  (linear m).eqv_of_isMonic law (linear m') (fun d => (Nat.lt_or_ge d n).elim
    (fun l => (Nat.le.dest l).elim (fun k e => small d k ((Nat.succ_add d k).symm.trans e)))
    (fun g => (Nat.le.dest g).elim (fun e he => (large e).elim (fun p hp => ⟨p,
      Eq.subst (motive := IsMonic r p) he hp.left,
      law.trans (vanish m p hp.right.left) (law.symm (vanish m' p hp.right.right))⟩)))) p

end Omega.RangeMatrix
