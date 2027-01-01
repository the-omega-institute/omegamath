/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.RootIsolation.RealEigenvector

/-!
Omega original.

Approximate eigenvectors of a rational matrix with rational entries. The value of the characteristic
polynomial at `y` is bounded by the errors of any vector with an entry of absolute value at least
one, with an explicit factor. A real number is therefore an eigenvalue if and only if at all levels
its enclosures contain rational points that have such vectors with arbitrarily small errors. At a
point of an enclosure of an eigenvalue, each column of the adjugate of `y 1 - m` satisfies all
eigenvector equations except one, where the error is at most the width of the interval value of the
characteristic polynomial.
-/

noncomputable section

@[expose] public section

namespace Omega.RationalMatrix

open FiniteRatio (Le Lt Equivalent zero one equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Mem mem_iff_of_ordered)
open RatioInterval.Sequence (IsDyadic)
open RatioPolynomial (value evaluate ordered_horner value_mem_horner)
open Determinant (charpoly residual shifted adjugate adjugateColumn Respected adjugate_related
  entry_related)

/-! ### Bounds for the adjugate -/

/-- The operations on bounds of absolute values: a bound of `a` is also a bound of `-a`. -/
def boundOps : CommRingOps FiniteRatio Equivalent :=
  ⟨rationalRing.constant, FiniteRatio.add, FiniteRatio.mul, fun a => a⟩

/-- Sums, products and negatives respect the bounds of absolute values. -/
theorem respected_bound : Respected rationalRing boundOps (fun a b => Le a.abs b) :=
  ⟨FiniteRatio.le_of_equivalent (FiniteRatio.abs_zero (equivalent_refl _)),
    FiniteRatio.le_of_equivalent (FiniteRatio.abs_of_nonneg FiniteRatio.zero_lt_one.left),
    fun h h' => FiniteRatio.le_trans (FiniteRatio.abs_add_le _ _) (FiniteRatio.add_le_add h h'),
    fun h h' => FiniteRatio.le_trans (FiniteRatio.le_of_equivalent (FiniteRatio.abs_mul _ _))
      (FiniteRatio.mul_le_mul h h' (FiniteRatio.abs_nonneg _)
        (FiniteRatio.le_trans (FiniteRatio.abs_nonneg _) h)),
    fun h => FiniteRatio.le_congr (equivalent_symm (FiniteRatio.abs_neg _)) (equivalent_refl _) h⟩

/-- A bound for the entries of the adjugate of `y 1 - m` for all `y` with absolute value at most
`Y`, computed without subtractions from the absolute values of the entries of `m`. -/
def adjugateBound (n : Nat) (m : Nat → Nat → FiniteRatio) (Y : FiniteRatio) :
    Nat → Nat → FiniteRatio :=
  adjugate boundOps n (shifted boundOps Y (fun i j => (m i j).abs))

/-- The entries of the adjugate of `y 1 - m` respect the bound. -/
theorem abs_adjugate_le (n : Nat) (m : Nat → Nat → FiniteRatio) {y Y : FiniteRatio}
    (hy : Le y.abs Y) (i k : Nat) :
    Le (adjugate rationalRing n (shifted rationalRing y m) i k).abs (adjugateBound n m Y i k) :=
  adjugate_related respected_bound n
    (entry_related respected_bound hy (fun _ _ => FiniteRatio.le_refl _)) i k

/-- The sum of the bounds for all entries of the adjugate. -/
def adjugateSum (n : Nat) (m : Nat → Nat → FiniteRatio) (Y : FiniteRatio) : FiniteRatio :=
  sumRange zero FiniteRatio.add
    (fun j => sumRange zero FiniteRatio.add (adjugateBound n m Y j) n) n

private theorem sum_nonneg {f : Nat → FiniteRatio} (h : ∀ i, Le zero (f i)) (n : Nat) :
    Le zero (sumRange zero FiniteRatio.add f n) :=
  Nat.rec (motive := fun n => Le zero (sumRange zero FiniteRatio.add f n)) (FiniteRatio.le_refl _)
    (fun n ih => FiniteRatio.le_congr (rationalRingLaws.add_zero zero) (equivalent_refl _)
      (FiniteRatio.add_le_add ih (h n))) n

private theorem le_sum {f : Nat → FiniteRatio} (h : ∀ i, Le zero (f i)) (n : Nat) :
    ∀ i, Nat.lt i n → Le (f i) (sumRange zero FiniteRatio.add f n) :=
  Nat.rec (motive := fun n => ∀ i, Nat.lt i n → Le (f i) (sumRange zero FiniteRatio.add f n))
    (fun i l => False.elim (Nat.not_succ_le_zero i l))
    (fun n ih i l => (Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ l)).elim
      (fun e => Eq.subst (motive := fun i => Le (f i) (sumRange zero FiniteRatio.add f n.succ))
        e.symm (FiniteRatio.le_congr (rationalRingLaws.zero_add (f n)) (equivalent_refl _)
          (FiniteRatio.add_le_add (sum_nonneg h n) (FiniteRatio.le_refl _))))
      (fun l => FiniteRatio.le_congr (rationalRingLaws.add_zero (f i)) (equivalent_refl _)
        (FiniteRatio.add_le_add (ih i l) (h n)))) n

private theorem abs_dot_le {a b e : Nat → FiniteRatio} {ε : FiniteRatio} (n : Nat)
    (ha : ∀ i, Le (a i).abs (b i)) : (∀ i, Nat.lt i n → Le (e i).abs ε) →
    Le (RangeMatrix.dot rationalRing n a e).abs ((sumRange zero FiniteRatio.add b n).mul ε) :=
  Nat.rec (motive := fun n => (∀ i, Nat.lt i n → Le (e i).abs ε) →
      Le (RangeMatrix.dot rationalRing n a e).abs ((sumRange zero FiniteRatio.add b n).mul ε))
    (fun _ => FiniteRatio.le_congr
      (equivalent_symm (FiniteRatio.abs_zero (equivalent_refl _)))
      (equivalent_symm (rationalRingLaws.zero_mul ε)) (FiniteRatio.le_refl zero))
    (fun n ih h => FiniteRatio.le_trans (FiniteRatio.abs_add_le _ _)
      (FiniteRatio.le_congr (equivalent_refl _) (equivalent_symm (rationalRingLaws.add_mul _ _ ε))
        (FiniteRatio.add_le_add (ih (fun i l => h i (Nat.le_succ_of_le l)))
          (respected_bound.mul (ha n) (h n (Nat.le_refl n.succ)))))) n

/-- **The value of the characteristic polynomial from an approximate eigenvector.** If all errors of
a vector at `y` have absolute value at most `ε`, and some entry has absolute value at least one,
then the value of the characteristic polynomial at `y` is at most `ε` times the sum of the bounds of
the adjugate. -/
theorem abs_value_charpoly_le (n : Nat) (m : Nat → Nat → FiniteRatio) {y Y ε : FiniteRatio}
    (hy : Le y.abs Y) {w : Nat → FiniteRatio}
    (large : Exists fun j => And (Nat.lt j n) (Le one (w j).abs))
    (errors : ∀ i, Nat.lt i n → Le (residual rationalRing n m y w i).abs ε) :
    Le (value (charpoly rationalRing n m) y).abs ((adjugateSum n m Y).mul ε) :=
  let ⟨j, hj, big⟩ := large
  let p := (value (charpoly rationalRing n m) y)
  have hε : Le zero ε := FiniteRatio.le_trans (FiniteRatio.abs_nonneg _) (errors j hj)
  have bound_nonneg : ∀ i k, Le zero (adjugateBound n m Y i k) := fun i k =>
    FiniteRatio.le_trans (FiniteRatio.abs_nonneg _) (abs_adjugate_le n m hy i k)
  have product : Le (p.mul (w j)).abs
      ((sumRange zero FiniteRatio.add (adjugateBound n m Y j) n).mul ε) :=
    FiniteRatio.le_congr
      (equivalent_symm (equivalent_trans (FiniteRatio.abs_congr
        (Determinant.eval_charpoly_mul_eq rationalRingLaws n m y w hj)) (FiniteRatio.abs_neg _)))
      (equivalent_refl _) (abs_dot_le n (abs_adjugate_le n m hy j) errors)
  FiniteRatio.le_trans
    (FiniteRatio.le_congr (rationalRingLaws.mul_one p.abs)
      (equivalent_symm (FiniteRatio.abs_mul p (w j)))
      (FiniteRatio.mul_le_mul_of_nonneg_left (FiniteRatio.abs_nonneg p) big))
    (FiniteRatio.le_trans product (FiniteRatio.mul_le_mul_of_nonneg_right hε
      (le_sum (fun i => sum_nonneg (bound_nonneg i) n) n j hj)))

/-! ### Real eigenvalues by approximate eigenvectors -/

/-- At the rational points of the enclosures of a real eigenvalue there are rational vectors with an
entry equal to one, whose errors in all eigenvector equations tend to zero. -/
theorem IsEigenvalue.approximate {n : Nat} {m : Nat → Nat → FiniteRatio} {x : Nat → RatioInterval}
    (h : IsEigenvalue n m x) {ε : FiniteRatio} (hε : Lt zero ε) :
    Exists fun N => ∀ k, Nat.le N k → ∀ y, Mem y (x k) → Exists fun w : Nat → FiniteRatio =>
      And (Exists fun j => And (Nat.lt j n) (Equivalent (w j) one))
        (∀ i, Nat.lt i n → Le (residual rationalRing n m y w i).abs ε) :=
  let ⟨v, hv⟩ := (isEigenvalue_iff_eigenvector n m h.isDyadic).mp h
  let ⟨j, c, ⟨hj, hc⟩, all⟩ := hv.approximate h
  let ⟨N, hN⟩ := all (c.mul ε) (FiniteRatio.mul_pos hc hε)
  ⟨N, fun k hk y hy =>
    let u := fun j => value (v j) y
    let s := (u j).inv
    have big := (hN k hk y hy).left
    have small : Le s.abs c.inv := FiniteRatio.le_congr
      (equivalent_symm (FiniteRatio.abs_inv (u j)))
      (equivalent_refl _) (FiniteRatio.inv_le_inv_of_pos hc big)
    ⟨fun j => s.mul (u j), ⟨j, hj, equivalent_trans (FiniteRatio.mul_comm s (u j))
        (FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_le_abs hc big))⟩, fun i hi =>
      FiniteRatio.le_congr
        (equivalent_symm (FiniteRatio.abs_congr
          (Determinant.residual_smul rationalRingLaws n m y s u i)))
        (equivalent_trans (equivalent_symm (rationalRingLaws.mul_assoc c.inv c ε))
          (equivalent_trans (FiniteRatio.mul_congr (equivalent_trans (FiniteRatio.mul_comm c.inv c)
              (FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos hc)))
            (equivalent_refl ε)) (rationalRingLaws.one_mul ε)))
        (respected_bound.mul small ((hN k hk y hy).right i hi))⟩⟩

/-- **Real eigenvalues by approximate eigenvectors.** An ordered nested sequence of rational
intervals at the dyadic rate is a real eigenvalue of a rational matrix if and only if for every
positive `ε` every interval contains a rational point with an approximate eigenvector that has an
entry of absolute value at least one and errors of absolute value at most `ε`. -/
theorem isEigenvalue_iff_approximate (n : Nat) (m : Nat → Nat → FiniteRatio)
    {x : Nat → RatioInterval} (hx : IsDyadic x) :
    Iff (IsEigenvalue n m x) (∀ ε, Lt zero ε → ∀ k, Exists fun y => And (Mem y (x k))
      (Exists fun w : Nat → FiniteRatio =>
        And (Exists fun j => And (Nat.lt j n) (Le one (w j).abs))
          (∀ i, Nat.lt i n → Le (residual rationalRing n m y w i).abs ε))) :=
  let p := charpoly rationalRing n m
  let Y := (x Nat.zero).magnitude
  let S := adjugateSum n m Y
  Iff.intro
    (fun h _ hε k =>
      let ⟨N, hN⟩ := h.approximate hε
      let l := Nat.max N k
      have mem := RatioInterval.mem_lower (x l)
      let ⟨w, ⟨j, hj, unit⟩, errors⟩ := hN l (Nat.le_max_left N k) _ mem
      ⟨(x l).lower, RatioInterval.mem_of_inside (hx.ordered l)
          (hx.nested k l (Nat.le_max_right N k)) mem,
        w, ⟨j, hj, FiniteRatio.le_trans
          (FiniteRatio.le_of_equivalent (equivalent_symm unit)) (FiniteRatio.le_abs_self _)⟩,
        errors⟩)
    (fun h =>
      have near : ∀ k ε, Lt zero ε → Exists fun v => And (Le v.abs ε)
          (And (Le (evaluate p x k).lower v) (Le v (evaluate p x k).upper)) := fun k _ hε =>
        let ⟨δ, hδ, _, fits⟩ := FiniteRatio.exists_pos_mul_lt S hε
        let ⟨y, hy, _, large, errors⟩ := h δ hδ k
        have bounded : Le y.abs Y := RatioInterval.abs_le_magnitude
          (RatioInterval.mem_of_inside (hx.ordered k) (hx.nested Nat.zero k (Nat.zero_le k)) hy)
        ⟨value p y, FiniteRatio.le_trans (abs_value_charpoly_le n m bounded large errors)
            (FiniteRatio.le_trans (FiniteRatio.le_of_equivalent (FiniteRatio.mul_comm S δ))
              fits.left),
          (mem_iff_of_ordered (ordered_horner p (x k))).mp (value_mem_horner p hy)⟩
      ⟨hx, fun k => ⟨RatioPolynomial.le_zero_of_forall_pos (fun _ hε =>
          let ⟨_, small, inside⟩ := near k _ hε
          FiniteRatio.le_trans inside.left (FiniteRatio.abs_le_iff.mp small).right),
        FiniteRatio.le_congr (equivalent_refl zero) (FiniteRatio.neg_neg _) (FiniteRatio.neg_nonneg
          (RatioPolynomial.le_zero_of_forall_pos (fun ε hε =>
          let ⟨_, small, inside⟩ := near k ε hε
          FiniteRatio.le_trans (FiniteRatio.neg_le_neg inside.right)
            (FiniteRatio.le_congr (equivalent_refl _) (FiniteRatio.neg_neg ε)
              (FiniteRatio.neg_le_neg (FiniteRatio.abs_le_iff.mp small).left)))))⟩⟩)

/-! ### Columns of the adjugate -/

/-- At a rational point of an enclosure of a real eigenvalue, the column `c` of the adjugate of
`y 1 - m` satisfies every eigenvector equation except the equation `c`, where the error is at most
the width of the interval value of the characteristic polynomial. The column can be zero when the
eigenvalue is not simple. -/
theorem IsEigenvalue.abs_residual_adjugateColumn {n : Nat} {m : Nat → Nat → FiniteRatio}
    {x : Nat → RatioInterval} (h : IsEigenvalue n m x) (k : Nat) {y : FiniteRatio}
    (hy : Mem y (x k)) {c : Nat} (hc : Nat.lt c n) :
    let e := residual rationalRing n m y (adjugateColumn rationalRing n m y c)
    And (∀ i, Nat.lt i n → Not (Eq i c) → Equivalent (e i) zero)
      (Le (e c).abs (evaluate (charpoly rationalRing n m) x k).width.abs) :=
  let l := rationalRingLaws
  let p := charpoly rationalRing n m
  have exact := fun i (hi : Nat.lt i n) =>
    Determinant.residual_adjugateColumn rationalRingLaws n m y hi hc
  ⟨fun i hi ne => equivalent_trans (exact i hi) (equivalent_trans (FiniteRatio.neg_congr
      (equivalent_trans (FiniteRatio.mul_congr (equivalent_refl _) (Determinant.identity_ne l ne))
        (l.mul_zero _))) FiniteRatio.neg_zero),
    FiniteRatio.le_congr (equivalent_symm (equivalent_trans (FiniteRatio.abs_congr (exact c hc))
      (equivalent_trans (FiniteRatio.abs_neg _) (FiniteRatio.abs_congr
        (equivalent_trans (FiniteRatio.mul_congr (equivalent_refl _)
          (Determinant.identity_self l c)) (l.mul_one (value p y))))))) (equivalent_refl _)
      (h.abs_value_le_width k hy).left⟩

end Omega.RationalMatrix
