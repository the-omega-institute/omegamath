/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Matrix.OrthogonalResolution
import OmegaInit.Data.List.Lemmas
import OmegaInit.Data.Nat.Basic

/-!
Omega original.

Orthogonal vectors from a projection, over a field with a Boolean test for zero. Let `R` be a matrix
with `R R = R` that is symmetric for the weights `w`. The program goes through the columns. If the
diagonal entry of the current column is not zero, it writes down the column and subtracts from `R`
the projection to this column. If only the zero vector has the inner product zero with itself, then
the vectors written down are pairwise orthogonal and `R` is the sum of the projections to them.
-/

noncomputable section

@[expose] public section

namespace Omega.RangeMatrix

open Polynomial (Variables prove e0 e1 e2 e3 e4 e5)

variable {A : Type} {relation : A → A → Prop}

/-- Only vectors that vanish at the first `n` places have the inner product zero with themselves. -/
def IsDefinite (r : CommRingOps A relation) (n : Nat) (w : Nat → A) : Prop :=
  ∀ v : Nat → A, r.eqv (weightedDot r n w v v) r.zero → ∀ i, Nat.lt i n → r.eqv (v i) r.zero

section Program

variable {f : FieldOps A relation} (t : f.ring.toCommSemiringOps.ZeroTest) (w : Nat → A)

/-- The inverse of the product of `w k` and the entry of `R` at the place `k`, `k`. -/
def columnScale (R : Nat → Nat → A) (k : Nat) : A := f.inv (f.ring.mul (w k) (R k k))

/-- The matrix `R` minus the projection to its column `k`. -/
def removeColumn (R : Nat → Nat → A) (k i l : Nat) : A :=
  t.reduce (f.ring.sub (R i l)
    (f.ring.mul (columnScale (f := f) w R k) (f.ring.mul (R i k) (f.ring.mul (w l) (R l k)))))

/-- The vectors that the program writes down, when it goes through the columns `n - 1`, ..., `0` of
the matrix. Each one comes with the inverse of its inner product with itself. -/
def orthogonalColumns (n : Nat) : (Nat → Nat → A) → List (ScaledVector A) :=
  Nat.rec (motive := fun _ => (Nat → Nat → A) → List (ScaledVector A)) (fun _ => List.nil)
    (fun k rest R => cond (t.isZero (R k k)) (rest R)
      (List.cons ⟨fun i => R i k, columnScale (f := f) w R k⟩ (rest (removeColumn t w R k)))) n

end Program

section Ring

variable {r : CommRingOps A relation} (law : r.Laws) {n : Nat} {w : Nat → A} {R : Nat → Nat → A}
variable (sym : SymmetricFor r n w R)
variable (idem : ∀ i j, Nat.lt i n → Nat.lt j n → r.eqv (product r n R R i j) (R i j))
include law sym idem

/-- The inner products of the columns of a symmetric projection are its entries times the
weights. -/
theorem weightedDot_columns {j l : Nat} (hj : Nat.lt j n) (hl : Nat.lt l n) :
    r.eqv (weightedDot r n w (fun i => R i j) (fun i => R i l)) (r.mul (w j) (R j l)) :=
  law.trans (law.toCommSemiringLaws.sum_congr n (fun i hi =>
      law.trans (law.symm (law.mul_assoc (w i) (R i j) (R i l)))
        (law.trans (law.mul_congr (sym i j hi hj) (law.refl (R i l)))
          (law.mul_assoc (w j) (R j i) (R i l)))))
    (law.trans (RangeBilinear.sum_mul_left r law (w j) (fun i => r.mul (R j i) (R i l)) n)
      (law.mul_congr (law.refl _) (idem j l hj hl)))

end Ring

section Step

variable {f : FieldOps A relation} (t : f.ring.toCommSemiringOps.ZeroTest) (law : f.Laws)
variable {n : Nat} {w : Nat → A} {R : Nat → Nat → A}
variable (sym : SymmetricFor f.ring n w R)
variable (idem : ∀ i j, Nat.lt i n → Nat.lt j n → f.ring.eqv (product f.ring n R R i j) (R i j))

omit law in
/-- The entries after the subtraction of the projection to column `k`. -/
theorem removeColumn_eqv (R : Nat → Nat → A) (k i l : Nat) :
    f.ring.eqv (removeColumn t w R k i l) (f.ring.sub (R i l)
      (f.ring.mul (columnScale (f := f) w R k)
        (f.ring.mul (R i k) (f.ring.mul (w l) (R l k))))) := t.reduce_eqv _

include law sym in
/-- The subtraction of the projection to a column keeps the symmetry. -/
theorem symmetricFor_removeColumn (k : Nat) :
    SymmetricFor f.ring n w (removeColumn t w R k) := fun i j hi hj =>
  let r := f.ring
  have R' := law.ring
  let c := columnScale (f := f) w R k
  R'.trans (R'.mul_congr (R'.refl (w i)) (removeColumn_eqv t R k i j))
    (R'.trans (prove r R' (.cons (w i) (.cons (R i j) (.cons c (.cons (R i k)
          (.cons (r.mul (w j) (R j k)) (.nil r))))))
        (e0.mul (e1.sub (e2.mul (e3.mul e4)))) ((e0.mul e1).sub (e2.mul ((e0.mul e3).mul e4))) rfl)
      (R'.trans (R'.sub_congr (sym i j hi hj) (R'.refl _))
        (R'.trans (prove r R' (.cons (w j) (.cons (R j i) (.cons c (.cons (R j k)
              (.cons (r.mul (w i) (R i k)) (.nil r))))))
            ((e0.mul e1).sub (e2.mul (e4.mul (e0.mul e3))))
            (e0.mul (e1.sub (e2.mul (e3.mul e4)))) rfl)
          (R'.mul_congr (R'.refl (w j)) (R'.symm (removeColumn_eqv t R k j i))))))

include law sym idem

variable {k : Nat} (hk : Nat.lt k n)
variable (unit : f.ring.eqv (f.ring.mul (columnScale (f := f) w R k) (f.ring.mul (w k) (R k k)))
  f.ring.one)
include hk unit

/-- After the subtraction the matrix sends column `k` to zero. -/
theorem removeColumn_apply_column {i : Nat} (hi : Nat.lt i n) :
    f.ring.eqv (apply f.ring n (removeColumn t w R k) (fun p => R p k) i) f.ring.zero :=
  let r := f.ring
  have R' := law.ring
  let c := columnScale (f := f) w R k
  let d := r.mul c (R i k)
  R'.trans (RangeRing.sum_congr r R' _ _ (fun p => R'.trans
      (R'.mul_congr (removeColumn_eqv t R k i p) (R'.refl (R p k)))
      (prove r R' (.cons (R i p) (.cons c (.cons (R i k) (.cons (w p) (.cons (R p k) (.nil r))))))
        ((e0.sub (e1.mul (e2.mul (e3.mul e4)))).mul e4)
        ((e0.mul e4).sub ((e1.mul e2).mul (e3.mul (e4.mul e4)))) rfl)) n)
    (R'.trans (RangeRing.sum_sub r R' (fun p => r.mul (R i p) (R p k))
        (fun p => r.mul d (r.mul (w p) (r.mul (R p k) (R p k)))) n)
      (R'.sub_eq_zero_iff.mpr (R'.trans (idem i k hi hk) (R'.symm
        (R'.trans (RangeBilinear.sum_mul_left r R' d
            (fun p => r.mul (w p) (r.mul (R p k) (R p k))) n)
          (R'.trans (R'.mul_congr (R'.refl d) (weightedDot_columns R' sym idem hk hk))
            (R'.trans (prove r R' (.cons c (.cons (R i k) (.cons (r.mul (w k) (R k k)) (.nil r))))
                ((e0.mul e1).mul e2) ((e0.mul e2).mul e1) rfl)
              (R'.trans (R'.mul_congr unit (R'.refl (R i k))) (R'.one_mul _)))))))))

/-- After the subtraction the matrix is a projection again. -/
theorem removeColumn_idempotent {i l : Nat} (hi : Nat.lt i n) (hl : Nat.lt l n) :
    f.ring.eqv (product f.ring n (removeColumn t w R k) (removeColumn t w R k) i l)
      (removeColumn t w R k i l) :=
  let r := f.ring
  have R' := law.ring
  let c := columnScale (f := f) w R k
  let S := removeColumn t w R k
  let g := r.mul c (r.mul (w l) (R l k))
  have first : r.eqv (product r n S S i l) (product r n S R i l) :=
    R'.trans (RangeRing.sum_congr r R' _ _ (fun p => R'.trans
        (R'.mul_congr (R'.refl (S i p)) (removeColumn_eqv t R k p l))
        (prove r R' (.cons (S i p) (.cons (R p l) (.cons c (.cons (R p k)
            (.cons (r.mul (w l) (R l k)) (.nil r))))))
          (e0.mul (e1.sub (e2.mul (e3.mul e4))))
          ((e0.mul e1).sub ((e2.mul e4).mul (e0.mul e3))) rfl)) n)
      (R'.trans (RangeRing.sum_sub r R' (fun p => r.mul (S i p) (R p l))
          (fun p => r.mul g (r.mul (S i p) (R p k))) n)
        (R'.trans (R'.sub_congr (b := product r n S R i l) (d := r.zero) (R'.refl _)
            (R'.trans (RangeBilinear.sum_mul_left r R' g (fun p => r.mul (S i p) (R p k)) n)
              (R'.trans (R'.mul_congr (R'.refl g)
                (removeColumn_apply_column t law sym idem hk unit hi)) (R'.mul_zero g))))
          (prove r R' (.cons (product r n S R i l) (.nil r)) (e0.sub .zero) e0 rfl)))
  have second : r.eqv (product r n S R i l) (S i l) :=
    R'.trans (RangeRing.sum_congr r R' _ _ (fun p => R'.trans
        (R'.mul_congr (removeColumn_eqv t R k i p) (R'.refl (R p l)))
        (prove r R' (.cons (R i p) (.cons c (.cons (R i k) (.cons (w p) (.cons (R p k)
            (.cons (R p l) (.nil r)))))))
          ((e0.sub (e1.mul (e2.mul (e3.mul e4)))).mul e5)
          ((e0.mul e5).sub ((e1.mul e2).mul (e3.mul (e4.mul e5)))) rfl)) n)
      (R'.trans (RangeRing.sum_sub r R' (fun p => r.mul (R i p) (R p l))
          (fun p => r.mul (r.mul c (R i k)) (r.mul (w p) (r.mul (R p k) (R p l)))) n)
        (R'.trans (R'.sub_congr (idem i l hi hl) (R'.trans
            (RangeBilinear.sum_mul_left r R' (r.mul c (R i k))
              (fun p => r.mul (w p) (r.mul (R p k) (R p l))) n)
            (R'.trans (R'.mul_congr (R'.refl _) (R'.trans (weightedDot_columns R' sym idem hk hl)
                (sym k l hk hl))) (R'.mul_assoc c (R i k) _))))
          (R'.symm (removeColumn_eqv t R k i l))))
  R'.trans first second

omit idem in
/-- After the subtraction column `k` is zero, and a column that was zero is zero again. -/
theorem removeColumn_zero {i l : Nat} (hi : Nat.lt i n) (hl : Nat.lt l n)
    (h : Or (Eq l k) (∀ i, Nat.lt i n → f.ring.eqv (R i l) f.ring.zero)) :
    f.ring.eqv (removeColumn t w R k i l) f.ring.zero :=
  let r := f.ring
  have R' := law.ring
  let c := columnScale (f := f) w R k
  R'.trans (removeColumn_eqv t R k i l) (h.elim
    (fun e => Eq.subst (motive := fun l => r.eqv (r.sub (R i l)
        (r.mul c (r.mul (R i k) (r.mul (w l) (R l k))))) r.zero) e.symm
      (R'.sub_eq_zero_iff.mpr (R'.symm (R'.trans
        (prove r R' (.cons c (.cons (R i k) (.cons (r.mul (w k) (R k k)) (.nil r))))
          (e0.mul (e1.mul e2)) ((e0.mul e2).mul e1) rfl)
        (R'.trans (R'.mul_congr unit (R'.refl (R i k))) (R'.one_mul _))))))
    (fun h =>
      have other : r.eqv (r.mul (w l) (R l k)) r.zero :=
        R'.trans (sym l k hl hk) (R'.trans (R'.mul_congr (R'.refl _) (h k hk)) (R'.mul_zero _))
      R'.trans (R'.sub_congr (h i hi) (R'.mul_congr (R'.refl c)
          (R'.mul_congr (R'.refl (R i k)) other)))
        (prove r R' (.cons c (.cons (R i k) (.nil r)))
          (Polynomial.Expr.zero.sub (e0.mul (e1.mul .zero))) .zero rfl)))

end Step

section Result

variable {f : FieldOps A relation} (t : f.ring.toCommSemiringOps.ZeroTest) (law : f.Laws)
variable {n : Nat} {w : Nat → A} (definite : IsDefinite f.ring n w)
include law definite

/-- The vectors that the program writes down for a symmetric projection whose columns from `k` on
are zero resolve this projection. -/
theorem isOrthogonalResolution_columns_of_le (k : Nat) (le : Nat.le k n) (R : Nat → Nat → A)
    (sym : SymmetricFor f.ring n w R)
    (idem : ∀ i j, Nat.lt i n → Nat.lt j n → f.ring.eqv (product f.ring n R R i j) (R i j))
    (zero : ∀ i l, Nat.lt i n → Nat.lt l n → Nat.le k l → f.ring.eqv (R i l) f.ring.zero) :
    IsOrthogonalResolution f.ring n w R (orthogonalColumns t w k R) :=
  let r := f.ring
  have R' := law.ring
  let Spec : Nat → Prop := fun k => Nat.le k n → ∀ R : Nat → Nat → A, SymmetricFor r n w R →
    (∀ i j, Nat.lt i n → Nat.lt j n → r.eqv (product r n R R i j) (R i j)) →
    (∀ i l, Nat.lt i n → Nat.lt l n → Nat.le k l → r.eqv (R i l) r.zero) →
      IsOrthogonalResolution r n w R (orthogonalColumns t w k R)
  Nat.rec (motive := Spec)
    (fun _ _ _ _ zero => ⟨List.Pairwise.nil, fun _ h => False.elim (List.not_mem_nil h),
      fun i j hi hj => zero i j hi hj (Nat.zero_le j)⟩)
    (fun k ih hk R sym idem zero =>
      let v : Nat → A := fun i => R i k
      let c := columnScale (f := f) w R k
      let S := removeColumn t w R k
      have norm := weightedDot_columns R' sym idem hk hk
      Bool.rec (motive := fun b => Eq (t.isZero (R k k)) b → IsOrthogonalResolution r n w R
          (cond b (orthogonalColumns t w k R)
            (List.cons ⟨v, c⟩ (orthogonalColumns t w k S))))
        (fun e =>
          have ne : Not (r.eqv (R k k) r.zero) := fun z =>
            Bool.ne_true_of_eq_false e ((t.isZero_iff _).mpr z)
          have unit : r.eqv (r.mul c (r.mul (w k) (R k k))) r.one :=
            R'.trans (R'.mul_comm _ _) (law.mul_inv (fun z =>
              ne (definite v (R'.trans norm z) k hk)))
          have rest := ih (Nat.le_of_lt hk) S (symmetricFor_removeColumn t law sym k)
            (fun _ _ hi hj => removeColumn_idempotent t law sym idem hk unit hi hj)
            (fun _ l hi hl kl => removeColumn_zero t law sym hk unit hi hl
              ((Nat.eq_or_lt_of_le kl).elim (fun e => Or.inl e.symm)
                (fun lt => Or.inr (fun i hi => zero i l hi hl lt))))
          ⟨List.Pairwise.cons (a := ScaledVector.mk v c) (fun (u : ScaledVector A) hu =>
              -- `⟨v, u⟩ = ⟨v, S u⟩ = ⟨S v, u⟩ = 0`
              R'.trans (weightedDot_congr R' (fun _ _ => R'.refl _) (fun _ hi =>
                  R'.symm (rest.apply_member R' hu hi)))
                (R'.trans (SymmetricFor.weightedDot_apply R'
                    (symmetricFor_removeColumn t law sym k) v u.vector)
                  (R'.trans (weightedDot_comm R' n w (apply r n S v) u.vector)
                    (weightedDot_eq_zero R' (fun _ hi =>
                      removeColumn_apply_column t law sym idem hk unit hi))))) rest.orthogonal,
            fun u hu => (List.mem_cons.mp hu).elim
              (fun e => Eq.subst (motive := fun u : ScaledVector A =>
                  r.eqv (r.mul u.scale (weightedDot r n w u.vector u.vector)) r.one) e.symm
                (R'.trans (R'.mul_congr (R'.refl c) norm) unit)) (rest.unit u),
            fun i l hi hl => R'.trans
              (prove r R' (.cons (R i l) (.cons (r.mul c (r.mul (R i k) (r.mul (w l) (R l k))))
                (.nil r))) e0 (e1.add (e0.sub e1)) rfl)
              (R'.add_congr (R'.refl _) (R'.trans (R'.symm (removeColumn_eqv t R k i l))
                (rest.resolves i l hi hl)))⟩)
        (fun e =>
          have z : r.eqv (R k k) r.zero := (t.isZero_iff _).mp e
          ih (Nat.le_of_lt hk) R sym idem (fun i l hi hl kl => (Nat.eq_or_lt_of_le kl).elim
            (fun e => Eq.subst (motive := fun l => r.eqv (R i l) r.zero) e
              (definite v (R'.trans norm (R'.trans (R'.mul_congr (R'.refl _) z)
                (R'.mul_zero _))) i hi))
            (fun lt => zero i l hi hl lt)))
        (t.isZero (R k k)) rfl) k le R sym idem zero

/-- **Orthogonal vectors from a projection.** Over a field with a Boolean test for zero, let only
the zero vector have the inner product zero with itself. For a matrix `R` with `R R = R` that is
symmetric for the weights, the program writes down pairwise orthogonal vectors, and `R` is the sum
of the projections to them. -/
theorem isOrthogonalResolution_columns {R : Nat → Nat → A} (sym : SymmetricFor f.ring n w R)
    (idem : ∀ i j, Nat.lt i n → Nat.lt j n → f.ring.eqv (product f.ring n R R i j) (R i j)) :
    IsOrthogonalResolution f.ring n w R (orthogonalColumns t w n R) :=
  isOrthogonalResolution_columns_of_le t law definite n (Nat.le_refl n) R sym idem
    (fun _ _ _ hl le => False.elim (Nat.lt_irrefl n (Nat.lt_of_le_of_lt le hl)))

end Result

end Omega.RangeMatrix
