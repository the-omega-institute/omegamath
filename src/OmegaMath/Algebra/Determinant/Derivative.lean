/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Determinant.Adjugate

/-!
Omega original.

Apply a linear map to one row of a matrix, take the determinant, and sum over the rows. The result
is again a form in the rows, so it is a multiple of the determinant, and the factor is the trace of
the map. For the maps that move one entry of a row to another place this is the product of the
adjugate with the matrix. So a square matrix that sends a vector to zero has a determinant that
annihilates every entry of the vector.
-/

noncomputable section

@[expose] public section

namespace Omega.Determinant

open RangeMatrix (identity)
open Polynomial (Expr Variables)

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)

private def x (i : Nat) : Expr := .var i

/-- A map of rows that respects the relation of the ring and combinations of two rows. -/
structure LinearMap (L : (Nat → A) → Nat → A) : Prop where
  congr : ∀ {v w : Nat → A}, (∀ j, r.eqv (v j) (w j)) → ∀ j, r.eqv (L v j) (L w j)
  linear : ∀ (a : A) (v : Nat → A) (b : A) (w : Nat → A) (j : Nat),
    r.eqv (L (combination r a v b w) j) (combination r a (L v) b (L w) j)

/-- The sum over the listed rows of the values of `g` with the map `L` applied to one row. -/
def derivative (L : (Nat → A) → Nat → A) (g : List (Nat → A) → A) (l : List (Nat → A)) : A :=
  List.rec (motive := fun _ => (List (Nat → A) → A) → A) (fun _ => r.zero)
    (fun v l next g => r.add (g (.cons (L v) l)) (next (fun l => g (.cons v l)))) l g

variable {r} (law : r.Laws)
include law

private theorem derivative_congr (L : (Nat → A) → Nat → A) (l : List (Nat → A))
    {g h : List (Nat → A) → A} (same : ∀ k, r.eqv (g k) (h k)) :
    r.eqv (derivative r L g l) (derivative r L h l) :=
  List.rec (motive := fun l => ∀ g h : List (Nat → A) → A, (∀ k, r.eqv (g k) (h k)) →
      r.eqv (derivative r L g l) (derivative r L h l)) (fun _ _ _ => law.refl _)
    (fun v l ih _ _ same => law.add_congr (same (.cons (L v) l))
      (ih _ _ (fun k => same (.cons v k)))) l g h same

private theorem derivative_linear (L : (Nat → A) → Nat → A) (a b : A) (l : List (Nat → A))
    (g h : List (Nat → A) → A) :
    r.eqv (derivative r L (fun k => r.add (r.mul a (g k)) (r.mul b (h k))) l)
      (r.add (r.mul a (derivative r L g l)) (r.mul b (derivative r L h l))) :=
  List.rec (motive := fun l => ∀ g h : List (Nat → A) → A,
      r.eqv (derivative r L (fun k => r.add (r.mul a (g k)) (r.mul b (h k))) l)
        (r.add (r.mul a (derivative r L g l)) (r.mul b (derivative r L h l))))
    (fun _ _ => Polynomial.prove r law (.cons a (.cons b (.nil r))) .zero
      (((x 0).mul .zero).add ((x 1).mul .zero)) rfl)
    (fun v l ih g h => law.trans (law.add_congr (law.refl _)
        (ih (fun k => g (.cons v k)) (fun k => h (.cons v k))))
      (Polynomial.prove r law (.cons a (.cons b (.cons (g (.cons (L v) l))
          (.cons (h (.cons (L v) l)) (.cons (derivative r L (fun k => g (.cons v k)) l)
            (.cons (derivative r L (fun k => h (.cons v k)) l) (.nil r)))))))
        ((((x 0).mul (x 2)).add ((x 1).mul (x 3))).add (((x 0).mul (x 4)).add ((x 1).mul (x 5))))
        (((x 0).mul ((x 2).add (x 4))).add ((x 1).mul ((x 3).add (x 5)))) rfl)) l g h

private theorem derivative_zero (L : (Nat → A) → Nat → A) (l : List (Nat → A))
    {g : List (Nat → A) → A} (zero : ∀ k, r.eqv (g k) r.zero) :
    r.eqv (derivative r L g l) r.zero :=
  List.rec (motive := fun l => ∀ g : List (Nat → A) → A, (∀ k, r.eqv (g k) r.zero) →
      r.eqv (derivative r L g l) r.zero) (fun _ _ => law.refl _)
    (fun v l ih _ zero => law.trans (law.add_congr (zero (.cons (L v) l))
      (ih _ (fun k => zero (.cons v k)))) (law.add_zero _)) l g zero

/-- The sum of the values of a form with a linear map applied to one of the rows is a form. -/
theorem Form.derivative {L : (Nat → A) → Nat → A} (hL : LinearMap r L)
    {g : List (Nat → A) → A} (h : Form r g) : Form r (derivative r L g) :=
  ⟨fun p v w q same => List.rec (motive := fun p => ∀ g : List (Nat → A) → A, Form r g →
        r.eqv (Determinant.derivative r L g (p.append (.cons v q)))
          (Determinant.derivative r L g (p.append (.cons w q))))
      (fun _ h => law.add_congr (h.congr .nil _ _ q (hL.congr same))
        (derivative_congr law L q (fun k => h.congr .nil v w k same)))
      (fun u p ih _ h => law.add_congr (h.congr (.cons (L u) p) v w q same) (ih _ (h.cons r u)))
      p g h,
    fun p a v b w q => List.rec (motive := fun p => ∀ g : List (Nat → A) → A, Form r g →
        r.eqv (Determinant.derivative r L g (p.append (.cons (combination r a v b w) q)))
          (r.add (r.mul a (Determinant.derivative r L g (p.append (.cons v q))))
            (r.mul b (Determinant.derivative r L g (p.append (.cons w q))))))
      (fun g h => law.trans (law.add_congr
          (law.trans (h.congr .nil _ _ q (hL.linear a v b w)) (h.linear .nil a (L v) b (L w) q))
          (law.trans (derivative_congr law L q (fun k => h.linear .nil a v b w k))
            (derivative_linear law L a b q (fun k => g (.cons v k)) (fun k => g (.cons w k)))))
        (regroup a b _ _ _ _))
      (fun u p ih _ h => law.trans (law.add_congr (h.linear (.cons (L u) p) a v b w q)
          (ih _ (h.cons r u))) (regroup a b _ _ _ _)) p g h,
    fun p v q => List.rec (motive := fun p => ∀ g : List (Nat → A) → A, Form r g →
        r.eqv (Determinant.derivative r L g (p.append (.cons v (.cons v q)))) r.zero)
      (fun g h =>
        let X := g (.cons v (.cons (L v) q))
        law.trans (law.add_congr (h.swap r law (L v) v q) (law.add_congr (law.refl X)
            (derivative_zero law L q (fun k => h.alternating .nil v k))))
          (Polynomial.prove r law (.cons X (.nil r)) ((x 0).neg.add ((x 0).add .zero)) .zero rfl))
      (fun u p ih _ h => law.trans (law.add_congr (h.alternating (.cons (L u) p) v q)
        (ih _ (h.cons r u))) (law.add_zero _)) p g h⟩
where
  regroup (a b c d e f : A) : r.eqv
      (r.add (r.add (r.mul a c) (r.mul b d)) (r.add (r.mul a e) (r.mul b f)))
      (r.add (r.mul a (r.add c e)) (r.mul b (r.add d f))) :=
    Polynomial.prove r law (.cons a (.cons b (.cons c (.cons d (.cons e (.cons f (.nil r)))))))
      ((((x 0).mul (x 2)).add ((x 1).mul (x 3))).add (((x 0).mul (x 4)).add ((x 1).mul (x 5))))
      (((x 0).mul ((x 2).add (x 4))).add ((x 1).mul ((x 3).add (x 5)))) rfl

/-- The derivative at the rows of a matrix is the sum over `k` of the values with the map applied to
the row `k`. -/
theorem derivative_rowsFrom (L : (Nat → A) → Nat → A) (g : List (Nat → A) → A) (n a : Nat)
    (m : Nat → Nat → A) : r.eqv (derivative r L g (rowsFrom n a m))
      (sumFrom r n a (fun k => g (rowsFrom n a (replaceRow k (L (m k)) m)))) :=
  Nat.rec (motive := fun n => ∀ (a : Nat) (g : List (Nat → A) → A),
      r.eqv (derivative r L g (rowsFrom n a m))
        (sumFrom r n a (fun k => g (rowsFrom n a (replaceRow k (L (m k)) m)))))
    (fun _ _ => law.refl _)
    (fun n ih a g => law.add_congr
      (rel_of_eq law (congrArg g (rowsFrom_replace_head n a (L (m a)) m).symm))
      (law.trans (ih a.succ (fun k => g (.cons (m a) k)))
        (sumFrom_congr law n a.succ _ _ (fun k hk _ =>
          rel_of_eq law (congrArg g (rowsFrom_replace_tail n a k hk (L (m k)) m).symm))))) n a g

/-- The identity matrix with the row `k` replaced by `v` has the determinant `v k`. -/
theorem det_replaceRow_identity (n k : Nat) (hk : Nat.lt k n) (v : Nat → A) :
    r.eqv (det r n (replaceRow k v (identity r))) (v k) :=
  law.trans (det_replaceRow_eq_sum law n k hk v (identity r))
    (law.trans (sumFrom_congr law n Nat.zero _ (fun j => r.mul (v j) (identity r j k))
        (fun _ _ hj => law.mul_congr (law.refl _)
          (law.trans (det_replaceRow law n (identity r) (Nat.lt_of_lt_of_eq hj (Nat.zero_add _)) hk)
            (law.trans (law.mul_congr (det_identity law n) (law.refl _)) (law.one_mul _)))))
      (combine_identity law n Nat.zero k v (Nat.zero_le k)
        (Nat.lt_of_lt_of_eq hk (Nat.zero_add _).symm)))

/-- Let the first `n` entries of `L v` depend only on the first `n` entries of `v`. The sum over the
rows of the determinants with the linear map `L` applied to one row is the determinant times the
trace of `L`. -/
theorem sum_det_replaceRow {L : (Nat → A) → Nat → A} (hL : LinearMap r L) (n : Nat)
    (inside : ∀ v w : Nat → A, (∀ j, Nat.lt j n → r.eqv (v j) (w j)) →
      ∀ j, Nat.lt j n → r.eqv (L v j) (L w j)) (m : Nat → Nat → A) :
    r.eqv (sumFrom r n Nat.zero (fun k => det r n (replaceRow k (L (m k)) m)))
      (r.mul (det r n m) (sumFrom r n Nat.zero (fun k => L (identity r k) k))) :=
  let cut := fun i => combine r n Nat.zero (identity r) (m i)
  have cut_eq : ∀ i j, Nat.lt j n → r.eqv (cut i j) (m i j) := fun i j hj =>
    combine_identity law n Nat.zero j (m i) (Nat.zero_le j)
      (Nat.lt_of_lt_of_eq hj (Nat.zero_add _).symm)
  have entry : ∀ k i j, Nat.lt j n → r.eqv (replaceRow k (L (m k)) m i j)
      (replaceRow k (L (cut k)) cut i j) := fun k i j hj =>
    (Nat.lt_trichotomy k i).elim (fun h => unchanged cut_eq hj (fun e => Nat.lt_irrefl i
        (Eq.subst (motive := fun t => Nat.lt t i) e h)))
      (fun h => h.elim (fun e => Eq.subst (motive := fun t => r.eqv
            (replaceRow k (L (m k)) m t j) (replaceRow k (L (cut k)) cut t j)) e
          (law.trans (at_row (L (m k)) m) (law.trans (inside (m k) (cut k)
            (fun j hj => law.symm (cut_eq k j hj)) j hj) (law.symm (at_row (L (cut k)) cut)))))
        (fun h => unchanged cut_eq hj (fun e => Nat.lt_irrefl i
          (Eq.subst (motive := Nat.lt i) e h))))
  have form := (minor_form r law n Nat.zero).derivative law hL
  law.trans (sumFrom_congr law n Nat.zero _ _ (fun k _ _ =>
      det_congr law n (fun i j _ hj => entry k i j hj)))
    (law.trans (law.symm (derivative_rowsFrom law L (minor r n Nat.zero) n Nat.zero cut))
      (law.trans (form.unique law n Nat.zero Nat.zero m) (law.mul_congr (law.refl _)
        (law.trans (derivative_rowsFrom law L (minor r n Nat.zero) n Nat.zero (identity r))
          (sumFrom_congr law n Nat.zero _ _ (fun k _ hk =>
            det_replaceRow_identity law n k
              (Nat.lt_of_lt_of_eq hk (Nat.zero_add _)) (L (identity r k))))))))
where
  at_row {k j : Nat} (v : Nat → A) (m : Nat → Nat → A) :
      r.eqv (replaceRow k v m k j) (v j) :=
    rel_of_eq law (congrArg (fun u => u j) (replaceRow_self k v m))
  unchanged {m cut : Nat → Nat → A} {v w : Nat → A} {k i j : Nat}
      (same : ∀ i j, Nat.lt j n → r.eqv (cut i j) (m i j)) (hj : Nat.lt j n)
      (h : Not (Eq k i)) : r.eqv (replaceRow k v m i j) (replaceRow k w cut i j) :=
    law.trans (rel_of_eq law (congrArg (fun u => u j) (replaceRow_ne v m h)))
      (law.trans (law.symm (same i j hj))
        (rel_of_eq law (congrArg (fun u => u j) (replaceRow_ne w cut h).symm)))

/-- A factor of the row put at one place is a factor of the determinant. -/
theorem det_replaceRow_mul (n k : Nat) (hk : Nat.lt k n) (a : A) (v : Nat → A)
    (m : Nat → Nat → A) : r.eqv (det r n (replaceRow k (fun j => r.mul a (v j)) m))
      (r.mul a (det r n (replaceRow k v m))) :=
  let ⟨p, q, place⟩ := rowsFrom_replace n Nat.zero k (Nat.zero_le k)
      (Nat.lt_of_lt_of_eq hk (Nat.zero_add _).symm) m
  let g := minor r n Nat.zero
  have form := minor_form r law n Nat.zero
  law.trans (rel_of_eq law (congrArg g (place (fun j => r.mul a (v j)))))
    (law.trans (form.congr p _ (combination r a v r.zero v) q (fun j =>
        Polynomial.prove r law (.cons a (.cons (v j) (.nil r))) ((x 0).mul (x 1))
          (((x 0).mul (x 1)).add (Expr.zero.mul (x 1))) rfl))
      (law.trans (form.linear p a v r.zero v q)
        (law.trans (Polynomial.prove r law (.cons a (.cons (g (p.append (.cons v q))) (.nil r)))
            (((x 0).mul (x 1)).add (Expr.zero.mul (x 1))) ((x 0).mul (x 1)) rfl)
          (law.mul_congr (law.refl a) (rel_of_eq law (congrArg g (place v).symm))))))

/-- The product of the adjugate and the matrix is the determinant times the identity matrix. -/
theorem adjugate_product (n : Nat) (m : Nat → Nat → A) (i : Nat) {j : Nat} (hj : Nat.lt j n) :
    r.eqv (RangeMatrix.product r n (adjugate r n m) m i j)
      (r.mul (det r n m) (identity r i j)) :=
  let L : (Nat → A) → Nat → A := fun v b => r.mul (v j) (identity r i b)
  have hL : LinearMap r L := ⟨fun same _ => law.mul_congr (same j) (law.refl _),
    fun a v b w k => Polynomial.prove r law (.cons a (.cons (v j) (.cons b (.cons (w j)
        (.cons (identity r i k) (.nil r))))))
      ((((x 0).mul (x 1)).add ((x 2).mul (x 3))).mul (x 4))
      (((x 0).mul ((x 1).mul (x 4))).add ((x 2).mul ((x 3).mul (x 4)))) rfl⟩
  law.trans (law.symm (sumFrom_eq_sumRange law n (fun k => r.mul (adjugate r n m i k) (m k j))))
    (law.trans (sumFrom_congr law n Nat.zero _ _ (fun k _ hk =>
        law.trans (law.mul_comm _ _) (law.symm (det_replaceRow_mul law n k
          (Nat.lt_of_lt_of_eq hk (Nat.zero_add _))
          (m k j) (identity r i) m))))
      (law.trans (sum_det_replaceRow law hL n
          (fun _ _ same _ _ => law.mul_congr (same j hj) (law.refl _)) m)
        (law.mul_congr (law.refl _) (law.trans (sumFrom_single law n Nat.zero j
            (fun k => r.mul (identity r k j) (identity r i k)) (Nat.zero_le j)
                (Nat.lt_of_lt_of_eq hj (Nat.zero_add _).symm)
            (fun _ h => law.trans (law.mul_congr (identity_ne law h) (law.refl _))
              (law.zero_mul _)))
          (law.trans (law.mul_congr (identity_self law j) (law.refl _)) (law.one_mul _))))))

end Omega.Determinant
