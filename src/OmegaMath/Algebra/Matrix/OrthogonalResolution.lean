/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.BigOperators.ListSum
public import OmegaMath.Algebra.Matrix.WeightedProduct
import OmegaInit.Data.List.Lemmas
import OmegaInit.Data.List.Pairwise

/-!
Omega original.

Resolutions of a matrix by pairwise orthogonal vectors. A list of vectors `v` with numbers `c`
resolves the matrix `M` for the weights `w` if the vectors are pairwise orthogonal, `c` is the
inverse of the inner product of `v` with itself, and `M` is the sum of the matrices with the entries
`c v i w j v j`. Then `M` keeps each vector of the list, and the number of vectors is the trace of
`M`. If `M` is the identity matrix, every vector is a combination of the vectors of the list.
-/

noncomputable section

@[expose] public section

namespace Omega.RangeMatrix

open CoeffList (sumOver sumOver_congr sumOver_mul_left sumOver_sum sumOver_one sumOver_append
  sumOver_eq_zero sumOver_add map_sumOver)
open Polynomial (Variables prove e0 e1 e2 e3 e4)
open Determinant (ScalesBy)

/-- A vector together with the inverse of its inner product with itself. -/
structure ScaledVector (A : Type) where
  vector : Nat → A
  scale : A

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)

/-- The vectors of the list `L` are pairwise orthogonal for the weights `w`, the number of each one
is the inverse of the inner product with itself, and the matrix `M` is the sum of the matrices with
the entries `c v i w j v j`. -/
structure IsOrthogonalResolution (n : Nat) (w : Nat → A) (M : Nat → Nat → A)
    (L : List (ScaledVector A)) : Prop where
  orthogonal : List.Pairwise (fun u v : ScaledVector A =>
    r.eqv (weightedDot r n w u.vector v.vector) r.zero) L
  unit : ∀ v : ScaledVector A, List.Mem v L →
    r.eqv (r.mul v.scale (weightedDot r n w v.vector v.vector)) r.one
  resolves : ∀ i j, Nat.lt i n → Nat.lt j n → r.eqv (M i j)
    (sumOver r L (fun v => r.mul v.scale (r.mul (v.vector i) (r.mul (w j) (v.vector j)))))

variable {r} (law : r.Laws)
include law

/-- If a matrix is the sum of the matrices with the entries `c v i w j v j` over a list, then its
product with a vector `u` is the combination of the vectors `v` with the coefficients `c ⟨v, u⟩`. -/
theorem apply_eq_sumOver {n : Nat} {w : Nat → A} {M : Nat → Nat → A} {L : List (ScaledVector A)}
    (h : ∀ i j, Nat.lt i n → Nat.lt j n → r.eqv (M i j)
      (sumOver r L (fun v => r.mul v.scale (r.mul (v.vector i) (r.mul (w j) (v.vector j))))))
    (u : Nat → A) {i : Nat} (hi : Nat.lt i n) : r.eqv (apply r n M u i) (sumOver r L (fun v =>
      r.mul (r.mul v.scale (weightedDot r n w v.vector u)) (v.vector i))) :=
  let l := law.toCommSemiringLaws
  law.trans (l.sum_congr n (fun j hj => law.trans
      (law.mul_congr (h i j hi hj) (law.refl (u j)))
      (law.symm (CoeffList.sumOver_mul_right law L (fun v : ScaledVector A =>
        r.mul v.scale (r.mul (v.vector i) (r.mul (w j) (v.vector j)))) (u j)))))
    (law.trans (law.symm (sumOver_sum law L (fun (v : ScaledVector A) j =>
        r.mul (r.mul v.scale (r.mul (v.vector i) (r.mul (w j) (v.vector j)))) (u j)) n))
      (sumOver_congr law (fun v _ => law.trans
        (RangeRing.sum_congr r law _ _ (fun j => prove r law
          (.cons v.scale (.cons (v.vector i) (.cons (w j) (.cons (v.vector j)
            (.cons (u j) (.nil r))))))
          ((e0.mul (e1.mul (e2.mul e3))).mul e4)
          ((e0.mul e1).mul (e2.mul (e3.mul e4))) rfl) n)
        (law.trans (RangeBilinear.sum_mul_left r law (r.mul v.scale (v.vector i))
            (fun j => r.mul (w j) (r.mul (v.vector j) (u j))) n)
          (prove r law (.cons v.scale (.cons (v.vector i)
              (.cons (weightedDot r n w v.vector u) (.nil r))))
            ((e0.mul e1).mul e2) ((e0.mul e2).mul e1) rfl)))))

namespace IsOrthogonalResolution

variable {n : Nat} {w : Nat → A} {M : Nat → Nat → A} {L : List (ScaledVector A)}

/-- The matrix keeps each vector of the list. -/
theorem apply_member (h : IsOrthogonalResolution r n w M L) {v : ScaledVector A}
    (hv : List.Mem v L) {i : Nat} (hi : Nat.lt i n) :
    r.eqv (apply r n M v.vector i) (v.vector i) :=
  let l := law.toCommSemiringLaws
  let term : ScaledVector A → ScaledVector A → A := fun u v =>
    r.mul (r.mul u.scale (weightedDot r n w u.vector v.vector)) (u.vector i)
  have pairs : List.Pairwise (fun u v => And (r.eqv (term u v) r.zero)
      (r.eqv (term v u) r.zero)) L :=
    List.Pairwise.imp (fun {u v} (e : r.eqv (weightedDot r n w u.vector v.vector) r.zero) =>
      ⟨l.mul_of_left_zero (l.mul_of_right_zero _ e) _,
        l.mul_of_left_zero (l.mul_of_right_zero _
          (law.trans (weightedDot_comm law n w v.vector u.vector) e)) _⟩) h.orthogonal
  law.trans (apply_eq_sumOver law h.resolves v.vector hi)
    (law.trans (CoeffList.sumOver_single law (g := term) pairs hv)
      (law.trans (law.mul_congr (h.unit v hv) (law.refl _)) (law.one_mul _)))

/-- A matrix `m` whose product with `M` is `y M` multiplies each vector of the list by `y`. -/
theorem scales_member (h : IsOrthogonalResolution r n w M L) {m : Nat → Nat → A} {y : A}
    (scales : ∀ i j, Nat.lt i n → Nat.lt j n → r.eqv (product r n m M i j) (r.mul y (M i j)))
    {v : ScaledVector A} (hv : List.Mem v L) : ScalesBy r n m y v.vector := fun i hi =>
  let V : Nat → Nat → A := fun k _ => v.vector k
  have keep : ∀ k, Nat.lt k n → r.eqv (v.vector k) (product r n M V k Nat.zero) := fun _ hk =>
    law.symm (h.apply_member law hv hk)
  law.trans (product_congr_of_lt law n (i := i) (j := Nat.zero) (M := m) (M' := m) (N := V)
      (N' := product r n M V) (fun _ _ => law.refl _) keep)
    (law.trans (law.symm (product_assoc r law n m M V i Nat.zero))
      (law.trans (product_congr_of_lt law n (M' := fun i j => r.mul y (M i j)) (N' := V)
          (fun k hk => scales i k hi hk) (fun _ _ => law.refl _))
        (law.trans (smul_product law n y M V i Nat.zero)
          (law.mul_congr (law.refl y) (law.symm (keep i hi))))))

/-- The trace of the matrix is the number of vectors. -/
theorem trace_eq (h : IsOrthogonalResolution r n w M L) :
    r.eqv (trace r n M) (r.toCommSemiringOps.nsmul L.length r.one) :=
  law.trans (law.toCommSemiringLaws.sum_congr n (fun i hi => h.resolves i i hi hi))
    (law.trans (law.symm (sumOver_sum law L (fun (v : ScaledVector A) i =>
        r.mul v.scale (r.mul (v.vector i) (r.mul (w i) (v.vector i)))) n))
      (law.trans (sumOver_congr law (fun v hv => law.trans
          (RangeRing.sum_congr r law _ _ (fun i => prove r law
            (.cons v.scale (.cons (v.vector i) (.cons (w i) (.nil r))))
            (e0.mul (e1.mul (e2.mul e1))) (e0.mul (e2.mul (e1.mul e1))) rfl) n)
          (law.trans (RangeBilinear.sum_mul_left r law v.scale
              (fun i => r.mul (w i) (r.mul (v.vector i) (v.vector i))) n) (h.unit v hv))))
        (sumOver_one law L)))

/-- Two resolutions whose vectors are orthogonal to each other, one after the other, resolve the sum
of the two matrices. -/
theorem append {M' : Nat → Nat → A} {L' : List (ScaledVector A)}
    (h : IsOrthogonalResolution r n w M L) (h' : IsOrthogonalResolution r n w M' L')
    (cross : ∀ u v : ScaledVector A, List.Mem u L → List.Mem v L' →
      r.eqv (weightedDot r n w u.vector v.vector) r.zero) :
    IsOrthogonalResolution r n w (fun i j => r.add (M i j) (M' i j)) (List.append L L') where
  orthogonal := List.pairwise_append.mpr ⟨h.orthogonal, h'.orthogonal, fun u hu v hv =>
    cross u v hu hv⟩
  unit := fun v hv => (List.mem_append.mp hv).elim (h.unit v) (h'.unit v)
  resolves := fun i j hi hj => law.trans
    (law.add_congr (h.resolves i j hi hj) (h'.resolves i j hi hj))
    (law.symm (sumOver_append law L L' _))

omit law in
/-- A resolution of a matrix resolves every equal matrix. -/
theorem congr (law : r.Laws) {M' : Nat → Nat → A} (h : IsOrthogonalResolution r n w M L)
    (e : ∀ i j, Nat.lt i n → Nat.lt j n → r.eqv (M' i j) (M i j)) :
    IsOrthogonalResolution r n w M' L :=
  ⟨h.orthogonal, h.unit, fun i j hi hj => law.trans (e i j hi hj) (h.resolves i j hi hj)⟩

/-! ### Resolutions of the identity matrix -/

/-- **Combinations.** If the vectors of a list resolve the identity matrix, then every vector `u` is
the combination of the vectors `v` of the list with the coefficients `c ⟨v, u⟩`. -/
theorem combination (h : IsOrthogonalResolution r n w (identity r) L) (u : Nat → A) {i : Nat}
    (hi : Nat.lt i n) : r.eqv (u i) (sumOver r L (fun v =>
      r.mul (r.mul v.scale (weightedDot r n w v.vector u)) (v.vector i))) :=
  law.trans (law.symm (Determinant.identity_product law n (fun k _ => u k) hi Nat.zero))
    (apply_eq_sumOver law h.resolves u hi)

/-- The inner product of two vectors in the coordinates of a resolution of the identity matrix. -/
theorem weightedDot_eq (h : IsOrthogonalResolution r n w (identity r) L) (u u' : Nat → A) :
    r.eqv (weightedDot r n w u u') (sumOver r L (fun v => r.mul v.scale
      (r.mul (weightedDot r n w v.vector u) (weightedDot r n w v.vector u')))) :=
  let D := weightedDot r n w
  let l := law.toCommSemiringLaws
  law.trans (l.sum_congr n (fun i hi => law.trans
      (law.mul_congr (law.refl (w i)) (law.mul_congr (h.combination law u hi) (law.refl (u' i))))
      (law.trans (prove r law (.cons (w i) (.cons (sumOver r L (fun v =>
            r.mul (r.mul v.scale (D v.vector u)) (v.vector i))) (.cons (u' i) (.nil r))))
          (e0.mul (e1.mul e2)) (e1.mul (e0.mul e2)) rfl)
        (law.symm (CoeffList.sumOver_mul_right law L (fun v : ScaledVector A =>
          r.mul (r.mul v.scale (D v.vector u)) (v.vector i)) (r.mul (w i) (u' i)))))))
    (law.trans (law.symm (sumOver_sum law L (fun (v : ScaledVector A) i => r.mul
        (r.mul (r.mul v.scale (D v.vector u)) (v.vector i)) (r.mul (w i) (u' i))) n))
      (sumOver_congr law (fun v _ => law.trans
        (RangeRing.sum_congr r law _ _ (fun i => prove r law
          (.cons (r.mul v.scale (D v.vector u)) (.cons (v.vector i) (.cons (w i)
            (.cons (u' i) (.nil r)))))
          ((e0.mul e1).mul (e2.mul e3)) (e0.mul (e2.mul (e1.mul e3))) rfl) n)
        (law.trans (RangeBilinear.sum_mul_left r law (r.mul v.scale (D v.vector u))
            (fun i => r.mul (w i) (r.mul (v.vector i) (u' i))) n)
          (law.mul_assoc _ _ _)))))

omit law in
/-- A homomorphism maps a resolution to a resolution. -/
theorem map {B : Type} {relation' : B → B → Prop} {s : CommRingOps B relation'} (lawS : s.Laws)
    {f : A → B} (hf : r.toCommSemiringOps.IsHom s.toCommSemiringOps f) {w' : Nat → B}
    (hw : ∀ i, Nat.lt i n → s.eqv (f (w i)) (w' i)) (h : IsOrthogonalResolution r n w M L) :
    IsOrthogonalResolution s n w' (fun i j => f (M i j))
      (List.map (fun v : ScaledVector A => ⟨fun i => f (v.vector i), f v.scale⟩) L) :=
  let φ : ScaledVector A → ScaledVector B := fun v => ⟨fun i => f (v.vector i), f v.scale⟩
  have dots : ∀ u v : ScaledVector A, s.eqv (weightedDot s n w' (φ u).vector (φ v).vector)
      (f (weightedDot r n w u.vector v.vector)) := fun u v =>
    lawS.symm (map_weightedDot lawS hf hw u.vector v.vector)
  { orthogonal := List.pairwise_map.mpr (List.Pairwise.imp (fun e =>
      lawS.trans (dots _ _) (lawS.trans (hf.congr e) hf.map_zero)) h.orthogonal)
    unit := fun _ m => (List.mem_map.mp m).elim (fun u hu =>
      Eq.subst (motive := fun v : ScaledVector B =>
          s.eqv (s.mul v.scale (weightedDot s n w' v.vector v.vector)) s.one) hu.right
        (lawS.trans (lawS.mul_congr (lawS.refl _) (dots u u))
          (lawS.trans (lawS.symm (hf.map_mul _ _))
            (lawS.trans (hf.congr (h.unit u hu.left)) hf.map_one))))
    resolves := fun i j hi hj => lawS.trans (hf.congr (h.resolves i j hi hj))
      (lawS.trans (map_sumOver lawS hf L _)
        (lawS.trans (sumOver_congr lawS (fun _ _ => lawS.trans (hf.map_mul _ _)
            (lawS.mul_congr (lawS.refl _) (lawS.trans (hf.map_mul _ _)
              (lawS.mul_congr (lawS.refl _) (lawS.trans (hf.map_mul _ _)
                (lawS.mul_congr (hw j hj) (lawS.refl _))))))))
          (lawS.toCommSemiringLaws.of_eq (CoeffList.sumOver_map s φ L (fun v => s.mul v.scale
            (s.mul (v.vector i) (s.mul (w' j) (v.vector j))))).symm))) }

end IsOrthogonalResolution

end Omega.RangeMatrix
