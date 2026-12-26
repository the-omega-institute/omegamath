/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.BigOperators.RangeBilinear
public import OmegaMath.Algebra.QuadraticExt.Polynomial
import OmegaMath.Matrix.CubicTrace

/-!
Omega original.

Square matrices of any finite size over a commutative ring, given by their entries, with the
product, the trace, and matrices of rank one.
-/

noncomputable section

@[expose] public section

namespace Omega.RangeMatrix

open Omega.Polynomial

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)

/-- The pairing of the first `n` coordinates of two vectors. -/
def dot (n : Nat) (u v : Nat → A) : A := sumRange r.zero r.add (fun i => r.mul (u i) (v i)) n

/-- The product of two matrices of size `n`. -/
def product (n : Nat) (M N : Nat → Nat → A) : Nat → Nat → A :=
  fun i j => sumRange r.zero r.add (fun k => r.mul (M i k) (N k j)) n

/-- The trace of a matrix of size `n`. -/
def trace (n : Nat) (M : Nat → Nat → A) : A := sumRange r.zero r.add (fun i => M i i) n

/-- The matrix `s · u vᵀ` of rank at most one. -/
def outer (s : A) (u v : Nat → A) : Nat → Nat → A := fun i j => r.mul s (r.mul (u i) (v j))

variable (law : r.Laws)
include law

/-- The pairing of two vectors is symmetric. -/
theorem dot_comm (n : Nat) (u v : Nat → A) : r.eqv (dot r n u v) (dot r n v u) :=
  RangeRing.sum_congr r law _ _ (fun i => law.mul_comm (u i) (v i)) n

/-- Scaling both vectors multiplies their pairing by the two factors. -/
theorem dot_scale (n : Nat) (s t : A) (u v : Nat → A) :
    r.eqv (dot r n (fun i => r.mul s (u i)) (fun i => r.mul t (v i)))
      (r.mul (r.mul s t) (dot r n u v)) :=
  law.trans (RangeRing.sum_congr r law _ (fun i => r.mul (r.mul s t) (r.mul (u i) (v i)))
      (fun i => prove r law (.cons s (.cons t (.cons (u i) (.cons (v i) (Variables.nil r)))))
        ((e0.mul e2).mul (e1.mul e3)) ((e0.mul e1).mul (e2.mul e3)) rfl) n)
    (RangeBilinear.sum_mul_left r law (r.mul s t) (fun i => r.mul (u i) (v i)) n)

/-- The matrix product respects entrywise equality of both factors. -/
theorem product_congr (n : Nat) {M M' N N' : Nat → Nat → A}
    (hM : ∀ i j, r.eqv (M i j) (M' i j)) (hN : ∀ i j, r.eqv (N i j) (N' i j)) (i j : Nat) :
    r.eqv (product r n M N i j) (product r n M' N' i j) :=
  RangeRing.sum_congr r law _ _ (fun k => law.mul_congr (hM i k) (hN k j)) n

/-- The trace respects entrywise equality of matrices. -/
theorem trace_congr (n : Nat) {M N : Nat → Nat → A} (h : ∀ i j, r.eqv (M i j) (N i j)) :
    r.eqv (trace r n M) (trace r n N) :=
  RangeRing.sum_congr r law _ _ (fun i => h i i) n

/-- Matrix multiplication is associative. -/
theorem product_assoc (n : Nat) (L M N : Nat → Nat → A) (i j : Nat) :
    r.eqv (product r n (product r n L M) N i j) (product r n L (product r n M N) i j) :=
  let f := fun k l => r.mul (r.mul (L i l) (M l k)) (N k j)
  law.trans (RangeRing.sum_congr r law _ (fun k => sumRange r.zero r.add (f k) n)
      (fun k => law.symm (RangeRing.sum_mul_right r law (fun l => r.mul (L i l) (M l k))
        (N k j) n)) n)
    (law.trans (Matrix.CubicTrace.sum_swap r law f n n)
      (RangeRing.sum_congr r law _ _ (fun l => law.trans
        (RangeRing.sum_congr r law _ _ (fun k => law.mul_assoc (L i l) (M l k) (N k j)) n)
        (RangeBilinear.sum_mul_left r law (L i l) (fun k => r.mul (M l k) (N k j)) n)) n))

/-- The product of two matrices of rank one is `(s uvᵀ)(t wzᵀ) = st⟨v,w⟩ uzᵀ`. -/
theorem product_outer (n : Nat) (s t : A) (u v w z : Nat → A) (i j : Nat) :
    r.eqv (product r n (outer r s u v) (outer r t w z) i j)
      (outer r (r.mul (r.mul s t) (dot r n v w)) u z i j) :=
  let c := r.mul (r.mul s t) (r.mul (u i) (z j))
  law.trans (RangeRing.sum_congr r law _ (fun k => r.mul (r.mul (v k) (w k)) c)
      (fun k => prove r law (.cons s (.cons t (.cons (u i) (.cons (z j)
          (.cons (v k) (.cons (w k) (Variables.nil r)))))))
        ((e0.mul (e2.mul e4)).mul (e1.mul (e5.mul e3)))
        ((e4.mul e5).mul ((e0.mul e1).mul (e2.mul e3))) rfl) n)
    (law.trans (RangeRing.sum_mul_right r law (fun k => r.mul (v k) (w k)) c n)
      (prove r law (.cons (dot r n v w) (.cons (r.mul s t) (.cons (r.mul (u i) (z j))
        (Variables.nil r)))) (e0.mul (e1.mul e2)) ((e1.mul e0).mul e2) rfl))

/-- The trace of `s uvᵀ` is `s⟨u,v⟩`. -/
theorem trace_outer (n : Nat) (s : A) (u v : Nat → A) :
    r.eqv (trace r n (outer r s u v)) (r.mul s (dot r n u v)) :=
  RangeBilinear.sum_mul_left r law s (fun i => r.mul (u i) (v i)) n

/-- Over every commutative ring and in every dimension, the trace of the product of the three
matrices `x aaᵀ`, `y bbᵀ`, `z ccᵀ` is `xyz⟨a,b⟩⟨b,c⟩⟨c,a⟩`. -/
theorem trace_outer_triple (n : Nat) (x y z : A) (a b c : Nat → A) :
    r.eqv (trace r n (product r n (product r n (outer r x a a) (outer r y b b)) (outer r z c c)))
      (r.mul (r.mul (r.mul x y) z)
        (r.mul (r.mul (dot r n a b) (dot r n b c)) (dot r n c a))) :=
  let s := r.mul (r.mul x y) (dot r n a b)
  let t := r.mul (r.mul s z) (dot r n b c)
  law.trans (trace_congr r law n (fun i j => law.trans
      (product_congr r law n (product_outer r law n x y a a b b)
        (fun i j => law.refl (outer r z c c i j)) i j)
      (product_outer r law n s z a b c c i j)))
    (law.trans (trace_outer r law n t a c)
      (law.trans (law.mul_congr (law.refl t) (dot_comm r law n a c))
        (prove r law (.cons x (.cons y (.cons z (.cons (dot r n a b) (.cons (dot r n b c)
            (.cons (dot r n c a) (Variables.nil r)))))))
          (((((e0.mul e1).mul e3).mul e2).mul e4).mul e5)
          (((e0.mul e1).mul e2).mul ((e3.mul e4).mul e5)) rfl)))

end Omega.RangeMatrix
