/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Matrix.TraceOfPolynomial
public import OmegaMath.Algebra.Semiring.Polynomial.MapProduct
public import OmegaMath.Algebra.Semiring.Polynomial.RootFactorization

/-!
Omega original.

Diagonal matrices, and the traces of a matrix whose characteristic polynomial is a product of linear
factors over a larger ring. A diagonal matrix has the product of the linear factors of its entries
as characteristic polynomial, and a polynomial in it is the diagonal matrix of the values. So for
a matrix with the characteristic polynomial `(X - c 1) ⋯ (X - c n)` the trace of `p (m)` is the sum
of the values `p (c i)`.
-/

noncomputable section

@[expose] public section

namespace Omega.RangeMatrix

open CoeffList
open Polynomial (prove e0 e1 e2)
open Determinant (charpoly det shifted pick pick_map pick_congr pick_eq_mul rel_of_eq productFrom)

/-! ### Diagonal matrices -/

section Diagonal

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)

/-- The matrix with the entries `d 0, d 1, …` on the diagonal and zeros elsewhere. -/
def diagonal (d : Nat → A) (i j : Nat) : A := pick (d i) r.zero i j

variable {r} (law : r.Laws)
include law

/-- The characteristic polynomial of a diagonal matrix is the product of the linear factors of the
diagonal entries. -/
theorem charpoly_diagonal (n : Nat) (d : Nat → A) : (polyRing r).eqv
    (charpoly r n (diagonal r d)) (productFrom (polyRing r) n Nat.zero (fun i => linear r (d i))) :=
  let P := polyRing r
  let lawP : P.Laws := polyRingLaws law
  let x := X r.toCommSemiringOps
  have hC := C_isRingHom law
  have entry : ∀ i j, P.eqv (shifted P x (fun i j => C (diagonal r d i j)) i j)
      (P.mul (linear r (d i)) (identity P i j)) := fun i j =>
    let I := identity P i j
    have constant : P.eqv (C (diagonal r d i j)) (P.mul (C (d i)) I) :=
      lawP.trans (rel_of_eq lawP (pick_map C (d i) r.zero i j).symm)
        (lawP.trans (pick_congr (lawP.refl _) hC.map_zero i j) (pick_eq_mul lawP (C (d i)) i j))
    lawP.trans (lawP.sub_congr (pick_eq_mul lawP x i j) constant)
      (lawP.trans (prove P lawP (.cons x (.cons (C (d i)) (.cons I (.nil P))))
          ((e0.mul e2).sub (e1.mul e2)) ((e0.sub e1).mul e2) rfl)
        (lawP.mul_congr (lawP.symm (linear_eqv law (d i))) (lawP.refl I)))
  lawP.trans (Determinant.det_congr lawP n (fun i j _ _ => entry i j))
    (lawP.trans ((Determinant.minor_form P lawP n Nat.zero).scale_rows P lawP n Nat.zero
        (fun i => linear r (d i)) (identity P))
      (lawP.trans (lawP.mul_congr (lawP.refl _) (Determinant.det_identity lawP n))
        (lawP.mul_one _)))

/-- A polynomial in a diagonal matrix is the diagonal matrix of the values of the polynomial. -/
theorem matrixValue_diagonal (n : Nat) (d : Nat → A) (p : List A) {i : Nat} (hi : Nat.lt i n)
    (j : Nat) : r.eqv (matrixValue r n (diagonal r d) p i j)
      (diagonal r (fun i => eval r.toCommSemiringOps p (d i)) i j) :=
  law.trans (List.rec (motive := fun p => r.eqv (matrixValue r n (diagonal r d) p i j)
      (r.mul (eval r.toCommSemiringOps p (d i)) (identity r i j)))
    (law.symm (law.zero_mul _))
    (fun a p ih =>
      let v := eval r.toCommSemiringOps p (d i)
      have row : r.eqv (product r n (diagonal r d) (matrixValue r n (diagonal r d) p) i j)
          (r.mul (d i) (r.mul v (identity r i j))) :=
        law.trans (product_congr_of_lt law n (M' := fun i' k => r.mul (d i) (identity r i' k))
            (fun k _ => pick_eq_mul law (d i) i k) (fun _ _ => law.refl _))
          (law.trans (smul_product law n (d i) (identity r) _ i j)
            (law.mul_congr (law.refl _) (law.trans (Determinant.identity_product law n _ hi j) ih)))
      law.trans (law.add_congr (law.refl _) row)
        (prove r law (.cons a (.cons (d i) (.cons v (.cons (identity r i j) (.nil r)))))
          ((e0.mul Polynomial.e3).add (e1.mul (e2.mul Polynomial.e3)))
          ((e0.add (e1.mul e2)).mul Polynomial.e3) rfl)) p)
    (law.symm (pick_eq_mul law _ i j))

/-- The trace of a polynomial in a diagonal matrix is the sum of its values at the entries. -/
theorem trace_matrixValue_diagonal (n : Nat) (d : Nat → A) (p : List A) :
    r.eqv (trace r n (matrixValue r n (diagonal r d) p))
      (r.toCommSemiringOps.sum (fun i => eval r.toCommSemiringOps p (d i)) n) :=
  trace_congr_of_lt law n (N := fun i _ => eval r.toCommSemiringOps p (d i)) (fun i hi =>
    law.trans (matrixValue_diagonal law n d p hi i)
      (rel_of_eq law (Determinant.pick_self (eval r.toCommSemiringOps p (d i)) r.zero i)))

/-- The product of the linear factors of the members of a list, taken over their places. -/
theorem productFrom_members (L : List A) (a : Nat) (f : Nat → List A)
    (h : ∀ i, (polyRing r).eqv (f (a.add i)) (linear r (coeff r.toCommSemiringOps L i))) :
    (polyRing r).eqv (productFrom (polyRing r) L.length a f) (rootProduct r L) :=
  let lawP := polyRingLaws law
  List.rec (motive := fun L => ∀ a : Nat,
      (∀ i, (polyRing r).eqv (f (a.add i)) (linear r (coeff r.toCommSemiringOps L i))) →
        (polyRing r).eqv (productFrom (polyRing r) L.length a f) (rootProduct r L))
    (fun _ _ => lawP.refl _)
    (fun c L ih a h => lawP.mul_congr (h Nat.zero) (ih a.succ (fun i =>
      Eq.subst (motive := fun t => (polyRing r).eqv (f t)
        (linear r (coeff r.toCommSemiringOps (List.cons c L) i.succ)))
        (Nat.succ_add a i).symm (h i.succ)))) L a h

/-- The sum of the values of a function at the members of a list, taken over their places. -/
theorem sum_members (L : List A) (g : A → A) :
    r.eqv (r.toCommSemiringOps.sum (fun i => g (coeff r.toCommSemiringOps L i)) L.length)
      (memberSum r (List.map g L)) :=
  List.rec (motive := fun L => r.eqv
      (r.toCommSemiringOps.sum (fun i => g (coeff r.toCommSemiringOps L i)) L.length)
      (memberSum r (List.map g L))) (law.refl _)
    (fun c L ih => law.trans (law.toCommSemiringLaws.sum_succ_head
        (fun i => g (coeff r.toCommSemiringOps (List.cons c L) i)) L.length)
      (law.add_congr (law.refl _) ih)) L

/-- If the characteristic polynomial of a matrix is the product of the linear factors `X - c` for
the members `c` of a list, then the trace of every polynomial in the matrix is the sum of the values
of this polynomial at the members of the list. -/
theorem trace_matrixValue_of_rootProduct (m : Nat → Nat → A) (L : List A)
    (h : Same r.toCommSemiringOps (charpoly r L.length m) (rootProduct r L)) (p : List A) :
    r.eqv (trace r L.length (matrixValue r L.length m p))
      (memberSum r (List.map (eval r.toCommSemiringOps p) L)) :=
  let d := coeff r.toCommSemiringOps L
  let lawP := polyRingLaws law
  have same : Same r.toCommSemiringOps (charpoly r L.length m)
      (charpoly r L.length (diagonal r d)) :=
    lawP.trans h (lawP.symm (lawP.trans (charpoly_diagonal law L.length d)
      (productFrom_members law L Nat.zero (fun i => linear r (d i)) (fun i =>
        rel_of_eq lawP (congrArg (fun t => linear r (d t)) (Nat.zero_add i))))))
  law.trans (trace_matrixValue_congr law L.length same p)
    (law.trans (trace_matrixValue_diagonal law L.length d p)
      (sum_members law L (eval r.toCommSemiringOps p)))

/-- The product with a diagonal matrix multiplies each column by the entry of the diagonal. -/
theorem product_diagonal (n : Nat) (m : Nat → Nat → A) (d : Nat → A) (i : Nat) {j : Nat}
    (hj : Nat.lt j n) : r.eqv (product r n m (diagonal r d) i j) (r.mul (m i j) (d j)) :=
  law.trans (RangeRing.sum_congr r law _ _ (fun k => law.trans
      (law.mul_congr (law.refl (m i k)) (pick_eq_mul law (d k) k j))
      (law.symm (law.mul_assoc (m i k) (d k) (identity r k j)))) n)
    (Determinant.product_identity law n (fun i k => r.mul (m i k) (d k)) i hj)

end Diagonal

/-! ### Matrices over two rings -/

variable {A B : Type} {relation : A → A → Prop} {relation' : B → B → Prop}
variable {r : CommRingOps A relation} {s : CommRingOps B relation'} {f : A → B}
variable (law : r.Laws) (lawS : s.Laws) (hf : r.toCommSemiringOps.IsHom s.toCommSemiringOps f)
include law lawS hf

/-- A homomorphism applied to all coefficients is a homomorphism of the rings of polynomials. -/
theorem map_isRingHom :
    (polyRing r).toCommSemiringOps.IsHom (polyRing s).toCommSemiringOps (List.map f) :=
  let lr := law.toCommSemiringLaws
  let ls := lawS.toCommSemiringLaws
  have constant : ∀ {a : A} {b : B}, s.eqv (f a) b →
      Same s.toCommSemiringOps (List.map f (C a)) (C b) := fun h => (C_isRingHom lawS).congr h
  ⟨fun p q h k => lawS.trans (coeff_map ls hf p k)
      (lawS.trans (hf.congr (h k)) (lawS.symm (coeff_map ls hf q k))),
    ⟨constant hf.map_zero, constant hf.map_one⟩, map_add lr ls hf, map_mul lr ls hf⟩

/-- A homomorphism maps the characteristic polynomial of a matrix to the characteristic polynomial
of the matrix of the mapped entries. -/
theorem map_charpoly (n : Nat) (m : Nat → Nat → A) : Same s.toCommSemiringOps
    (List.map f (charpoly r n m)) (charpoly s n (fun i j => f (m i j))) :=
  let P := polyRing r
  let Q := polyRing s
  let lawP : P.Laws := polyRingLaws law
  let lawQ : Q.Laws := polyRingLaws lawS
  have hom := map_isRingHom law lawS hf
  have variable_eqv : Q.eqv (List.map f (X r.toCommSemiringOps)) (X s.toCommSemiringOps) := fun k =>
    Nat.casesOn (motive := fun k => s.eqv (coeff s.toCommSemiringOps
        (List.map f (X r.toCommSemiringOps)) k) (coeff s.toCommSemiringOps
          (X s.toCommSemiringOps) k)) k hf.map_zero
      (fun k => Nat.casesOn (motive := fun k => s.eqv (coeff s.toCommSemiringOps
          (List.map f (X r.toCommSemiringOps)) k.succ) (coeff s.toCommSemiringOps
            (X s.toCommSemiringOps) k.succ)) k hf.map_one (fun _ => lawS.refl _))
  lawQ.trans (Determinant.map_det (r := P) (s := Q) hom lawP lawQ n _)
    (Determinant.det_congr lawQ n (fun i j _ _ => lawQ.trans
      (hom.map_sub (r := P) (s := Q) lawP lawQ _ _)
      (lawQ.sub_congr (lawQ.trans
        (rel_of_eq lawQ (pick_map (List.map f) (X r.toCommSemiringOps) P.zero i j).symm)
        (pick_congr variable_eqv hom.map_zero i j)) (lawQ.refl _))))

omit law in
/-- A homomorphism maps the value of a polynomial at a matrix to the value of the mapped polynomial
at the matrix of the mapped entries. -/
theorem map_matrixValue (n : Nat) (m : Nat → Nat → A) (p : List A) (i j : Nat) :
    s.eqv (f (matrixValue r n m p i j))
      (matrixValue s n (fun i j => f (m i j)) (List.map f p) i j) :=
  List.rec (motive := fun p => ∀ i, s.eqv (f (matrixValue r n m p i j))
      (matrixValue s n (fun i j => f (m i j)) (List.map f p) i j)) (fun _ => hf.map_zero)
    (fun _ p ih i => lawS.trans (hf.map_add _ _) (lawS.add_congr
      (lawS.trans (hf.map_mul _ _) (lawS.mul_congr (lawS.refl _)
        (lawS.trans (rel_of_eq lawS (pick_map f r.one r.zero i j).symm)
          (pick_congr hf.map_one hf.map_zero i j))))
      (lawS.trans (Determinant.map_product hf lawS n m (matrixValue r n m p) i j)
        (RangeRing.sum_congr s lawS _ _ (fun k => lawS.mul_congr (lawS.refl _) (ih k)) n)))) p i

/-- **Eigenvalues and traces.** Let a homomorphism `f` into another commutative ring map the
characteristic polynomial of a matrix of size `n` to the product of the linear factors `X - c` for
the `n` members `c` of a list. Then for every polynomial `p` the sum of the values of `p` at the
members of the list is the image of the trace of `p (m)`. -/
theorem memberSum_values_eqv_trace {n : Nat} (m : Nat → Nat → A) {L : List B} (e : Eq L.length n)
    (h : Same s.toCommSemiringOps (List.map f (charpoly r n m)) (rootProduct s L)) (p : List A) :
    s.eqv (memberSum s (List.map (aeval s.toCommSemiringOps f p) L))
      (f (trace r n (matrixValue r n m p))) :=
  let m' := fun i j => f (m i j)
  have sum_map : ∀ (n : Nat) (M : Nat → Nat → A),
      s.eqv (f (trace r n M)) (trace s n (fun i j => f (M i j))) := fun n M =>
    Nat.rec (motive := fun n => s.eqv (f (trace r n M)) (trace s n (fun i j => f (M i j))))
      hf.map_zero (fun _ ih => lawS.trans (hf.map_add _ _) (lawS.add_congr ih (lawS.refl _))) n
  have values : Eq (List.map (eval s.toCommSemiringOps (List.map f p)) L)
      (List.map (aeval s.toCommSemiringOps f p) L) :=
    List.rec (motive := fun L => Eq (List.map (eval s.toCommSemiringOps (List.map f p)) L)
        (List.map (aeval s.toCommSemiringOps f p) L)) rfl
      (fun c _ ih => Eq.map₂ List.cons (eval_map f p c) ih) L
  Eq.subst (motive := fun n => Same s.toCommSemiringOps (List.map f (charpoly r n m))
      (rootProduct s L) → s.eqv (memberSum s (List.map (aeval s.toCommSemiringOps f p) L))
        (f (trace r n (matrixValue r n m p)))) e
    (fun h => lawS.symm (lawS.trans (sum_map L.length _)
      (lawS.trans (RangeRing.sum_congr s lawS _ _
          (fun i => map_matrixValue lawS hf L.length m p i i) L.length)
        (Eq.subst (motive := fun K => s.eqv
            (trace s L.length (matrixValue s L.length m' (List.map f p))) (memberSum s K)) values
          (trace_matrixValue_of_rootProduct lawS m' L ((polyRingLaws lawS).trans
            ((polyRingLaws lawS).symm (map_charpoly law lawS hf L.length m)) h)
            (List.map f p)))))) h

end Omega.RangeMatrix
