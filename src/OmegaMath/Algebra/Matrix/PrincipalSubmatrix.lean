/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Determinant.PrincipalMinor
public import OmegaMath.Algebra.Matrix.Annihilator
public import OmegaMath.Algebra.Semiring.Polynomial.RootFactorization

/-!
Omega original.

The characteristic polynomial of a square matrix `m` over a commutative ring and the one of the
matrix without the row and the column `t`. The second one is the diagonal entry with the index `t`
of the adjugate of `X 1 - m`. For a polynomial `p` let `q` be the diagonal entry with the index `t`
of the quotient of `p (X) 1 - p (m)` by `X 1 - m`. If the row `t` of `p (m)` is zero, then the
characteristic polynomial of `m` times `q` is `p` times the characteristic polynomial of the smaller
matrix. The products of the quotients with the characteristic polynomial of `m` are written here as
`scaledQuotient`, and they satisfy the recurrence of a chain of polynomials with one additional
term.
-/

noncomputable section

@[expose] public section

namespace Omega.Determinant

/-- Skipping an index keeps the information whether two indices are equal. -/
theorem pick_skip {B : Type} (a b : B) (t : Nat) :
    ∀ i j, Eq (pick a b (skip t i) (skip t j)) (pick a b i j) :=
  Nat.rec (motive := fun t => ∀ i j, Eq (pick a b (skip t i) (skip t j)) (pick a b i j))
    (fun _ _ => rfl)
    (fun t ih i j => Nat.casesOn (motive := fun i =>
        Eq (pick a b (skip t.succ i) (skip t.succ j)) (pick a b i j)) i
      (Nat.casesOn (motive := fun j =>
        Eq (pick a b (skip t.succ Nat.zero) (skip t.succ j)) (pick a b Nat.zero j)) j rfl
        (fun _ => rfl))
      (fun i => Nat.casesOn (motive := fun j =>
        Eq (pick a b (skip t.succ i.succ) (skip t.succ j)) (pick a b i.succ j)) j rfl
        (fun j => ih i j))) t

/-- The removed index does not occur among the other ones. -/
theorem ne_skip (t i : Nat) : Not (Eq t (skip t i)) := fun e =>
  (Nat.lt_or_ge i t).elim
    (fun l => Nat.lt_irrefl t (Eq.subst (motive := fun k => Nat.lt k t)
      ((skip_of_lt l).symm.trans e.symm) l))
    (fun g => Nat.lt_irrefl i (Eq.subst (motive := fun k => Nat.le k i)
      (e.trans (skip_of_le g)) g))

end Omega.Determinant

namespace Omega.RangeMatrix

open CoeffList (polyRing polyRingLaws X C linear coeff C_isRingHom)
open Determinant (charpoly adjugate shifted det skip removeIndex pick pick_skip ne_skip replaceRow)
open Polynomial (Expr Variables prove e0 e1 e2 e3 e4 e5 e6 e7)

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)

/-- The adjugate of the matrix `X 1 - m`. -/
def resolvent (n : Nat) (m : Nat → Nat → A) : Nat → Nat → List A :=
  adjugate (polyRing r) n (shifted (polyRing r) (X r.toCommSemiringOps) (fun i j => C (m i j)))

/-- The diagonal entry with the index `t` of the product of `p (m)` and the adjugate of
`X 1 - m`. -/
def scaledValue (n : Nat) (m : Nat → Nat → A) (t : Nat) (p : List A) : List A :=
  product (polyRing r) n (fun i j => C (matrixValue r n m p i j)) (resolvent r n m) t t

/-- The diagonal entry with the index `t` of the product of `p (X) 1 - p (m)` and the adjugate of
`X 1 - m`. -/
def scaledQuotient (n : Nat) (m : Nat → Nat → A) (t : Nat) (p : List A) : List A :=
  (polyRing r).sub ((polyRing r).mul p (resolvent r n m t t)) (scaledValue r n m t p)

variable {r} (law : r.Laws)
include law

/-- The adjugate of `X 1 - m` multiplied by `m` is `X` times the adjugate minus the characteristic
polynomial of `m` times the identity matrix. -/
theorem product_resolvent (n : Nat) (m : Nat → Nat → A) {i j : Nat} (hi : Nat.lt i n)
    (hj : Nat.lt j n) : (polyRing r).eqv
      (product (polyRing r) n (fun i j => C (m i j)) (resolvent r n m) i j)
      ((polyRing r).sub ((polyRing r).mul (X r.toCommSemiringOps) (resolvent r n m i j))
        ((polyRing r).mul (charpoly r n m) (identity (polyRing r) i j))) :=
  let P := polyRing r
  have lawP : P.Laws := polyRingLaws law
  let M := fun i j => C (m i j)
  let Y := X r.toCommSemiringOps
  let a := resolvent r n m
  have both := lawP.trans (lawP.symm (Determinant.shifted_product lawP n Y M a hi j))
    (Determinant.product_adjugate lawP n (shifted P Y M) hi hj)
  lawP.trans (prove P lawP (.cons (P.mul Y (a i j)) (.cons (product P n M a i j) (.nil P)))
    e1 (e0.sub (e0.sub e1)) rfl) (lawP.sub_congr (lawP.refl _) both)

/-- **The smaller matrix.** The diagonal entry with the index `t` of the adjugate of `X 1 - m` is
the characteristic polynomial of the matrix without the row and the column `t`. -/
theorem resolvent_diagonal (t s : Nat) (m : Nat → Nat → A) : (polyRing r).eqv
    (resolvent r (t.add s).succ m t t) (charpoly r (t.add s) (removeIndex t m)) :=
  let P := polyRing r
  have lawP : P.Laws := polyRingLaws law
  let Y := X r.toCommSemiringOps
  let M := shifted P Y (fun i j => C (m i j))
  let u := identity P t
  have row : ∀ j, P.eqv (replaceRow t u M t j) (identity P t j) := fun j =>
    Determinant.rel_of_eq lawP (congrArg (fun v : Nat → List A => v j)
      (Determinant.replaceRow_self t u M))
  lawP.trans (Determinant.det_removeIndex lawP t s (replaceRow t u M) (fun j _ => row j))
    (Determinant.det_congr lawP (t.add s) (fun i j _ _ => Determinant.rel_of_eq lawP
      ((congrArg (fun v : Nat → List A => v (skip t j))
          (Determinant.replaceRow_ne u M (ne_skip t i))).trans
        (congrArg (fun v => P.sub v (C (m (skip t i) (skip t j))))
          (pick_skip Y P.zero t i j)))))

/-- The polynomial `scaledValue r n m t p` depends only on the polynomial `p`. -/
theorem scaledValue_congr (n : Nat) (m : Nat → Nat → A) {t : Nat} (ht : Nat.lt t n)
    {p q : List A} (h : (polyRing r).eqv p q) :
    (polyRing r).eqv (scaledValue r n m t p) (scaledValue r n m t q) :=
  have lawP := polyRingLaws law
  product_congr_of_lt lawP n
    (fun k _ => (C_isRingHom law).congr
      (matrixValue_congr law n (fun _ _ _ _ => law.refl _) h ht k))
    (fun _ _ => lawP.refl _)

/-- The value of `(X - c) p - d q` at a matrix. -/
theorem matrixValue_recurrence (n : Nat) (m : Nat → Nat → A) (c d : A) (q p : List A) {i j : Nat}
    (hi : Nat.lt i n) (hj : Nat.lt j n) : r.eqv
      (matrixValue r n m ((polyRing r).sub ((polyRing r).mul (linear r c) p)
        ((polyRing r).mul (C d) q)) i j)
      (r.add (r.add (product r n (matrixValue r n m p) m i j)
          (r.mul (r.neg c) (matrixValue r n m p i j)))
        (r.mul (r.neg d) (matrixValue r n m q i j))) :=
  let P := polyRing r
  have lawP : P.Laws := polyRingLaws law
  let Y := X r.toCommSemiringOps
  have hC := C_isRingHom law
  have scale : ∀ (c : A) (p : List A), r.eqv (matrixValue r n m (P.mul (C c) p) i j)
      (r.mul c (matrixValue r n m p i j)) := fun c p => law.trans
    (matrixValue_congr law n (fun _ _ _ _ => law.refl _)
      (lawP.symm (CoeffList.smul_eqv law.toCommSemiringLaws c p)) hi j)
    (matrixValue_smul law n m c p i j)
  have shape : P.eqv (P.sub (P.mul (linear r c) p) (P.mul (C d) q))
      (P.add (P.add (P.mul p Y) (P.mul (C (r.neg c)) p)) (P.mul (C (r.neg d)) q)) :=
    lawP.trans (lawP.sub_congr (lawP.mul_congr (CoeffList.linear_eqv law c) (lawP.refl p))
        (lawP.refl _))
      (lawP.trans (prove P lawP (.cons Y (.cons (C c) (.cons p (.cons (C d) (.cons q (.nil P))))))
          (((e0.sub e1).mul e2).sub (e3.mul e4))
          (((e2.mul e0).add (e1.neg.mul e2)).add (e3.neg.mul e4)) rfl)
        (lawP.add_congr (lawP.add_congr (lawP.refl _)
            (lawP.mul_congr (lawP.symm (hC.map_neg law lawP c)) (lawP.refl p)))
          (lawP.mul_congr (lawP.symm (hC.map_neg law lawP d)) (lawP.refl q))))
  have times : r.eqv (matrixValue r n m (P.mul p Y) i j)
      (product r n (matrixValue r n m p) m i j) :=
    law.trans (matrixValue_mul law n m p Y hi j)
      (product_congr_of_lt law n (fun _ _ => law.refl _) (fun k _ => matrixValue_X law n m k hj))
  law.trans (matrixValue_congr law n (fun _ _ _ _ => law.refl _) shape hi j)
    (law.trans (matrixValue_add law n m _ _ i j) (law.add_congr
      (law.trans (matrixValue_add law n m _ _ i j) (law.add_congr times (scale _ p))) (scale _ q)))

/-- The polynomial `scaledValue` for `(X - c) p - d q`. -/
theorem scaledValue_recurrence (n : Nat) (m : Nat → Nat → A) {t : Nat} (ht : Nat.lt t n)
    (c d : A) (q p : List A) :
    let P := polyRing r
    P.eqv (scaledValue r n m t (P.sub (P.mul (linear r c) p) (P.mul (C d) q)))
      (P.add (P.add (P.sub (P.mul (X r.toCommSemiringOps) (scaledValue r n m t p))
            (P.mul (charpoly r n m) (C (matrixValue r n m p t t))))
          (P.mul (C (r.neg c)) (scaledValue r n m t p)))
        (P.mul (C (r.neg d)) (scaledValue r n m t q))) :=
  let P := polyRing r
  have lawP : P.Laws := polyRingLaws law
  have hC := C_isRingHom law
  let Y := X r.toCommSemiringOps
  let a := resolvent r n m
  let χ := charpoly r n m
  let M := fun i j => C (m i j)
  let U := fun i j => C (matrixValue r n m p i j)
  let V := fun i j => C (matrixValue r n m q i j)
  let N := product P n U M
  let c' := C (r.neg c)
  let d' := C (r.neg d)
  have entry : ∀ k, Nat.lt k n → P.eqv
      (C (matrixValue r n m (P.sub (P.mul (linear r c) p) (P.mul (C d) q)) t k))
      (P.add (P.add (N t k) (P.mul c' (U t k))) (P.mul d' (V t k))) := fun k hk =>
    lawP.trans (hC.congr (matrixValue_recurrence law n m c d q p ht hk))
      (lawP.trans (hC.map_add _ _) (lawP.add_congr (lawP.trans (hC.map_add _ _)
          (lawP.add_congr (Determinant.map_product (s := P) hC lawP n (matrixValue r n m p) m t k)
            (hC.map_mul _ _)))
        (hC.map_mul _ _)))
  have main : P.eqv (product P n N a t t)
      (P.sub (P.mul Y (product P n U a t t)) (P.mul χ (U t t))) :=
    lawP.trans (product_assoc P lawP n U M a t t)
      (lawP.trans (product_congr_of_lt lawP n
          (N' := fun i j => P.sub (P.mul Y (a i j)) (P.mul χ (identity P i j)))
          (fun _ _ => lawP.refl _) (fun _ hk => product_resolvent law n m hk ht))
        (lawP.trans (product_sub lawP n U _ _ t t) (lawP.sub_congr
          (product_smul lawP n Y U a t t) (lawP.trans (product_smul lawP n χ U (identity P) t t)
            (lawP.mul_congr (lawP.refl χ) (Determinant.product_identity lawP n U t ht))))))
  lawP.trans (product_congr_of_lt lawP n
      (M' := fun i j => P.add (P.add (N i j) (P.mul c' (U i j))) (P.mul d' (V i j)))
      entry (fun _ _ => lawP.refl _))
    (lawP.trans (add_product lawP n _ _ a t t) (lawP.add_congr
      (lawP.trans (add_product lawP n _ _ a t t) (lawP.add_congr main
        (smul_product lawP n c' U a t t))) (smul_product lawP n d' V a t t)))

/-- **The recurrence.** The polynomial `scaledQuotient` for `(X - c) p - d q` is `X - c` times the
one for `p`, minus `d` times the one for `q`, plus the characteristic polynomial times the diagonal
entry of `p (m)`. -/
theorem scaledQuotient_recurrence (n : Nat) (m : Nat → Nat → A) {t : Nat} (ht : Nat.lt t n)
    (c d : A) (q p : List A) :
    let P := polyRing r
    P.eqv (scaledQuotient r n m t (P.sub (P.mul (linear r c) p) (P.mul (C d) q)))
      (P.add (P.sub (P.mul (linear r c) (scaledQuotient r n m t p))
          (P.mul (C d) (scaledQuotient r n m t q)))
        (P.mul (charpoly r n m) (C (matrixValue r n m p t t)))) :=
  let P := polyRing r
  have lawP : P.Laws := polyRingLaws law
  have hC := C_isRingHom law
  let L := linear r c
  let Y := X r.toCommSemiringOps
  have factor : P.eqv Y (P.add L (C c)) :=
    lawP.trans (prove P lawP (.cons Y (.cons (C c) (.nil P))) e0 ((e0.sub e1).add e1) rfl)
      (lawP.add_congr (lawP.symm (CoeffList.linear_eqv law c)) (lawP.refl _))
  let K := P.mul (charpoly r n m) (C (matrixValue r n m p t t))
  let last := Expr.var Nat.zero.succ.succ.succ.succ.succ.succ.succ.succ
  lawP.trans (lawP.sub_congr (lawP.refl _) (lawP.trans (scaledValue_recurrence law n m ht c d q p)
      (lawP.add_congr (lawP.add_congr (lawP.sub_congr (lawP.mul_congr factor (lawP.refl _))
          (lawP.refl K)) (lawP.mul_congr (hC.map_neg law lawP c) (lawP.refl _)))
        (lawP.mul_congr (hC.map_neg law lawP d) (lawP.refl _)))))
    (prove P lawP (.cons L (.cons p (.cons (C d) (.cons q (.cons (resolvent r n m t t)
        (.cons (C c) (.cons (scaledValue r n m t p) (.cons K (.cons (scaledValue r n m t q)
          (.nil P))))))))))
      ((((e0.mul e1).sub (e2.mul e3)).mul e4).sub
        ((((e0.add e5).mul e6).sub e7).add (e5.neg.mul e6) |>.add (e2.neg.mul last)))
      (((e0.mul ((e1.mul e4).sub e6)).sub (e2.mul ((e3.mul e4).sub last))).add e7) rfl)

/-- The polynomial `scaledQuotient` for the constant polynomial one is zero. -/
theorem scaledQuotient_one (n : Nat) (m : Nat → Nat → A) {t : Nat} (ht : Nat.lt t n) :
    (polyRing r).eqv (scaledQuotient r n m t (polyRing r).one) (polyRing r).zero :=
  let P := polyRing r
  have lawP : P.Laws := polyRingLaws law
  have hC := C_isRingHom law
  let a := resolvent r n m
  have unit : ∀ k, P.eqv (C (matrixValue r n m P.one t k)) (identity P t k) := fun k =>
    lawP.trans (hC.congr (law.trans (matrixValue_C law n m r.one t k) (law.one_mul _)))
      (Determinant.rel_of_eq lawP
        (Determinant.pick_map (C : A → List A) r.one r.zero t k).symm)
  lawP.trans (lawP.sub_congr (lawP.one_mul _) (lawP.trans (product_congr_of_lt lawP n
      (fun k _ => unit k) (fun _ _ => lawP.refl _)) (Determinant.identity_product lawP n a ht t)))
    (lawP.add_neg _)

/-- The polynomial `scaledQuotient` for the polynomial zero is zero. -/
theorem scaledQuotient_nil (n : Nat) (m : Nat → Nat → A) (t : Nat) :
    (polyRing r).eqv (scaledQuotient r n m t List.nil) (polyRing r).zero :=
  let P := polyRing r
  have lawP : P.Laws := polyRingLaws law
  have empty : P.eqv List.nil P.zero := lawP.symm (CoeffList.C_zero law.toCommSemiringLaws)
  lawP.trans (lawP.sub_congr (lawP.trans (lawP.mul_congr empty (lawP.refl _)) (lawP.zero_mul _))
      (lawP.toCommSemiringLaws.sum_eq_zero n (fun _ _ => lawP.zero_mul _))) (lawP.add_neg P.zero)

/-- **The characteristic polynomial of the smaller matrix.** If the row `t` of `p (m)` is zero, then
`scaledQuotient` is the product of `p` and the characteristic polynomial of the matrix without the
row and the column `t`. -/
theorem scaledQuotient_of_row (t s : Nat) (m : Nat → Nat → A) {p : List A}
    (row : ∀ k, Nat.lt k (t.add s).succ → r.eqv (matrixValue r (t.add s).succ m p t k) r.zero) :
    (polyRing r).eqv (scaledQuotient r (t.add s).succ m t p)
      ((polyRing r).mul p (charpoly r (t.add s) (removeIndex t m))) :=
  let P := polyRing r
  have lawP : P.Laws := polyRingLaws law
  lawP.trans (lawP.sub_congr (lawP.mul_congr (lawP.refl p) (resolvent_diagonal law t s m))
      (lawP.toCommSemiringLaws.sum_eq_zero (t.add s).succ (fun k hk => lawP.trans
        (lawP.mul_congr ((C_isRingHom law).congr (row k hk)) (lawP.refl _)) (lawP.zero_mul _))))
    (prove P lawP (.cons (P.mul p (charpoly r (t.add s) (removeIndex t m))) (.nil P))
      (e0.sub .zero) e0 rfl)

end Omega.RangeMatrix
