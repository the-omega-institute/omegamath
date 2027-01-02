/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Matrix.Diagonal

/-!
Omega original.

Division of a polynomial by a linear factor, and the same division with a matrix in place of the
number. The quotient of `p - p (c)` by `X - c` is computed by Horner's rule over every commutative
ring. Its value at another number `d` is the quotient of `p (d) - p (c)` by `d - c`, and its value
at `c` is the derivative of `p` at `c`. The quotient of `p (X) 1 - p (m)` by `X 1 - m` is a matrix
of polynomials. Its value at the number `c` is the value at the matrix `m` of the quotient by
`X - c`.
-/

noncomputable section

@[expose] public section

namespace Omega

open Polynomial (Expr Variables prove e0 e1 e2 e3 e4)

/-! ### Division by a linear factor -/

namespace CoeffList

variable {B : Type} {relation : B → B → Prop} (r : CommRingOps B relation)

/-- The quotient of `p - p (c)` by `X - c`, by Horner's rule. -/
def linearQuotient (c : B) (p : List B) : List B :=
  List.rec (motive := fun _ => List B) List.nil
    (fun _ p rest => List.cons (eval r.toCommSemiringOps p c) rest) p

variable {r} (law : r.Laws)
include law

/-- The value of the quotient at `d` times `d - c` is `p (d) - p (c)`. -/
theorem sub_mul_eval_linearQuotient (c d : B) (p : List B) :
    r.eqv (r.mul (r.sub d c) (eval r.toCommSemiringOps (linearQuotient r c p) d))
      (r.sub (eval r.toCommSemiringOps p d) (eval r.toCommSemiringOps p c)) :=
  let R := r.toCommSemiringOps
  List.rec (motive := fun p => r.eqv (r.mul (r.sub d c) (eval R (linearQuotient r c p) d))
      (r.sub (eval R p d) (eval R p c)))
    (prove r law (.cons d (.cons c (.nil r))) ((e0.sub e1).mul .zero) (.sub .zero .zero) rfl)
    (fun a p ih =>
      let Q := eval R (linearQuotient r c p) d
      let u := eval R p d
      let v := eval R p c
      law.trans (prove r law (.cons d (.cons c (.cons v (.cons Q (.nil r)))))
          ((e0.sub e1).mul (e2.add (e0.mul e3)))
          (((e0.sub e1).mul e2).add (e0.mul ((e0.sub e1).mul e3))) rfl)
        (law.trans (law.add_congr (law.refl _) (law.mul_congr (law.refl d) ih))
          (prove r law (.cons d (.cons c (.cons v (.cons u (.cons a (.nil r))))))
            (((e0.sub e1).mul e2).add (e0.mul (e3.sub e2)))
            ((e4.add (e0.mul e3)).sub (e4.add (e1.mul e2))) rfl))) p

/-- The value of the quotient at `c` is the value of the derivative. -/
theorem eval_linearQuotient_self (c : B) (p : List B) :
    r.eqv (eval r.toCommSemiringOps (linearQuotient r c p) c)
      (eval r.toCommSemiringOps (hasse r.toCommSemiringOps Nat.one p) c) :=
  let R := r.toCommSemiringOps
  let l := law.toCommSemiringLaws
  have hid := R.isHom_id l
  List.rec (motive := fun p => r.eqv (eval R (linearQuotient r c p) c)
      (eval R (hasse R Nat.one p) c)) (law.refl _)
    (fun a p ih => law.symm (law.trans
      (aeval_congr l l hid (hasse_succ_cons l Nat.zero a p) (law.refl c))
      (law.trans (aeval_add l hid (hasse R Nat.zero p) _ c)
        (law.add_congr (aeval_congr l l hid (hasse_zero l p) (law.refl c))
          (law.trans (law.zero_add _) (law.mul_congr (law.refl c) (law.symm ih))))))) p

/-- If `d - c` is a unit and `p` has the same value at `c` and `d`, then the quotient vanishes at
`d`. -/
theorem eval_linearQuotient_eq_zero {c d : B} (unit : r.Divides (r.sub d c) r.one) {p : List B}
    (h : r.eqv (eval r.toCommSemiringOps p d) (eval r.toCommSemiringOps p c)) :
    r.eqv (eval r.toCommSemiringOps (linearQuotient r c p) d) r.zero :=
  let Q := eval r.toCommSemiringOps (linearQuotient r c p) d
  unit.elim (fun u hu =>
    law.trans (law.symm (law.one_mul Q)) (law.trans (law.mul_congr hu (law.refl Q))
      (law.trans (prove r law (.cons (r.sub d c) (.cons u (.cons Q (.nil r))))
          ((e0.mul e1).mul e2) (e1.mul (e0.mul e2)) rfl)
        (law.trans (law.mul_congr (law.refl u) (law.trans (sub_mul_eval_linearQuotient law c d p)
          (law.sub_eq_zero_iff.mpr h))) (law.mul_zero u)))))

/-- The quotient times `X - c` is `p - p (c)`. -/
theorem linear_mul_linearQuotient (c : B) (p : List B) :
    (polyRing r).eqv ((polyRing r).mul (linear r c) (linearQuotient r c p))
      ((polyRing r).sub p (C (eval r.toCommSemiringOps p c))) :=
  let R := r.toCommSemiringOps
  let P := polyRing r
  have lawP : P.Laws := polyRingLaws law
  have hC := C_isRingHom law
  let Y := X R
  have cons : ∀ a (p : List B), P.eqv (List.cons a p) (P.add (C a) (P.mul Y p)) :=
    fun a p => cons_eqv law.toCommSemiringLaws a p
  List.rec (motive := fun p => P.eqv (P.mul (linear r c) (linearQuotient r c p))
      (P.sub p (C (eval R p c))))
    (lawP.trans (lawP.mul_congr (b := linear r c) (d := P.zero) (lawP.refl _)
        (lawP.symm (C_zero law.toCommSemiringLaws)))
      (lawP.trans (lawP.mul_zero _) (lawP.symm (lawP.trans (lawP.sub_congr (b := P.zero)
        (d := P.zero) (lawP.symm (C_zero law.toCommSemiringLaws)) (lawP.refl _))
          (lawP.add_neg P.zero)))))
    (fun a p ih =>
      let v := eval R p c
      let Q := linearQuotient r c p
      have whole : P.eqv (C (r.add a (r.mul c v))) (P.add (C a) (P.mul (C c) (C v))) :=
        lawP.trans (hC.map_add a (r.mul c v))
          (lawP.add_congr (a := C a) (c := C (r.mul c v)) (lawP.refl _) (hC.map_mul c v))
      lawP.trans (lawP.mul_congr (linear_eqv law c) (cons v Q))
        (lawP.trans (prove P lawP (.cons Y (.cons (C c) (.cons (C v) (.cons Q (.nil P)))))
            ((e0.sub e1).mul (e2.add (e0.mul e3)))
            (((e0.sub e1).mul e2).add (e0.mul ((e0.sub e1).mul e3))) rfl)
          (lawP.trans (lawP.add_congr (lawP.refl _) (lawP.mul_congr (lawP.refl Y)
              (lawP.trans (lawP.mul_congr (lawP.symm (linear_eqv law c)) (lawP.refl Q)) ih)))
            (lawP.trans (prove P lawP
                (.cons Y (.cons (C c) (.cons (C v) (.cons p (.cons (C a) (.nil P))))))
                (((e0.sub e1).mul e2).add (e0.mul (e3.sub e2)))
                ((e4.add (e0.mul e3)).sub (e4.add (e1.mul e2))) rfl)
              (lawP.sub_congr (lawP.symm (cons a p)) (lawP.symm whole)))))) p

end CoeffList

/-! ### The quotient matrix at a number -/

namespace RangeMatrix

open CoeffList
open Determinant (pick_map pick_congr rel_of_eq)

variable {A B : Type} {relation : A → A → Prop} {relation' : B → B → Prop}
variable {r : CommRingOps A relation} {s : CommRingOps B relation'} {f : A → B}
variable (law : r.Laws) (lawS : s.Laws) (hf : r.toCommSemiringOps.IsHom s.toCommSemiringOps f)
include law lawS hf

/-- The value at the number `y` of the quotient matrix of `p` is the value at the matrix of the
quotient of `p` by `X - y`. -/
theorem aeval_quotientMatrix (n : Nat) (m : Nat → Nat → A) (p : List A) (y : B) (i j : Nat) :
    s.eqv (aeval s.toCommSemiringOps f (quotientMatrix r n m p i j) y)
      (matrixValue s n (fun i j => f (m i j)) (linearQuotient s y (List.map f p)) i j) :=
  let S := s.toCommSemiringOps
  have hom := aeval_isRingHom law lawS hf y
  List.rec (motive := fun p => ∀ i, s.eqv (aeval S f (quotientMatrix r n m p i j) y)
      (matrixValue s n (fun i j => f (m i j)) (linearQuotient s y (List.map f p)) i j))
    (fun _ => hom.map_zero)
    (fun _ p ih i =>
      let Q := quotientMatrix r n m p
      have one : s.eqv (aeval S f (identity (polyRing r) i j) y) (identity s i j) :=
        lawS.trans (rel_of_eq lawS
            (pick_map (fun p => aeval S f p y) (polyRing r).one (polyRing r).zero i j).symm)
          (pick_congr hom.map_one hom.map_zero i j)
      lawS.trans (hom.map_add ((polyRing r).mul p (identity (polyRing r) i j))
          (product (polyRing r) n (fun i j => C (m i j)) Q i j))
        (lawS.add_congr
          (lawS.trans (hom.map_mul p (identity (polyRing r) i j))
            (lawS.mul_congr (rel_of_eq lawS (eval_map f p y).symm) one))
          (lawS.trans (Determinant.map_product hom lawS n (fun i j => C (m i j)) Q i j)
            (RangeRing.sum_congr s lawS _ _ (fun k => lawS.mul_congr
              (aeval_C lawS.toCommSemiringLaws (m i k) y) (ih k)) n)))) p i

end RangeMatrix

end Omega
