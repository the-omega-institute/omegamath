/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Semiring.Polynomial.LinearFactors
public import OmegaMath.Algebra.Semiring.Hasse

/-!
Omega original.

A linear form on polynomials over a commutative ring is determined by its values at one monic
polynomial of each degree.
-/

noncomputable section

@[expose] public section

namespace Omega.CoeffList

open Polynomial (prove e0 e1 e2)

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)

/-- A function of polynomials that respects equality, sums and constant factors. -/
structure IsLinearForm (φ : List A → A) : Prop where
  congr : ∀ {p q : List A}, Same r.toCommSemiringOps p q → r.eqv (φ p) (φ q)
  add : ∀ p q, r.eqv (φ ((polyRing r).add p q)) (r.add (φ p) (φ q))
  smul : ∀ c p, r.eqv (φ (CoeffList.smul r.toCommSemiringOps c p)) (r.mul c (φ p))

variable {r} (law : r.Laws)
include law

/-- A linear form is zero at the zero polynomial. -/
theorem IsLinearForm.nil {φ : List A → A} (h : IsLinearForm r φ) : r.eqv (φ List.nil) r.zero :=
  law.trans (h.smul r.zero List.nil) (law.zero_mul _)

/-- A monic polynomial, multiplied by the variable, is a monic polynomial of the next degree. -/
theorem IsMonic.cons_zero {p : List A} {d : Nat} (h : IsMonic r p d) :
    IsMonic r (List.cons r.zero p) d.succ :=
  ⟨h.top, fun k => Nat.casesOn (motive := fun k => Nat.lt d.succ k →
      r.eqv (coeff r.toCommSemiringOps (List.cons r.zero p) k) r.zero) k
    (fun _ => law.refl r.zero) (fun k hk => h.above k (Nat.lt_of_succ_lt_succ hk))⟩

/-- Two linear forms on polynomials are equal when for every degree they agree at some monic
polynomial of this degree. -/
theorem IsLinearForm.eqv_of_isMonic {φ ψ : List A → A} (hφ : IsLinearForm r φ)
    (hψ : IsLinearForm r ψ)
    (family : ∀ d, Exists fun p => And (IsMonic r p d) (r.eqv (φ p) (ψ p))) (f : List A) :
    r.eqv (φ f) (ψ f) :=
  let R := r.toCommSemiringOps
  have lawR : R.Laws := law.toCommSemiringLaws
  let P := polyRing r
  let lawP : P.Laws := polyRingLaws law
  have bounded : ∀ N f, (∀ k, Nat.le N k → r.eqv (coeff R f k) r.zero) → r.eqv (φ f) (ψ f) :=
    fun N => Nat.rec (motive := fun N => ∀ f,
        (∀ k, Nat.le N k → r.eqv (coeff R f k) r.zero) → r.eqv (φ f) (ψ f))
      (fun f h =>
        have empty : Same R f List.nil := fun k => h k (Nat.zero_le k)
        law.trans (hφ.congr empty) (law.trans (hφ.nil law)
          (law.trans (law.symm (hψ.nil law)) (law.symm (hψ.congr empty)))))
      (fun N ih f h => (family N).elim (fun p hp =>
        let c := coeff R f N
        let q := CoeffList.smul R c p
        let g := P.sub f q
        have split : P.eqv f (P.add g q) :=
          prove P lawP (.cons f (.cons q (.nil P))) e0 ((e0.sub e1).add e1) rfl
        have read : ∀ k, r.eqv (coeff R g k) (r.sub (coeff R f k) (r.mul c (coeff R p k))) :=
          fun k => law.trans (coeff_sub law f q k)
            (law.sub_congr (law.refl _) (coeff_smul lawR c p k))
        have lower : ∀ k, Nat.le N k → r.eqv (coeff R g k) r.zero := fun k hk =>
          (Nat.eq_or_lt_of_le hk).elim
            (fun e => Eq.subst (motive := fun k => r.eqv (coeff R g k) r.zero) e
              (law.trans (read N) (law.trans
                (law.sub_congr (law.refl c) (law.mul_congr (law.refl c) hp.left.top))
                (prove r law (.cons c (.nil r))
                  (e0.sub (e0.mul .one)) .zero rfl))))
            (fun l => law.trans (read k) (law.trans
              (law.sub_congr (h k l) (law.mul_congr (law.refl c) (hp.left.above k l)))
              (prove r law (.cons c (.nil r))
                (Polynomial.Expr.zero.sub (e0.mul .zero)) .zero rfl)))
        have value : ∀ {χ : List A → A}, IsLinearForm r χ →
            r.eqv (χ f) (r.add (χ g) (r.mul c (χ p))) := fun hχ =>
          law.trans (hχ.congr split) (law.trans (hχ.add g q)
            (law.add_congr (law.refl _) (hχ.smul c p)))
        law.trans (value hφ) (law.trans
          (law.add_congr (ih g lower) (law.mul_congr (law.refl c) hp.right))
          (law.symm (value hψ))))) N
  bounded f.length f (fun k hk => coeff_eq_zero_of_length_le lawR f k hk)

end Omega.CoeffList
