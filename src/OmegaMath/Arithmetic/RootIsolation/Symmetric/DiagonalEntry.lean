/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Matrix.PrincipalSubmatrix
public import OmegaMath.Arithmetic.RootIsolation.Symmetric.MinimalPolynomial
public import OmegaMath.Arithmetic.RootIsolation.Symmetric.ReversedChain

/-!
Omega original.

A symmetric rational matrix `m` and the matrix without the row and the column `t`. The function that
maps a polynomial `f` to the entry of `f (m)` with the indices `t` and `t` is linear and at least
zero at squares. Its orthogonal chain stops at a polynomial `p` for which the row `t` of `p (m)` is
zero. Let `q` be the last member of the chain that leaves out the first coefficients. Then the two
characteristic polynomials are `p g` and `q g` with the same factor `g`, and the roots of `p` and
`q` are real, different and separate each other.
-/

noncomputable section

@[expose] public section

namespace Omega.RationalMatrix

open CoeffList (Same coeff C linear IsMonic)
open FiniteRatio (Le Lt Equivalent zero one equivalent_refl equivalent_symm equivalent_trans)
open RangeMatrix (product matrixValue SymmetricFor identity scaledQuotient)
open Determinant (charpoly removeIndex)
open Polynomial (prove e0 e1 e2 e3 e4 e5)
open RatioPolynomial (polynomials polynomialsLaws ratios ratiosLaws IsLinear DegreeBelow Null
  orthogonal orthogonalNorm orthogonalPair orthogonalA orthogonalB orthogonalDegree degree
  realRoots realRoot chain chainBefore Interlaces)

/-- The entry with the indices `t` and `t` of the value of the polynomial `p` at a matrix. -/
def diagonalValue (n : Nat) (m : Nat → Nat → FiniteRatio) (t : Nat) (p : List FiniteRatio) :
    FiniteRatio := matrixValue rationalRing n m p t t

/-- The diagonal entry of the value at a matrix is a linear function of the polynomial. -/
theorem isLinear_diagonalValue (n : Nat) (m : Nat → Nat → FiniteRatio) {t : Nat}
    (ht : Nat.lt t n) : IsLinear (diagonalValue n m t) :=
  let l := rationalRingLaws
  have same : ∀ i j, Nat.lt i n → Nat.lt j n → Equivalent (m i j) (m i j) := fun _ _ _ _ => l.refl _
  IsLinear.mk (fun h => RangeMatrix.matrixValue_congr l n same h ht t)
    (fun p q => RangeMatrix.matrixValue_add l n m p q t t)
    (fun c p => l.trans (RangeMatrix.matrixValue_congr l n same (polynomialsLaws.symm
        (CoeffList.smul_eqv ratiosLaws c p)) ht t) (RangeMatrix.matrixValue_smul l n m c p t t))

/-- If the row `t` of `f (m)` is zero, then the diagonal entry with the index `t` is zero for all
multiples of `f`. -/
theorem null_of_row {n : Nat} {m : Nat → Nat → FiniteRatio} {t : Nat} (ht : Nat.lt t n)
    {f : List FiniteRatio}
    (row : ∀ k, Nat.lt k n → Equivalent (matrixValue rationalRing n m f t k) zero) :
    Null (diagonalValue n m t) f := fun g =>
  let s := rationalRingLaws.toCommSemiringLaws
  equivalent_trans (RangeMatrix.matrixValue_mul rationalRingLaws n m f g ht t)
    (s.sum_eq_zero n (fun k hk => s.mul_of_left_zero (row k hk) _))

/-- The degree of the last polynomial in the orthogonal chain of the diagonal entry. -/
def diagonalDegree (n : Nat) (m : Nat → Nat → FiniteRatio) (t : Nat) : Nat :=
  orthogonalDegree (diagonalValue n m t) n

/-- The norms before the index `diagonalDegree n m t` are not zero, and the norm at this index is
zero. This holds for every matrix. -/
theorem orthogonalNorm_diagonalDegree (n : Nat) (m : Nat → Nat → FiniteRatio) {t : Nat}
    (ht : Nat.lt t n) : And (∀ k, Nat.lt k (diagonalDegree n m t) →
        Not (Equivalent (orthogonalNorm (diagonalValue n m t) k) zero))
      (Equivalent (orthogonalNorm (diagonalValue n m t) (diagonalDegree n m t)) zero) :=
  RatioPolynomial.orthogonalNorm_orthogonalDegree (isLinear_diagonalValue n m ht)
    ⟨Determinant.coeff_charpoly_size rationalRingLaws n m,
      fun _ hj => Determinant.coeff_charpoly_of_lt rationalRingLaws hj m⟩
    (null_of_row ht (fun k hk => annihilates_charpoly n m t k ht hk))

private theorem diagonalValue_one (n : Nat) (m : Nat → Nat → FiniteRatio) (t : Nat) :
    Equivalent (diagonalValue n m t polynomials.one) one :=
  let l := rationalRingLaws
  l.trans (RangeMatrix.matrixValue_C l n m one t t)
    (l.trans (l.one_mul _) (Determinant.identity_self l t))

/-- **The common chain.** Let `a` and `b` be the coefficients of the orthogonal chain of the
diagonal entry with the index `t`, and let `k` be smaller than its last index. Then
`scaledQuotient` of the member with the index `k + 1` is the characteristic polynomial times the
member with the index `k` of the chain that leaves out `a 0` and `b 0`. -/
theorem scaledQuotient_orthogonal (n : Nat) (m : Nat → Nat → FiniteRatio) {t : Nat}
    (ht : Nat.lt t n) (k : Nat) (hk : Nat.lt k (diagonalDegree n m t)) :
    let φ := diagonalValue n m t
    let a := fun k : Nat => orthogonalA φ (orthogonalPair φ k.succ)
    let b := fun k : Nat => orthogonalB φ (orthogonalPair φ k.succ)
    let χ := charpoly rationalRing n m
    And (Same ratios (scaledQuotient rationalRing n m t (orthogonal φ k.succ))
        (polynomials.mul χ (chain a b k)))
      (Same ratios (scaledQuotient rationalRing n m t (orthogonal φ k))
        (polynomials.mul χ (chainBefore a b k))) :=
  let P := polynomialsLaws
  let l := rationalRingLaws
  let φ := diagonalValue n m t
  let A := fun k : Nat => orthogonalA φ (orthogonalPair φ k)
  let B := fun k : Nat => orthogonalB φ (orthogonalPair φ k)
  let a := fun k : Nat => A k.succ
  let b := fun k : Nat => B k.succ
  let χ := charpoly rationalRing n m
  let Q := scaledQuotient rationalRing n m t
  have hφ := isLinear_diagonalValue n m ht
  have none := (orthogonalNorm_diagonalDegree n m ht).left
  have empty : Same ratios List.nil polynomials.zero := P.symm (CoeffList.C_zero ratiosLaws)
  have step : ∀ k, Same ratios (Q (orthogonal φ k.succ))
      (polynomials.add (polynomials.sub (polynomials.mul (linear rationalRing (A k))
          (Q (orthogonal φ k))) (polynomials.mul (C (B k)) (Q (orthogonalPair φ k).fst)))
        (polynomials.mul χ (C (φ (orthogonal φ k))))) := fun k =>
    RangeMatrix.scaledQuotient_recurrence l n m ht (A k) (B k) _ _
  have orth : ∀ k : Nat, Nat.lt k.succ (diagonalDegree n m t) →
      Equivalent (φ (orthogonal φ k.succ)) zero := fun k hk =>
    have low := (IsMonic.one (r := rationalRing) l).above
    l.trans (hφ.congr (P.symm (P.mul_one _)))
      (l.trans (RatioPolynomial.orthogonal_apply hφ k.succ
          (fun j hj => none j (Nat.lt_trans hj hk)) (g := polynomials.one)
          (fun j hj => low j (Nat.lt_of_lt_of_le (Nat.succ_pos _) hj)))
        (l.trans (l.mul_congr (low k.succ (Nat.succ_pos k)) (l.refl _)) (l.zero_mul _)))
  Nat.rec (motive := fun k => Nat.lt k (diagonalDegree n m t) →
      And (Same ratios (Q (orthogonal φ k.succ)) (polynomials.mul χ (chain a b k)))
        (Same ratios (Q (orthogonal φ k)) (polynomials.mul χ (chainBefore a b k))))
    (fun _ => And.intro
      (P.trans (step Nat.zero) (P.trans (P.add_congr (P.sub_congr
          (P.mul_congr (P.refl _) (RangeMatrix.scaledQuotient_one l n m ht))
          (P.mul_congr (P.refl _) (RangeMatrix.scaledQuotient_nil l n m t)))
          (P.mul_congr (P.refl χ) ((CoeffList.C_isRingHom l).congr (diagonalValue_one n m t))))
        (prove polynomials P (.cons (linear rationalRing (A Nat.zero)) (.cons (C (B Nat.zero))
            (.cons χ (.nil polynomials)))) (((e0.mul .zero).sub (e1.mul .zero)).add (e2.mul .one))
          (e2.mul .one) rfl)))
      (P.trans (RangeMatrix.scaledQuotient_one l n m ht) (P.symm (P.trans
        (P.mul_congr (P.refl χ) empty) (P.mul_zero χ)))))
    (fun k ih hk =>
      have before := ih (Nat.lt_of_succ_lt hk)
      And.intro (P.trans (step k.succ) (P.trans (P.add_congr (P.sub_congr
          (P.mul_congr (P.refl _) before.left) (P.mul_congr (P.refl _) before.right))
          (P.mul_congr (P.refl χ) (P.trans ((CoeffList.C_isRingHom l).congr (orth k hk))
            (P.refl polynomials.zero))))
        (prove polynomials P (.cons (linear rationalRing (A k.succ)) (.cons (C (B k.succ))
            (.cons χ (.cons (chain a b k) (.cons (chainBefore a b k) (.nil polynomials))))))
          (((e0.mul (e2.mul e3)).sub (e1.mul (e2.mul e4))).add (e2.mul .zero))
          (e2.mul ((e0.mul e3).sub (e1.mul e4))) rfl))) before.left) k hk

/-- **The common factor.** Let the rational matrix `m` be symmetric for positive weights. Then there
are polynomials `p`, `q` and `g` such that `p g` is the characteristic polynomial of `m` and `q g`
is the one of the matrix without the row and the column `t`. All roots of `p` and `q` are real and
different, and the roots of `p` and `q` alternate strictly. -/
theorem exists_common_factor {t s : Nat} {w : Nat → FiniteRatio} {m : Nat → Nat → FiniteRatio}
    (pos : PositiveWeights (t.add s).succ w) (h : SymmetricFor rationalRing (t.add s).succ w m) :
    Exists fun p => Exists fun q => Exists fun g =>
      Exists fun hp : Not (Same ratios p List.nil) =>
        Exists fun hq : Not (Same ratios q List.nil) =>
          And (And (Eq (realRoots p hp).length (degree p))
              (Eq (realRoots q hq).length (degree q)))
            (And (Interlaces (List.map (realRoot p) (realRoots p hp))
                (List.map (realRoot q) (realRoots q hq)))
              (And (Same ratios (charpoly rationalRing (t.add s).succ m) (polynomials.mul p g))
                (Same ratios (charpoly rationalRing (t.add s) (removeIndex t m))
                  (polynomials.mul q g)))) :=
  let n := (t.add s).succ
  let φ := diagonalValue n m t
  let P := polynomialsLaws
  let l := rationalRingLaws
  have ht : Nat.lt t n := Nat.lt_succ_of_le (Nat.le_add_right t s)
  have hφ := isLinear_diagonalValue n m ht
  have norms := orthogonalNorm_diagonalDegree n m ht
  let A := fun k : Nat => orthogonalA φ (orthogonalPair φ k)
  let B := fun k : Nat => orthogonalB φ (orthogonalPair φ k)
  have square : ∀ f, Equivalent (φ (polynomials.mul f f)) (product rationalRing n
      (matrixValue rationalRing n m f) (matrixValue rationalRing n m f) t t) :=
    fun f => RangeMatrix.matrixValue_mul l n m f f ht t
  have symmetric := fun f => SymmetricFor.matrixValue l h f
  have nonneg : ∀ f, Le zero (φ (polynomials.mul f f)) := fun f =>
    FiniteRatio.le_congr (equivalent_refl zero) (equivalent_symm (square f))
      (product_self_nonneg pos (symmetric f) ht)
  have row : ∀ k, Nat.lt k n → Equivalent
      (matrixValue rationalRing n m (orthogonal φ (diagonalDegree n m t)) t k) zero :=
    (product_self_eq_zero_iff pos (symmetric _) ht).mp
      (l.trans (l.symm (square _)) norms.right)
  have divides := (RatioPolynomial.null_iff_divides hφ norms.left (null_of_row ht row)).mp
    (null_of_row ht (fun k hk => annihilates_charpoly n m t k ht hk))
  have start : Not (Equivalent (orthogonalNorm φ Nat.zero) zero) := fun z =>
    rationalFieldLaws.one_ne_zero (l.trans (l.symm (l.trans (hφ.congr (P.mul_one _))
      (diagonalValue_one n m t))) z)
  let Goal := Exists fun p => Exists fun q => Exists fun g =>
    Exists fun hp : Not (Same ratios p List.nil) => Exists fun hq : Not (Same ratios q List.nil) =>
      And (And (Eq (realRoots p hp).length (degree p)) (Eq (realRoots q hq).length (degree q)))
        (And (Interlaces (List.map (realRoot p) (realRoots p hp))
            (List.map (realRoot q) (realRoots q hq)))
          (And (Same ratios (charpoly rationalRing n m) (polynomials.mul p g))
            (Same ratios (charpoly rationalRing (t.add s) (removeIndex t m))
              (polynomials.mul q g))))
  have main : ∀ d, Eq (diagonalDegree n m t) d → Goal := fun d =>
    Nat.casesOn (motive := fun d => Eq (diagonalDegree n m t) d → Goal) d
      (fun e => False.elim (start (Eq.subst (motive := fun d =>
        Equivalent (orthogonalNorm φ d) zero) e norms.right)))
      (fun d e =>
        let p := orthogonal φ d.succ
        let q := chain (fun k => A k.succ) (fun k => B k.succ) d
        have positive : ∀ k, Nat.lt Nat.zero k → Nat.lt k d.succ → Lt zero (B k) :=
          fun k g l => RatioPolynomial.orthogonalB_pos nonneg norms.left k g
            (Eq.subst (motive := Nat.lt k) e.symm l)
        have mp : IsMonic rationalRing p d.succ :=
          (RatioPolynomial.isMonic_orthogonalPair φ d.succ).left
        have mq : IsMonic rationalRing q d := RatioPolynomial.isMonic_chain _ _ d
        have hp := (RatioPolynomial.degree_of_isMonic mp).left
        have hq := (RatioPolynomial.degree_of_isMonic mq).left
        have ep : Same ratios p (chain A B d.succ) := polynomialsLaws.toCommSemiringLaws.of_eq
          (congrArg Prod.snd (RatioPolynomial.orthogonalPair_eq_chainPair φ d.succ))
        have rp := RatioPolynomial.length_realRoots_chain positive hp ep
        have rq := RatioPolynomial.length_realRoots_chain (a := fun k => A k.succ)
          (b := fun k => B k.succ)
          (fun k _ l => positive k.succ (Nat.succ_pos k) (Nat.succ_lt_succ l)) hq (P.refl q)
        have quotient := (scaledQuotient_orthogonal n m ht d
          (Eq.subst (motive := Nat.lt d) e.symm (Nat.lt_succ_self d))).left
        have smaller := RangeMatrix.scaledQuotient_of_row l t s m (p := p)
          (Eq.subst (motive := fun d => ∀ k, Nat.lt k n →
            Equivalent (matrixValue rationalRing n m (orthogonal φ d) t k) zero) e row)
        have factor : polynomials.Divides p (charpoly rationalRing n m) :=
          Eq.subst (motive := fun d => polynomials.Divides (orthogonal φ d)
            (charpoly rationalRing n m)) e divides
        factor.elim (fun g hg => ⟨p, q, g, hp, hq,
          And.intro (rp.right.trans rp.left.symm) (rq.right.trans rq.left.symm),
          RatioPolynomial.interlaces_realRoots_shortened positive hp ep hq (P.refl q), hg,
          FieldPolynomial.mul_left_cancel (f := rationalField) RatioPolynomial.fieldTest
            rationalFieldLaws hp (P.trans (P.symm smaller) (P.trans quotient
              (P.trans (P.mul_congr hg (P.refl q))
                (prove polynomials P (.cons p (.cons g (.cons q (.nil polynomials))))
                  ((e0.mul e1).mul e2) (e0.mul (e2.mul e1)) rfl))))⟩))
  main _ rfl

end Omega.RationalMatrix
