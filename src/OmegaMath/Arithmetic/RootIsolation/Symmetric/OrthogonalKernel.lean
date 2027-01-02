/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.RootIsolation.Symmetric.OrthogonalChain

/-!
Omega original.

The polynomials that are orthogonal to all polynomials for a linear function `φ`, that is the
polynomials `f` with `φ (f g) = 0` for all `g`. If a monic polynomial of degree `n` is among them,
then the orthogonal chain of `φ` reaches a member with norm zero at an index at most `n`. If this
member is orthogonal to all polynomials as well, then it divides every other such polynomial.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioPolynomial

open CoeffList (Same coeff IsMonic)
open FiniteRatio (Le Lt Equivalent zero equivalent_refl equivalent_symm equivalent_trans)

/-! ### The first zero among finitely many numbers -/

/-- The first index below `n` at which `h` is zero, and `n` if there is none. -/
def firstZero (h : Nat → FiniteRatio) (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) Nat.zero (fun _ d => ifZero (h d) d d.succ) n

/-- The index found is at most `n`, the numbers before it are not zero, and the number at this
index is zero if the index is smaller than `n`. -/
theorem firstZero_spec (h : Nat → FiniteRatio) (n : Nat) :
    And (Nat.le (firstZero h n) n) (And
      (∀ k, Nat.lt k (firstZero h n) → Not (Equivalent (h k) zero))
      (Or (Equivalent (h (firstZero h n)) zero) (Eq (firstZero h n) n))) :=
  Nat.rec (motive := fun n => And (Nat.le (firstZero h n) n) (And
      (∀ k, Nat.lt k (firstZero h n) → Not (Equivalent (h k) zero))
      (Or (Equivalent (h (firstZero h n)) zero) (Eq (firstZero h n) n))))
    (And.intro (Nat.le_refl _) (And.intro
      (fun k l => False.elim (Nat.not_succ_le_zero k l)) (Or.inr rfl)))
    (fun n ih =>
      let d := firstZero h n
      ifZero_elim (h d) (a := d) (b := d.succ) (fun d => And (Nat.le d n.succ) (And
          (∀ k, Nat.lt k d → Not (Equivalent (h k) zero))
          (Or (Equivalent (h d) zero) (Eq d n.succ))))
        (fun z => And.intro (Nat.le.step ih.left) (And.intro ih.right.left (Or.inl z)))
        (fun nz => And.intro (Nat.succ_le_succ ih.left) (And.intro
          (fun k l => (Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ l)).elim
            (fun e => Eq.subst (motive := fun k => Not (Equivalent (h k) zero)) e.symm nz)
            (ih.right.left k))
          (Or.inr (congrArg Nat.succ (ih.right.right.elim (fun z => False.elim (nz z))
            (fun e => e))))))) n

/-! ### Polynomials orthogonal to all polynomials -/

/-- The linear function `φ` is zero at all multiples of the polynomial `f`. -/
def Null (φ : List FiniteRatio → FiniteRatio) (f : List FiniteRatio) : Prop :=
  ∀ g, Equivalent (φ (polynomials.mul f g)) zero

/-- The first index below `n` at which the orthogonal chain of `φ` has a member with norm zero, and
`n` if there is none. -/
def orthogonalDegree (φ : List FiniteRatio → FiniteRatio) (n : Nat) : Nat :=
  firstZero (orthogonalNorm φ) n

variable {φ : List FiniteRatio → FiniteRatio}

/-- Let `φ` be at least zero at all squares, and let the members of the orthogonal chain before the
index `d` have norms different from zero. Then the coefficients `b 1, ..., b (d - 1)` of the chain
are positive. -/
theorem orthogonalB_pos (nonneg : ∀ p, Le zero (φ (polynomials.mul p p))) {d : Nat}
    (none : ∀ k, Nat.lt k d → Not (Equivalent (orthogonalNorm φ k) zero)) (k : Nat)
    (pos : Nat.lt Nat.zero k) (less : Nat.lt k d) :
    Lt zero (orthogonalB φ (orthogonalPair φ k)) :=
  have norm : ∀ k, Nat.lt k d → Lt zero (orthogonalNorm φ k) := fun k hk =>
    (FiniteRatio.equivalent_or_lt_of_le (nonneg (orthogonal φ k))).elim
      (fun e => False.elim (none k hk (equivalent_symm e))) (fun l => l)
  Nat.casesOn (motive := fun k => Nat.lt Nat.zero k → Nat.lt k d →
      Lt zero (orthogonalB φ (orthogonalPair φ k))) k
    (fun l _ => False.elim (Nat.lt_irrefl _ l))
    (fun k _ l => FiniteRatio.mul_pos (norm k.succ l)
      (FiniteRatio.inv_pos_iff.mpr (norm k (Nat.lt_of_succ_lt l)))) pos less

variable (hφ : IsLinear φ)
include hφ

/-- Let `φ` be zero at all multiples of a monic polynomial of degree `n`. Then the orthogonal chain
of `φ` has a member with norm zero at the index `orthogonalDegree φ n`, and no such member before
it. -/
theorem orthogonalNorm_orthogonalDegree {n : Nat} {χ : List FiniteRatio}
    (hχ : IsMonic rationalRing χ n) (null : Null φ χ) :
    And (∀ k, Nat.lt k (orthogonalDegree φ n) → Not (Equivalent (orthogonalNorm φ k) zero))
      (Equivalent (orthogonalNorm φ (orthogonalDegree φ n)) zero) :=
  let N := orthogonalNorm φ
  let l := rationalRingLaws
  have spec := firstZero_spec N n
  And.intro spec.right.left (spec.right.right.elim (fun z => z) (fun e =>
    have before : ∀ j, Nat.lt j n → Not (Equivalent (N j) zero) := fun j hj =>
      spec.right.left j (Eq.subst (motive := Nat.lt j) e.symm hj)
    have value := orthogonal_apply hφ n before (g := χ) hχ.above
    have last : Equivalent (N n) zero := l.trans (l.symm (l.one_mul (N n)))
      (l.trans (l.mul_congr (l.symm hχ.top) (l.refl _)) (l.trans (l.symm value)
        (l.trans (hφ.congr (polynomialsLaws.mul_comm _ χ)) (null _))))
    Eq.subst (motive := fun d => Equivalent (N d) zero) e.symm last))

/-- Let the members of the orthogonal chain before the index `d` have norms different from zero. If
`φ` is zero at all multiples of a polynomial of degree smaller than `d`, then the polynomial is
zero. -/
theorem eq_zero_of_null {d : Nat}
    (none : ∀ k, Nat.lt k d → Not (Equivalent (orthogonalNorm φ k) zero)) {f : List FiniteRatio}
    (small : DegreeBelow f d) (null : Null φ f) : Same ratios f List.nil :=
  have down : ∀ k, Nat.le k d → DegreeBelow f k → Same ratios f List.nil :=
    fun k => Nat.rec (motive := fun k => Nat.le k d → DegreeBelow f k → Same ratios f List.nil)
      (fun _ z j => z j (Nat.zero_le j))
      (fun k ih l z =>
        have value := orthogonal_apply hφ k (fun j hj => none j (Nat.lt_trans hj l)) z
        have top : Equivalent (coeff ratios f k) zero := (FiniteRatio.mul_eq_zero_iff.mp
          (equivalent_trans (equivalent_symm value) (equivalent_trans
            (hφ.congr (polynomialsLaws.mul_comm _ f)) (null _)))).elim (fun z => z)
          (fun z => False.elim (none k l z))
        ih (Nat.le_trans (Nat.le_succ k) l) (fun j hj => (Nat.eq_or_lt_of_le hj).elim
          (fun e => Eq.subst (motive := fun j => Equivalent (coeff ratios f j) zero) e top)
          (z j))) k
  down _ (Nat.le_refl _) small

/-- Let the members of the orthogonal chain before the index `d` have norms different from zero, and
let `φ` be zero at all multiples of the member with the index `d`. Then `φ` is zero at all multiples
of a polynomial `f` exactly when `f` is a multiple of this member. -/
theorem null_iff_divides {d : Nat}
    (none : ∀ k, Nat.lt k d → Not (Equivalent (orthogonalNorm φ k) zero))
    (last : Null φ (orthogonal φ d)) {f : List FiniteRatio} :
    Iff (Null φ f) (polynomials.Divides (orthogonal φ d) f) :=
  let p := orthogonal φ d
  let L := rationalFieldLaws
  let l := rationalRingLaws
  let P := polynomialsLaws
  have hp : IsMonic rationalRing p d := (isMonic_orthogonalPair φ d).left
  have top : Not (Equivalent (coeff ratios p d) zero) := fun z =>
    L.one_ne_zero (equivalent_trans (equivalent_symm hp.top) z)
  have ne : Not (Same ratios p List.nil) := fun z => top (z d)
  ⟨fun null =>
    let D := FieldPolynomial.divMod rationalField fieldTest f p
    have e := FieldPolynomial.divMod_eqv fieldTest L f p
    have small : DegreeBelow D.remainder d := fun _ hj =>
      CoeffList.coeff_eq_zero_of_size_le ratiosLaws fieldTest (Nat.le_trans
        (Nat.le_of_lt_succ (Eq.subst (motive := Nat.lt (CoeffList.size fieldTest D.remainder))
          (CoeffList.size_eq_succ ratiosLaws fieldTest top hp.above)
          (FieldPolynomial.size_remainder_lt fieldTest L f ne))) hj)
    have rest : Null φ D.remainder := fun g =>
      have product : Equivalent (φ (polynomials.mul (polynomials.mul p D.quotient) g)) zero :=
        l.trans (hφ.congr (P.mul_assoc p D.quotient g)) (last _)
      l.trans (l.symm (l.zero_add _)) (l.trans (l.add_congr (l.symm product) (l.refl _))
        (l.trans (l.symm (hφ.add _ _)) (l.trans (hφ.congr (P.trans
          (P.symm (P.add_mul (polynomials.mul p D.quotient) D.remainder g))
          (P.mul_congr (P.symm e) (P.refl g)))) (null g))))
    (FieldPolynomial.divides_iff_remainder fieldTest L ne).mpr
      (eq_zero_of_null hφ none small rest),
  fun d g => d.elim (fun c e => l.trans (hφ.congr (P.trans (P.mul_congr e (P.refl g))
    (P.mul_assoc p c g))) (last _))⟩

end Omega.RatioPolynomial
