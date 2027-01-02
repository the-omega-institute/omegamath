/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Semiring.Polynomial.Map
public import OmegaMath.Algebra.Semiring.Polynomial.RootFactorization
public import OmegaMath.Arithmetic.RatioInterval.Sequence.Ring
public import OmegaMath.Arithmetic.RootIsolation.Multiplicity

/-!
Omega original.

Polynomials with rational coefficients as polynomials over the ring of real numbers. The value at a
real number, computed in that ring, overlaps Horner's interval values. Hence real roots and their
multiplicities are the roots and multiplicities in the sense of the ring, and `(X - x) ^ m` divides
`p` over the real numbers exactly when `x` is a real root of multiplicity at least `m`.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioPolynomial

open CoeffList (Same coeff aeval eval hasse linear)
open FiniteRatio (Le Lt Equivalent zero one)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (point Mem)
open RatioInterval.Sequence (IsDyadic Overlap Approximates RealNumber shift sample)
open RatioInterval.Sequence.RealNumber (ofRatio ring ringLaws ofRatio_isHom Equal)

/-- The ring of polynomials over the real numbers. -/
abbrev realPolynomials : CommRingOps (List RealNumber) (Same ring.toCommSemiringOps) :=
  CoeffList.polyRing ring

/-- The polynomials over the real numbers satisfy the laws of a commutative ring. -/
theorem realPolynomialsLaws : realPolynomials.Laws := CoeffList.polyRingLaws ringLaws

/-- A polynomial with rational coefficients as a polynomial over the real numbers. -/
def toReal (p : List FiniteRatio) : List RealNumber := List.map ofRatio p

/-- The value of a polynomial with rational coefficients at a real number. -/
def realValue (p : List FiniteRatio) (x : RealNumber) : RealNumber :=
  aeval ring.toCommSemiringOps ofRatio p x

/-- Values at approximating ratios approximate the value. -/
theorem approximates_realValue (p : List FiniteRatio) {x : RealNumber} {s : Nat → FiniteRatio}
    (h : Approximates s x.val) : Approximates (fun n => value p (s n)) (realValue p x).val :=
  List.rec (motive := fun p => Approximates (fun n => value p (s n)) (realValue p x).val)
    (Approximates.const zero)
    (fun a _ ih => RatioInterval.Sequence.RealNumber.approximates_add (x := ofRatio a)
      (Approximates.const a) (RatioInterval.Sequence.RealNumber.approximates_mul h ih)) p

/-- Values at approximating ratios approximate Horner's interval values. -/
theorem approximates_evaluate (p : List FiniteRatio) {x : Nat → RatioInterval}
    {s : Nat → FiniteRatio} (h : Approximates s x) :
    Approximates (fun n => value p (s n)) (evaluate p x) := fun k =>
  (h k).elim (fun N hN => ⟨N, fun n l =>
    (RatioInterval.mem_iff_of_ordered (ordered_horner p (x k))).mp
      (value_mem_horner p (RatioInterval.mem_iff.mpr (Or.inl (hN n l))))⟩)

/-- The value of a polynomial at a real number overlaps Horner's interval values. -/
theorem realValue_overlap_evaluate (p : List FiniteRatio) (x : RealNumber) :
    Overlap (realValue p x).val (evaluate p x.val) :=
  (approximates_realValue p x.approximates).overlap (N := Nat.zero)
    (approximates_evaluate p x.approximates) (fun _ _ => equivalent_refl _)

/-- The value of `p` at `x` is `y` exactly when Horner's interval values overlap `y`. -/
theorem realValue_equal_iff (p : List FiniteRatio) (x y : RealNumber) :
    Iff (Equal (realValue p x) y) (Overlap (evaluate p x.val) y.val) :=
  let E := evaluate p x.val
  let f := shift (evaluationShift p x.val)
  have n : RatioInterval.Sequence.Nested E :=
    nested_evaluate p x.property.ordered x.property.nested
  have h := realValue_overlap_evaluate p x
  Iff.intro
    (fun g => RatioInterval.Sequence.overlap_trans n (realValue p x).property.rate
      y.property.nested (RatioInterval.Sequence.overlap_symm h) g)
    (fun g => RatioInterval.Sequence.overlap_trans (J := sample f E)
      (realValue p x).property.nested (isDyadic_horner_evaluationShift p x.property).rate
      y.property.nested
      (RatioInterval.Sequence.overlap_sample (realValue p x).property.nested n h (fun k => k) f)
      (RatioInterval.Sequence.overlap_sample n y.property.nested g f (fun k => k)))

/-- A real number is a real root of `p` exactly when the value of `p` there is zero. -/
theorem isRoot_iff_realValue (p : List FiniteRatio) (x : RealNumber) :
    Iff (IsRoot p x.val) (Equal (realValue p x) ring.zero) :=
  (Iff.intro (fun h => h.zero) (fun h => IsRoot.mk x.property h) :
      Iff (IsRoot p x.val) (Overlap (evaluate p x.val) ring.zero.val)).trans
    (realValue_equal_iff p x ring.zero).symm

/-- **Linear factors over the real numbers.** The power `(X - x) ^ m` divides `p` over the ring of
real numbers exactly when `x` is a real root of the divided-power derivatives of `p` of all orders
below `m`. -/
theorem linear_pow_divides_toReal_iff (p : List FiniteRatio) (x : RealNumber) (m : Nat) :
    Iff (realPolynomials.Divides (realPolynomials.toCommSemiringOps.pow (linear ring x) m)
        (toReal p))
      (∀ k, Nat.lt k m → IsRoot (hasse ratios k p) x.val) :=
  let s := ringLaws.toCommSemiringLaws
  let R := ring.toCommSemiringOps
  have same (k : Nat) : Equal (eval R (hasse R k (toReal p)) x) (realValue (hasse ratios k p) x) :=
    ringLaws.trans (CoeffList.aeval_congr s s (R.isHom_id s)
        (CoeffList.hasse_map s ofRatio_isHom ratiosLaws k p) (ringLaws.refl x))
      (s.of_eq (CoeffList.eval_map ofRatio (hasse ratios k p) x))
  (CoeffList.linear_pow_divides_iff ringLaws x m (toReal p)).trans (Iff.intro
    (fun h k l => (isRoot_iff_realValue _ x).mpr
      (ringLaws.trans (ringLaws.symm (same k)) (h k l)))
    (fun h k l => ringLaws.trans (same k) ((isRoot_iff_realValue _ x).mp (h k l))))

/-- A real number has the multiplicity `m` as a zero of `p` only if `(X - x) ^ m` divides `p` over
the real numbers and the next power does not. -/
theorem HasMultiplicity.divides {p : List FiniteRatio} {x : RealNumber} {m : Nat}
    (h : HasMultiplicity p x.val m) :
    And (realPolynomials.Divides (realPolynomials.toCommSemiringOps.pow (linear ring x) m)
        (toReal p))
      (Not (realPolynomials.Divides
        (realPolynomials.toCommSemiringOps.pow (linear ring x) m.succ) (toReal p))) :=
  And.intro ((linear_pow_divides_toReal_iff p x m).mpr h.below)
    (fun d => h.exact.elim (fun k a =>
      ((linear_pow_divides_toReal_iff p x m.succ).mp d m (Nat.lt_succ_self m)).not_avoidsZero k a))

/-- **Multiplicity and linear factors.** For a nonzero `p` and a positive `m`, a real number `x` is
a zero of `p` of multiplicity `m` exactly when `(X - x) ^ m` divides `p` over the real numbers and
the next power does not. -/
theorem hasMultiplicity_iff_divides {p : List FiniteRatio} (hp : Not (Same ratios p List.nil))
    (x : RealNumber) (m : Nat) :
    Iff (HasMultiplicity p x.val m.succ)
      (And (realPolynomials.Divides (realPolynomials.toCommSemiringOps.pow (linear ring x) m.succ)
          (toReal p))
        (Not (realPolynomials.Divides
          (realPolynomials.toCommSemiringOps.pow (linear ring x) m.succ.succ) (toReal p)))) :=
  Iff.intro HasMultiplicity.divides (fun h =>
    have below := (linear_pow_divides_toReal_iff p x m.succ).mp h.left
    have root : IsRoot p x.val :=
      (below Nat.zero (Nat.succ_pos m)).of_same (CoeffList.hasse_zero ratiosLaws p)
    (root.exists_multiplicity hp).elim (fun n hn =>
      have le : Nat.le m.succ n := (Nat.lt_or_ge n m.succ).elim (fun l => hn.left.exact.elim
        (fun k a => False.elim ((below n l).not_avoidsZero k a))) (fun l => l)
      have ge : Nat.le n m.succ := (Nat.lt_or_ge m.succ n).elim
        (fun l => False.elim (h.right ((linear_pow_divides_toReal_iff p x _).mpr
          (fun k hk => hn.left.below k (Nat.lt_of_lt_of_le hk l))))) (fun l => l)
      Eq.subst (motive := HasMultiplicity p x.val) (Nat.le_antisymm ge le) hn.left))

end Omega.RatioPolynomial
