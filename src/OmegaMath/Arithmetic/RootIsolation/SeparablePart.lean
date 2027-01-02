/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Semiring.Polynomial.SeparablePart
public import OmegaMath.Arithmetic.RootIsolation.SameRoots
public import OmegaMath.Data.FiniteRatio.Reduce

/-!
Omega original.

Division, greatest common divisors and separable parts of polynomials with rational coefficients.
For every nonzero `p` the computed `separablePart p` divides `p`, `p` divides a computed power of
it, and `separation p` consists of two polynomials `u`, `v` with `u q + v q' = 1` for
`q = separablePart p`. Hence `p` and `separablePart p` have the same real roots.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioPolynomial

open FiniteRatio (Equivalent zero one equivalent_refl equivalent_trans)
open CoeffList (Same)

/-- The Boolean test for zero and the lowest terms of ratios, for the field of ratios. -/
abbrev fieldTest : rationalField.semiring.ZeroTest := FiniteRatio.zeroTest

/-! ### Division with remainder -/

/-- The number of coefficients up to the last one that is not zero: the degree plus one, and zero
for the zero polynomial. -/
abbrev size (p : List FiniteRatio) : Nat := CoeffList.size fieldTest p

/-- The coefficient of highest degree, and zero for the zero polynomial. -/
abbrev lead (p : List FiniteRatio) : FiniteRatio := CoeffList.lead fieldTest p

/-- Quotient and remainder of the division of `a` by `b`. -/
abbrev divMod (a b : List FiniteRatio) : FieldPolynomial.Division FiniteRatio :=
  FieldPolynomial.divMod rationalField fieldTest a b

/-- Division with remainder: `a = b q + r` with a remainder smaller than `b`, and no other quotient
and remainder have both properties. -/
theorem divMod_spec (a : List FiniteRatio) {b : List FiniteRatio}
    (hb : Not (Same ratios b List.nil)) :
    And (Same ratios a (polynomials.add (polynomials.mul b (divMod a b).quotient)
      (divMod a b).remainder))
      (And (Nat.lt (size (divMod a b).remainder) (size b))
        (∀ q r, Same ratios a (polynomials.add (polynomials.mul b q) r) →
          Nat.lt (size r) (size b) →
            And (Same ratios q (divMod a b).quotient) (Same ratios r (divMod a b).remainder))) :=
  And.intro (FieldPolynomial.divMod_eqv fieldTest rationalFieldLaws a b)
    (And.intro (FieldPolynomial.size_remainder_lt fieldTest rationalFieldLaws a hb)
      (fun _ _ h hr => FieldPolynomial.divMod_unique fieldTest rationalFieldLaws h hr))

/-! ### The greatest common divisor -/

/-- The result of the extended Euclidean algorithm: a divisor, its two factors `left` and `right`
and the two quotients. -/
abbrev extendedGcd (a b : List FiniteRatio) : FieldPolynomial.ExtendedGcd FiniteRatio :=
  FieldPolynomial.extendedGcd rationalField fieldTest a b

/-- The greatest common divisor, with highest coefficient one unless both polynomials are zero. -/
abbrev gcd (a b : List FiniteRatio) : List FiniteRatio :=
  FieldPolynomial.gcd rationalField fieldTest a b

/-- The greatest common divisor is the combination `u a + v b` with the computed factors, its
divisors are the common divisors of `a` and `b`, and its highest coefficient is one unless both
polynomials are zero. -/
theorem gcd_spec (a b : List FiniteRatio) :
    And (Same ratios (polynomials.add (polynomials.mul (extendedGcd a b).left a)
      (polynomials.mul (extendedGcd a b).right b)) (gcd a b))
      (And (∀ d, Iff (polynomials.Divides d (gcd a b))
          (And (polynomials.Divides d a) (polynomials.Divides d b)))
        (Not (And (Same ratios a List.nil) (Same ratios b List.nil)) →
          Equivalent (lead (gcd a b)) one)) :=
  And.intro (FieldPolynomial.gcd_combination fieldTest rationalFieldLaws a b)
    (And.intro (fun _ => FieldPolynomial.divides_gcd_iff fieldTest rationalFieldLaws)
      (FieldPolynomial.lead_gcd fieldTest rationalFieldLaws))

/-! ### Separations -/

/-- No positive multiple of a ratio that is not zero is zero. -/
theorem torsionFree : ratios.TorsionFree := fun n a h =>
  have nonneg (n : Nat) : FiniteRatio.Le zero (ratios.nsmul n one) :=
    Nat.rec (motive := fun n => FiniteRatio.Le zero (ratios.nsmul n one)) (FiniteRatio.le_refl zero)
      (fun _ ih => FiniteRatio.le_congr (rationalRingLaws.add_zero zero) (equivalent_refl _)
        (FiniteRatio.add_le_add ih (FiniteRatio.le_of_lt FiniteRatio.zero_lt_one))) n
  have pos : FiniteRatio.Lt zero (ratios.nsmul n.succ one) :=
    FiniteRatio.lt_of_le_of_lt (nonneg n)
      (FiniteRatio.lt_add_of_pos FiniteRatio.zero_lt_one (ratios.nsmul n one))
  have product : Equivalent (a.mul (ratios.nsmul n.succ one)) zero :=
    equivalent_trans (ratiosLaws.symm_trans (ratiosLaws.nsmul_mul_right n.succ a one)
      (ratiosLaws.nsmul_congr n.succ (ratiosLaws.mul_one a))) h
  ((rationalFieldLaws.mul_eq_zero_iff fieldTest.zero_or_not).mp product).elim (fun z => z)
    (fun z => False.elim (FiniteRatio.ne_zero_of_pos pos z))

/-- The factors of the extended Euclidean algorithm for `q` and its derivative, when their greatest
common divisor is constant. -/
def separationOfGcd (q : List FiniteRatio) (h : Eq (size (gcd q (derivative q))) Nat.zero.succ) :
    Separation q :=
  ⟨(extendedGcd q (derivative q)).left, (extendedGcd q (derivative q)).right,
    FieldPolynomial.combination_eqv_one fieldTest rationalFieldLaws h⟩

/-- A polynomial has a separation exactly when its greatest common divisor with its derivative is
constant. -/
theorem separation_iff_gcd {q : List FiniteRatio} :
    Iff (Nonempty (Separation q)) (Eq (size (gcd q (derivative q))) Nat.zero.succ) :=
  Iff.intro
    (fun h => h.elim (fun s => (FieldPolynomial.comaximal_iff fieldTest rationalFieldLaws).mp
      ⟨s.left, s.right, s.identity⟩))
    (fun h => ⟨separationOfGcd q h⟩)

/-- If a polynomial has a separation, only nonzero constants have a square that divides it. -/
theorem Separation.divides_one_of_square {q d : List FiniteRatio} (s : Separation q)
    (h : polynomials.Divides (polynomials.mul d d) q) :
    polynomials.Divides d polynomials.one :=
  FieldPolynomial.Separable.divides_one_of_square rationalFieldLaws
    ⟨s.left, s.right, s.identity⟩ h

/-- A polynomial has a separation exactly when only nonzero constants have a square that divides
it. -/
theorem separation_iff_squares (q : List FiniteRatio) :
    Iff (Nonempty (Separation q)) (∀ d, polynomials.Divides (polynomials.mul d d) q →
      polynomials.Divides d polynomials.one) :=
  Iff.intro (fun h _ hd => h.elim (fun s => s.divides_one_of_square hd))
    (fun h => separation_iff_gcd.mpr
      ((FieldPolynomial.separable_iff_gcd fieldTest rationalFieldLaws).mp
        ((FieldPolynomial.separable_iff_squares fieldTest rationalFieldLaws torsionFree q).mpr h)))

/-! ### The separable part -/

/-- The quotient of `p` by the greatest common divisor of `p` and its derivative, with highest
coefficient one. -/
def separablePart (p : List FiniteRatio) : List FiniteRatio :=
  FieldPolynomial.separablePart rationalField fieldTest p

/-- The other factor: `p` is the product of `separablePart p` and `repeatedPart p`. -/
def repeatedPart (p : List FiniteRatio) : List FiniteRatio :=
  FieldPolynomial.repeatedPart rationalField fieldTest p

/-- The size of the greatest common divisor of `p` and its derivative. -/
def separableExponent (p : List FiniteRatio) : Nat :=
  FieldPolynomial.separableExponent rationalField fieldTest p

/-- Polynomials `u` and `v` with `u q + v q' = 1` for the separable part `q` of a nonzero
polynomial. -/
def separation (p : List FiniteRatio) (hp : Not (Same ratios p List.nil)) :
    Separation (separablePart p) :=
  separationOfGcd (separablePart p)
    ((FieldPolynomial.separable_iff_gcd fieldTest rationalFieldLaws).mp
      (FieldPolynomial.separable_separablePart fieldTest rationalFieldLaws hp))

/-- Every polynomial is the product of its separable part and its repeated part. -/
theorem separablePart_mul (p : List FiniteRatio) :
    Same ratios p (polynomials.mul (separablePart p) (repeatedPart p)) :=
  FieldPolynomial.eqv_separablePart_mul fieldTest rationalFieldLaws p

/-- The separable part divides the polynomial. -/
theorem separablePart_divides (p : List FiniteRatio) : polynomials.Divides (separablePart p) p :=
  ⟨repeatedPart p, separablePart_mul p⟩

/-- A nonzero polynomial divides the power of its separable part whose exponent is
`separableExponent p`. -/
theorem divides_pow_separablePart {p : List FiniteRatio} (hp : Not (Same ratios p List.nil)) :
    polynomials.Divides p
      (polynomials.toCommSemiringOps.pow (separablePart p) (separableExponent p)) :=
  FieldPolynomial.divides_power_separablePart fieldTest rationalFieldLaws torsionFree hp

/-- The separable part is the only divisor of a nonzero polynomial that has a separation, has the
highest coefficient one and has a power that the polynomial divides. -/
theorem separablePart_unique {p q : List FiniteRatio} (hp : Not (Same ratios p List.nil))
    (one : Equivalent (lead q) one) (s : Separation q) (hd : polynomials.Divides q p) {n : Nat}
    (hn : polynomials.Divides p (polynomials.toCommSemiringOps.pow q n)) :
    Same ratios q (separablePart p) :=
  FieldPolynomial.separablePart_unique fieldTest rationalFieldLaws torsionFree hp one
    ⟨s.left, s.right, s.identity⟩ hd hn

/-- A nonzero polynomial and its separable part have the same real roots. -/
theorem isRoot_separablePart_iff {p : List FiniteRatio} (hp : Not (Same ratios p List.nil))
    (x : Nat → RatioInterval) : Iff (IsRoot (separablePart p) x) (IsRoot p x) :=
  isRoot_iff_of_divides (separablePart_divides p) (divides_pow_separablePart hp) x

end Omega.RatioPolynomial
