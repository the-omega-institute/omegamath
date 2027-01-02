/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Determinant.Domain
public import OmegaMath.Algebra.Determinant.Residual
public import OmegaMath.Arithmetic.RootIsolation.Eigenvalues
public import OmegaMath.Arithmetic.RootIsolation.RootField

/-!
Omega original.

Eigenvectors for the real eigenvalues of a rational matrix. An entry of such a vector is the value
at the eigenvalue of a polynomial with rational coefficients. A real number is an eigenvalue if and
only if it has an eigenvector of this kind, and elimination computes one for each computed interval.
The rational vectors read off at the points of the enclosures of an eigenvalue satisfy the
eigenvector equations with an error that tends to zero. The module `ApproximateEigenvector` proves
that only real eigenvalues have approximate eigenvectors with this property.
-/

noncomputable section

@[expose] public section

namespace Omega.RationalMatrix

open CoeffList (C X)
open CommRingOps (Divides)
open FiniteRatio (Le Lt Equivalent zero one equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Mem)
open RatioInterval.Sequence (IsDyadic)
open RatioPolynomial (ratios ratiosLaws polynomials polynomialsLaws IsRoot value valuesAt
  valuesAtLaws EqualAt equalAt_of_same equalAt_zero_iff)
open Determinant (charpoly det IsEigenvector residual shifted)

/-- The entries of a rational matrix as constant polynomials. -/
def constants (m : Nat → Nat → FiniteRatio) (i j : Nat) : List FiniteRatio := C (m i j)

/-- The values at the real number `x` of the first `n` polynomials of `v` form an eigenvector of the
rational matrix `m` for `x`: one of the values is not zero, and `m v = x v`. -/
def IsRealEigenvector (n : Nat) (m : Nat → Nat → FiniteRatio) (x : Nat → RatioInterval)
    (v : Nat → List FiniteRatio) : Prop :=
  IsEigenvector (valuesAt x) n (constants m) (X ratios) v

/-- At a real number, polynomials that are equal have equal values. -/
private theorem same_isHom {x : Nat → RatioInterval} (hx : IsDyadic x) :
    polynomials.toCommSemiringOps.IsHom (valuesAt x).toCommSemiringOps (fun p => p) :=
  have l := valuesAtLaws hx
  ⟨fun _ _ h => equalAt_of_same hx h, ⟨l.refl _, l.refl _⟩, fun _ _ => l.refl _,
    fun _ _ => l.refl _⟩

/-- A real number is an eigenvalue exactly when the determinant of `X 1 - m` has the value zero
there. -/
private theorem isEigenvalue_iff_det {n : Nat} {m : Nat → Nat → FiniteRatio}
    {x : Nat → RatioInterval} (hx : IsDyadic x) :
    Iff (IsEigenvalue n m x) ((valuesAt x).eqv
      (det (valuesAt x) n (shifted (valuesAt x) (X ratios) (constants m))) (valuesAt x).zero) :=
  have l := valuesAtLaws hx
  have e : (valuesAt x).eqv (charpoly rationalRing n m)
      (det (valuesAt x) n (shifted (valuesAt x) (X ratios) (constants m))) :=
    Determinant.map_det (same_isHom hx) polynomialsLaws l n
      (shifted polynomials (X ratios) (constants m))
  Iff.trans equalAt_zero_iff.symm (Iff.intro (fun h => l.trans (l.symm e) h) (fun h => l.trans e h))

/-- **Real eigenvectors.** A real number `x` is an eigenvalue of a rational matrix if and only if
the matrix has an eigenvector for `x` whose entries are values at `x` of polynomials with rational
coefficients. -/
theorem isEigenvalue_iff_eigenvector (n : Nat) (m : Nat → Nat → FiniteRatio)
    {x : Nat → RatioInterval} (hx : IsDyadic x) :
    Iff (IsEigenvalue n m x) (Exists (IsRealEigenvector n m x)) :=
  have l := valuesAtLaws hx
  let R := valuesAt x
  have domain : ∀ (a b : List FiniteRatio), R.eqv (R.mul a b) R.zero →
      Or (R.eqv a R.zero) (R.eqv b R.zero) := fun _ _ h =>
    RatioPolynomial.noZeroDivisors_valuesAt x h
  Iff.intro
    (fun h =>
      let ⟨v, ne, zero⟩ := (Determinant.det_eq_zero_iff_of_domain l
        (h.decidableZero_valuesAt (charpoly_ne_zero n m)) (fun {a b} => domain a b)
        (RatioPolynomial.one_ne_zero_valuesAt x) n _).mp ((isEigenvalue_iff_det hx).mp h)
      ⟨v, ne, (Determinant.scalesBy_iff l n _ _ v).mpr zero⟩)
    (fun ⟨v, ⟨_, hj, ne⟩, scales⟩ => (isEigenvalue_iff_det hx).mpr
      ((domain _ _ (Determinant.det_mul_of_sendsToZero l n _
        ((Determinant.scalesBy_iff l n _ _ v).mp scales) hj)).elim (fun z => z)
        (fun z => False.elim (ne z))))

/-! ### Computed eigenvectors -/

/-- The eigenvector for the real eigenvalue in a computed interval, found by elimination over the
field of the values at this eigenvalue. -/
def eigenvectorIn (n : Nat) (m : Nat → Nat → FiniteRatio) {I : RatioInterval}
    (h : List.Mem I (eigenvalueIntervals n m)) : Nat → List FiniteRatio :=
  Determinant.eigenvector
    (f := RatioPolynomial.rootField (RatioPolynomial.separablePart (charpoly rationalRing n m)) I)
    (RatioPolynomial.rootFieldTest _ h) n (constants m) (X ratios)

/-- For every computed interval the computed vector is an eigenvector for the real eigenvalue in
it. -/
theorem isRealEigenvector_eigenvectorIn (n : Nat) (m : Nat → Nat → FiniteRatio)
    {I : RatioInterval} (h : List.Mem I (eigenvalueIntervals n m)) :
    IsRealEigenvector n m (eigenvalueIn n m I) (eigenvectorIn n m h) :=
  let t := RatioPolynomial.rootFieldTest _ h
  have law := RatioPolynomial.rootFieldLaws _ h
  have eigen : IsEigenvalue n m (eigenvalueIn n m I) :=
    (RatioPolynomial.realRoots_root_unique (charpoly_ne_zero n m) h).left.left
  ⟨(Determinant.det_eq_zero_iff_kernelVector t law n _).mp
      ((isEigenvalue_iff_det eigen.isDyadic).mp eigen),
    (Determinant.scalesBy_iff law.ring n _ _ _).mpr
      (Determinant.kernelVector_sendsToZero t law n _)⟩

/-! ### Rational approximations -/

/-- The error of the eigenvector equations for polynomials has as its value at a rational number the
error for the values. -/
theorem value_residual (n : Nat) (m : Nat → Nat → FiniteRatio) (v : Nat → List FiniteRatio)
    (y : FiniteRatio) (i : Nat) :
    Equivalent (value (residual polynomials n (constants m) (X ratios) v i) y)
      (residual rationalRing n m y (fun j => value (v j) y) i) :=
  let l := rationalRingLaws
  let R := rationalRing.toCommSemiringOps
  have hom := CoeffList.eval_isRingHom l y
  have hid := R.isHom_id l.toCommSemiringLaws
  equivalent_trans (hom.map_sub polynomialsLaws l _ _) (l.sub_congr
    (equivalent_trans (Determinant.map_product hom l n (constants m) (fun k _ => v k) i Nat.zero)
      (RangeRing.sum_congr rationalRing l _ _ (fun k => l.mul_congr
        (CoeffList.aeval_C l.toCommSemiringLaws (m i k) y) (l.refl _)) n))
    (equivalent_trans (hom.map_mul (X ratios) (v i)) (l.mul_congr
      (CoeffList.aeval_X l.toCommSemiringLaws hid y) (l.refl _))))

/-- A bound that is reached from some level on for each of the first `n` indices is reached for all
of them together. -/
private theorem eventually_all {P : Nat → Nat → Prop} (n : Nat)
    (h : ∀ i, Nat.lt i n → Exists fun N => ∀ k, Nat.le N k → P i k) :
    Exists fun N => ∀ k, Nat.le N k → ∀ i, Nat.lt i n → P i k :=
  Nat.rec (motive := fun n => (∀ i, Nat.lt i n → Exists fun N => ∀ k, Nat.le N k → P i k) →
      Exists fun N => ∀ k, Nat.le N k → ∀ i, Nat.lt i n → P i k)
    (fun _ => ⟨Nat.zero, fun _ _ i hi => False.elim (Nat.not_succ_le_zero i hi)⟩)
    (fun n ih h =>
      let ⟨M, hM⟩ := ih (fun i hi => h i (Nat.le_succ_of_le hi))
      let ⟨N, hN⟩ := h n (Nat.le_refl n.succ)
      ⟨Nat.max M N, fun k hk i hi => (Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ hi)).elim
        (fun e => Eq.subst (motive := fun i => P i k) e.symm
          (hN k (Nat.le_trans (Nat.le_max_right M N) hk)))
        (fun l => hM k (Nat.le_trans (Nat.le_max_left M N) hk) i l)⟩) n h

/-- At the rational points of the enclosures of a real eigenvalue, the values of an eigenvector form
approximate eigenvectors: the absolute value of one fixed entry stays above a positive number, and
the errors in all equations tend to zero. -/
theorem IsRealEigenvector.approximate {n : Nat} {m : Nat → Nat → FiniteRatio}
    {x : Nat → RatioInterval} {v : Nat → List FiniteRatio} (hx : IsEigenvalue n m x)
    (h : IsRealEigenvector n m x v) :
    Exists fun j => Exists fun c => And (And (Nat.lt j n) (Lt zero c)) (∀ ε, Lt zero ε →
      Exists fun N => ∀ k, Nat.le N k → ∀ y, Mem y (x k) → And (Le c (value (v j) y).abs)
        (∀ i, Nat.lt i n → Le (residual rationalRing n m y (fun j => value (v j) y) i).abs ε)) :=
  let ⟨j, hj, ne⟩ := h.nonzero
  let ⟨K, away⟩ := (hx.isRoot_or_avoidsZero (charpoly_ne_zero n m) (v j)).resolve_left
    (fun z => ne (equalAt_zero_iff.mpr z))
  let ⟨c, hc, large⟩ := (RatioPolynomial.away_of_avoidsZero (v j) away).abs
  ⟨j, c, ⟨hj, hc⟩, fun ε hε =>
    let ⟨N, hN⟩ := eventually_all (P := fun i k => ∀ y, Mem y (x k) →
        Le (residual rationalRing n m y (fun j => value (v j) y) i).abs ε) n (fun i hi =>
      have root : IsRoot (residual polynomials n (constants m) (X ratios) v i) x := h.scales i hi
      let ⟨N, hN⟩ := root.vanishes ε hε
      ⟨N, fun k hk y hy => FiniteRatio.le_congr
        (FiniteRatio.abs_congr (value_residual n m v y i)) (equivalent_refl ε) (hN k hk y hy)⟩)
    ⟨Nat.max K N, fun k hk y hy => ⟨large y (RatioInterval.mem_of_inside (hx.isDyadic.ordered k)
        (hx.isDyadic.nested K k (Nat.le_trans (Nat.le_max_left K N) hk)) hy),
      fun i hi => hN k (Nat.le_trans (Nat.le_max_right K N) hk) i hi y hy⟩⟩⟩

end Omega.RationalMatrix
