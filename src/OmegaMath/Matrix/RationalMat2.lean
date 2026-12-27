/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Arithmetic.RatioInterval.QuadraticRoots

/-!
Omega original.

Two by two matrices of exact ratios with their characteristic polynomial `x² - tr x + det`. A
rational number is an eigenvalue exactly when it is a zero of this polynomial, and at every other
ratio the value of the polynomial is the error of an explicit approximate eigenvector.
-/

noncomputable section

@[expose] public section

namespace Omega

open Omega.Polynomial (Variables prove e0 e1 e2 e3 e4 e5 e6)
open FiniteRatio (Le Lt Equivalent zero one)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval.Quadratic (monic value value_eq discriminant)

/-- A matrix of exact ratios with entries listed in row order. -/
structure RationalMat2 where
  a : FiniteRatio
  b : FiniteRatio
  c : FiniteRatio
  d : FiniteRatio

namespace RationalMat2

/-- The sum of the diagonal entries. -/
def trace (A : RationalMat2) : FiniteRatio := A.a.add A.d

/-- The determinant `a d - b c`. -/
def det (A : RationalMat2) : FiniteRatio := (A.a.mul A.d).sub (A.b.mul A.c)

/-- The matrix `x 1 - A`. -/
def shifted (A : RationalMat2) (x : FiniteRatio) : RationalMat2 :=
  ⟨x.sub A.a, A.b.neg, A.c.neg, x.sub A.d⟩

/-- The coefficients of the characteristic polynomial, constant coefficient first. -/
def characteristic (A : RationalMat2) : List FiniteRatio := monic A.trace A.det

/-- The discriminant of the characteristic polynomial. -/
def disc (A : RationalMat2) : FiniteRatio := discriminant A.trace A.det

/-- The off-diagonal entries have the same value. -/
def Symmetric (A : RationalMat2) : Prop := Equivalent A.b A.c

/-- The vector `(v, w)` is not zero and `A (v, w) = x (v, w)`. -/
structure IsEigenvector (A : RationalMat2) (x v w : FiniteRatio) : Prop where
  nonzero : Not (And (Equivalent v zero) (Equivalent w zero))
  first : Equivalent ((A.a.mul v).add (A.b.mul w)) (x.mul v)
  second : Equivalent ((A.c.mul v).add (A.d.mul w)) (x.mul w)

private abbrev vars (A : RationalMat2) (x v w : FiniteRatio) : Variables FiniteRatio :=
  .cons A.a (.cons A.b (.cons A.c (.cons A.d (.cons x (.cons v (.cons w
    (Variables.nil rationalRing)))))))

/-- The value of the characteristic polynomial at `x` is the determinant of `x 1 - A`. -/
theorem det_shifted (A : RationalMat2) (x : FiniteRatio) :
    Equivalent (A.shifted x).det (RatioPolynomial.value A.characteristic x) :=
  equivalent_trans
    (prove rationalRing rationalRingLaws (vars A x zero zero)
      (.sub (.mul (.sub e4 e0) (.sub e4 e3)) (.mul (.neg e1) (.neg e2)))
      (.add (.sub (.mul e4 e4) (.mul (.add e0 e3) e4)) (.sub (.mul e0 e3) (.mul e1 e2))) rfl)
    (equivalent_symm (value_eq A.trace A.det x))

/-- The discriminant is `(a - d)² + 4 b c`. -/
theorem disc_eq (A : RationalMat2) :
    let p := A.b.mul A.c
    Equivalent A.disc (((A.a.sub A.d).mul (A.a.sub A.d)).add ((p.add p).add (p.add p))) :=
  prove rationalRing rationalRingLaws (vars A zero zero zero)
    (.sub (.mul (.add e0 e3) (.add e0 e3))
      (.add (.add (.sub (.mul e0 e3) (.mul e1 e2)) (.sub (.mul e0 e3) (.mul e1 e2)))
        (.add (.sub (.mul e0 e3) (.mul e1 e2)) (.sub (.mul e0 e3) (.mul e1 e2)))))
    (.add (.mul (.sub e0 e3) (.sub e0 e3))
      (.add (.add (.mul e1 e2) (.mul e1 e2)) (.add (.mul e1 e2) (.mul e1 e2)))) rfl

/-- For every ratio `x` the vector `(b, x - a)` satisfies the first eigenvector equation exactly,
and the second one with the error `-χ(x)`, where `χ` is the characteristic polynomial.
The vector is zero exactly when `b = 0` and `x = a`; then the statement says nothing. -/
theorem residual (A : RationalMat2) (x : FiniteRatio) :
    let v := A.b
    let w := x.sub A.a
    And (Equivalent (((A.a.mul v).add (A.b.mul w)).sub (x.mul v)) zero)
      (Equivalent (((A.c.mul v).add (A.d.mul w)).sub (x.mul w))
        (RatioPolynomial.value A.characteristic x).neg) :=
  And.intro
    (prove rationalRing rationalRingLaws (vars A x zero zero)
      (.sub (.add (.mul e0 e1) (.mul e1 (.sub e4 e0))) (.mul e4 e1)) .zero rfl)
    (equivalent_trans
      (prove rationalRing rationalRingLaws (vars A x zero zero)
        (.sub (.add (.mul e2 e1) (.mul e3 (.sub e4 e0))) (.mul e4 (.sub e4 e0)))
        (.neg (.sub (.mul (.sub e4 e0) (.sub e4 e3)) (.mul (.neg e1) (.neg e2)))) rfl)
      (FiniteRatio.neg_congr (A.det_shifted x)))

private theorem of_sub_zero {x y : FiniteRatio} (h : Equivalent (x.sub y) zero) :
    Equivalent x y :=
  equivalent_trans (equivalent_symm (FiniteRatio.sub_add_cancel x y))
    (equivalent_trans (FiniteRatio.add_congr h (equivalent_refl y)) (rationalRingLaws.zero_add y))

private theorem sub_zero_of {x y : FiniteRatio} (h : Equivalent x y) :
    Equivalent (x.sub y) zero :=
  equivalent_trans (FiniteRatio.add_congr h (equivalent_refl _)) (FiniteRatio.sub_self y)

/-- A combination of two ratios equal to zero is zero. -/
private theorem combination {p q r s : FiniteRatio} (hp : Equivalent p zero)
    (hq : Equivalent q zero) : Equivalent ((r.mul p).add (s.mul q)) zero :=
  equivalent_trans (FiniteRatio.add_congr
      (FiniteRatio.mul_eq_zero_iff.mpr (Or.inr hp)) (FiniteRatio.mul_eq_zero_iff.mpr (Or.inr hq)))
    (rationalRingLaws.add_zero zero)

/-- A ratio is an eigenvalue, with a nonzero rational eigenvector, exactly when it is a zero of the
characteristic polynomial. -/
theorem eigenvalue_iff (A : RationalMat2) (x : FiniteRatio) :
    Iff (Exists (fun v => Exists (IsEigenvector A x v)))
      (Equivalent (RatioPolynomial.value A.characteristic x) zero) :=
  Iff.intro
    (fun h => h.elim (fun v h => h.elim (fun w h =>
      let D := (A.shifted x).det
      let p := ((A.a.mul v).add (A.b.mul w)).sub (x.mul v)
      let q := ((A.c.mul v).add (A.d.mul w)).sub (x.mul w)
      have hp : Equivalent p zero := sub_zero_of h.first
      have hq : Equivalent q zero := sub_zero_of h.second
      have dv : Equivalent (D.mul v) zero := equivalent_trans
        (prove rationalRing rationalRingLaws (vars A x v w)
          (.mul (.sub (.mul (.sub e4 e0) (.sub e4 e3)) (.mul (.neg e1) (.neg e2))) e5)
          (.add (.mul (.sub e3 e4) (.sub (.add (.mul e0 e5) (.mul e1 e6)) (.mul e4 e5)))
            (.mul (.neg e1) (.sub (.add (.mul e2 e5) (.mul e3 e6)) (.mul e4 e6)))) rfl)
        (combination hp hq)
      have dw : Equivalent (D.mul w) zero := equivalent_trans
        (prove rationalRing rationalRingLaws (vars A x v w)
          (.mul (.sub (.mul (.sub e4 e0) (.sub e4 e3)) (.mul (.neg e1) (.neg e2))) e6)
          (.add (.mul (.neg e2) (.sub (.add (.mul e0 e5) (.mul e1 e6)) (.mul e4 e5)))
            (.mul (.sub e0 e4) (.sub (.add (.mul e2 e5) (.mul e3 e6)) (.mul e4 e6)))) rfl)
        (combination hp hq)
      have z : Equivalent D zero := (FiniteRatio.mul_eq_zero_iff.mp dv).elim (fun e => e)
        (fun hv => (FiniteRatio.mul_eq_zero_iff.mp dw).elim (fun e => e)
          (fun hw => False.elim (h.nonzero (And.intro hv hw))))
      equivalent_trans (equivalent_symm (A.det_shifted x)) z)))
    (fun h =>
      have z : Equivalent (A.shifted x).det zero := equivalent_trans (A.det_shifted x) h
      have r := A.residual x
      (FiniteRatio.equivalent_or_not A.b zero).elim
        (fun hb => (FiniteRatio.equivalent_or_not (x.sub A.d) zero).elim
          (fun hd => Exists.intro zero (Exists.intro one (IsEigenvector.mk
            (fun e => FiniteRatio.ne_zero_of_pos FiniteRatio.zero_lt_one e.right)
            (equivalent_trans (FiniteRatio.add_congr (rationalRingLaws.mul_zero A.a)
                (equivalent_trans (rationalRingLaws.mul_one A.b) hb))
              (equivalent_trans (rationalRingLaws.add_zero zero)
                (equivalent_symm (rationalRingLaws.mul_zero x))))
            (equivalent_trans (FiniteRatio.add_congr (rationalRingLaws.mul_zero A.c)
                (rationalRingLaws.mul_one A.d))
              (equivalent_trans (rationalRingLaws.zero_add A.d)
                (equivalent_trans (equivalent_symm (of_sub_zero hd))
                  (equivalent_symm (rationalRingLaws.mul_one x))))))))
          (fun hd => Exists.intro (x.sub A.d) (Exists.intro A.c (IsEigenvector.mk
            (fun e => hd e.left)
            (of_sub_zero (equivalent_trans
              (prove rationalRing rationalRingLaws (vars A x zero zero)
                (.sub (.add (.mul e0 (.sub e4 e3)) (.mul e1 e2)) (.mul e4 (.sub e4 e3)))
                (.neg (.sub (.mul (.sub e4 e0) (.sub e4 e3)) (.mul (.neg e1) (.neg e2)))) rfl)
              (equivalent_trans (FiniteRatio.neg_congr z) FiniteRatio.neg_zero)))
            (prove rationalRing rationalRingLaws (vars A x zero zero)
              (.add (.mul e2 (.sub e4 e3)) (.mul e3 e2)) (.mul e4 e2) rfl)))))
        (fun hb => Exists.intro A.b (Exists.intro (x.sub A.a) (IsEigenvector.mk
          (fun e => hb e.left) (of_sub_zero r.left)
          (of_sub_zero (equivalent_trans r.right
            (equivalent_trans (FiniteRatio.neg_congr h) FiniteRatio.neg_zero)))))))

private theorem square_nonneg (x : FiniteRatio) : Le zero (x.mul x) :=
  (FiniteRatio.le_total zero x).elim (fun h => FiniteRatio.mul_nonneg h h)
    (fun h => FiniteRatio.le_congr (rationalRingLaws.mul_zero x) (equivalent_refl _)
      (FiniteRatio.mul_le_mul_of_nonpos_left h h))

private theorem add_nonneg {x y : FiniteRatio} (h : Le zero x) (g : Le zero y) :
    Le zero (x.add y) :=
  FiniteRatio.le_congr (rationalRingLaws.add_zero zero) (equivalent_refl _)
    (FiniteRatio.add_le_add h g)

/-- If the off-diagonal entries have a nonnegative product, the discriminant is nonnegative. -/
theorem disc_nonneg_of_mul_nonneg {A : RationalMat2} (h : Le zero (A.b.mul A.c)) :
    Le zero A.disc :=
  FiniteRatio.le_congr (equivalent_refl zero) (equivalent_symm A.disc_eq)
    (add_nonneg (square_nonneg _) (add_nonneg (add_nonneg h h) (add_nonneg h h)))

/-- The discriminant of a symmetric matrix is nonnegative. -/
theorem disc_nonneg_of_symmetric {A : RationalMat2} (h : A.Symmetric) : Le zero A.disc :=
  disc_nonneg_of_mul_nonneg (FiniteRatio.le_congr (equivalent_refl zero)
    (FiniteRatio.mul_congr (equivalent_refl A.b) h) (square_nonneg A.b))

end RationalMat2

end Omega
