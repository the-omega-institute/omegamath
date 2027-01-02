/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.GridScheme.Wave.Residual

/-!
Omega original.

The error bound of the linear wave equation is attained. The function `N t³ + P t⁴ - Q x⁴` solves
`u_tt = u_xx + f` with a polynomial `f`, and the values computed by the scheme differ from it at
every grid point by exactly the bound.
-/

noncomputable section

@[expose] public section

namespace Omega.GridScheme

open Omega.Polynomial (Expr Variables prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one ofNat ofInt)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans add_congr mul_congr)
open FiniteRatio (le_refl le_trans le_congr add_le_add le_of_equivalent ge_of_equivalent)
open FiniteRatio (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)

/-- The coefficients `a`, `b`, `c` at the indices one, two and three. -/
def threeCoefficients (a b c : FiniteRatio) (k : Nat) : FiniteRatio :=
  Nat.casesOn (motive := fun _ => FiniteRatio) k zero (fun k =>
    Nat.casesOn (motive := fun _ => FiniteRatio) k a (fun k =>
      Nat.casesOn (motive := fun _ => FiniteRatio) k b (fun _ => c)))

/-- The function `N t³ + P t⁴ - Q x⁴`. -/
def quartic (P Q N t x : FiniteRatio) : FiniteRatio := (((N.mul ((t.mul t).mul t)).add (P.mul
    (((t.mul t).mul t).mul t))).sub (Q.mul (((x.mul x).mul x).mul x)))

/-- The source `f = u_tt - u_xx - K h²` of the quartic. -/
def quarticForce (h P Q K N t x : FiniteRatio) : FiniteRatio :=
  ((((((((((one.add one).add one).add one).add one).add one).mul N).mul t).add
      (((((((((((((one.add one).add one).add one).add one).add one).add one).add one).add one).add
      one).add one).add one).mul P).mul (t.mul t))).add
      (((((((((((((one.add one).add one).add one).add one).add one).add one).add one).add one).add
      one).add one).add one).mul Q).mul (x.mul x))).sub (K.mul (h.mul h)))

/-- The error bound `δ₀ + (δ₁ + N h²) t + (P + Q + K / 2) h² t²`. -/
def quarticError (h P Q K N δ₀ δ₁ t : FiniteRatio) : FiniteRatio :=
  ((δ₀.add ((δ₁.add (N.mul (h.mul h))).mul t)).add ((((P.add Q).add (K.mul oneHalf)).mul (h.mul
      h)).mul (t.mul t)))

/-- The Taylor coefficients of the quartic in time. -/
def quarticTime (h P N : FiniteRatio) (n : Nat) (_ : Int) : Nat → FiniteRatio :=
  let t := ((ofNat n).mul h)
  threeCoefficients (((((one.add one).add one).mul N).mul (t.mul t)).add
      (((((one.add one).add one).add one).mul P).mul ((t.mul t).mul t)))
      (((((one.add one).add one).mul N).mul t).add (((((((one.add one).add one).add one).add
      one).add one).mul P).mul (t.mul t))) (N.add (((((one.add one).add one).add one).mul P).mul t))

/-- The Taylor coefficients of the quartic in place. -/
def quarticPlace (h Q : FiniteRatio) (_ : Nat) (i : Int) : Nat → FiniteRatio :=
  let x := ((ofInt i).mul h)
  threeCoefficients (((((one.add one).add one).add one).mul Q).mul ((x.mul x).mul x)).neg
      (((((((one.add one).add one).add one).add one).add one).mul Q).mul (x.mul x)).neg
      (((((one.add one).add one).add one).mul Q).mul x).neg

/-- The samples of the quartic on the grid. -/
def quarticSamples (h P Q N : FiniteRatio) (n : Nat) (i : Int) : FiniteRatio :=
  quartic P Q N ((ofNat n).mul h) ((ofInt i).mul h)

/-- The values that the scheme computes for the quartic from data with the errors `-δ₀`, `-δ₁`. -/
def quarticScheme (h P Q K N δ₀ δ₁ : FiniteRatio) (n : Nat) (i : Int) : FiniteRatio :=
  (quarticSamples h P Q N n i).sub (quarticError h P Q K N δ₀ δ₁ ((ofNat n).mul h))

variable {h P Q K N δ₀ δ₁ s t x y : FiniteRatio}

/-- The quartic depends only on the values of its arguments. -/
theorem quartic_congr (ht : Equivalent s t) (hx : Equivalent x y) :
    Equivalent (quartic P Q N s x) (quartic P Q N t y) :=
  have t2 := mul_congr ht ht
  have t3 := mul_congr t2 ht
  have x2 := mul_congr hx hx
  have x3 := mul_congr x2 hx
  rationalRingLaws.sub_congr (add_congr (mul_congr (equivalent_refl N) t3)
    (mul_congr (equivalent_refl P) (mul_congr t3 ht)))
    (mul_congr (equivalent_refl Q) (mul_congr x3 hx))

/-- The error bound depends only on the value of the time. -/
theorem quarticError_congr (ht : Equivalent s t) :
    Equivalent (quarticError h P Q K N δ₀ δ₁ s) (quarticError h P Q K N δ₀ δ₁ t) :=
  add_congr (add_congr (equivalent_refl δ₀) (mul_congr (equivalent_refl _) ht))
    (mul_congr (equivalent_refl _) (mul_congr ht ht))

/-- The second difference in time of `N t³ + P t⁴`. -/
theorem second_time (N P t h : FiniteRatio) :
    Equivalent (((N.mul (((t.add h).mul (t.add h)).mul (t.add h))).add (P.mul
        ((((t.add h).mul (t.add h)).mul (t.add h)).mul (t.add h)))).add
        ((N.mul (((t.sub h).mul (t.sub h)).mul (t.sub h))).add (P.mul
        ((((t.sub h).mul (t.sub h)).mul (t.sub h)).mul (t.sub h)))))
      (((((N.mul ((t.mul t).mul t)).add (P.mul (((t.mul t).mul t).mul t))).add
          ((N.mul ((t.mul t).mul t)).add (P.mul (((t.mul t).mul t).mul t)))).add ((h.mul h).mul
          ((((((((one.add one).add one).add one).add one).add one).mul N).mul t).add
          (((((((((((((one.add one).add one).add one).add one).add one).add one).add one).add
          one).add one).add one).add one).mul P).mul (t.mul t))))).add ((one.add one).mul (P.mul
          (((h.mul h).mul h).mul h)))) :=
  prove rationalRing rationalRingLaws (.cons N (.cons t (.cons h (.cons P (Variables.nil
      rationalRing))))) (.add (.add (.mul e0 (.mul (.mul (.add e1 e2) (.add e1 e2)) (.add e1 e2)))
      (.mul e3 (.mul (.mul (.mul (.add e1 e2) (.add e1 e2)) (.add e1 e2)) (.add e1 e2))))
      (.add (.mul e0 (.mul (.mul (.sub e1 e2) (.sub e1 e2)) (.sub e1 e2))) (.mul e3
      (.mul (.mul (.mul (.sub e1 e2) (.sub e1 e2)) (.sub e1 e2)) (.sub e1 e2)))))
      (.add (.add (.add (.add (.mul e0 (.mul (.mul e1 e1) e1)) (.mul e3 (.mul (.mul (.mul e1 e1) e1)
      e1))) (.add (.mul e0 (.mul (.mul e1 e1) e1)) (.mul e3 (.mul (.mul (.mul e1 e1) e1) e1))))
      (.mul (.mul e2 e2) (.add (.mul (.mul (.add (.add (.add (.add (.add .one .one) .one) .one)
      .one) .one) e0) e1) (.mul
      (.mul (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one)
      .one) .one) .one) .one) .one) .one) .one) .one) e3) (.mul e1 e1))))) (.mul (.add .one .one)
      (.mul e3 (.mul (.mul (.mul e2 e2) e2) e2)))) rfl

/-- The second difference of a fourth power. -/
theorem second_place (Q x h : FiniteRatio) :
    Equivalent ((Q.mul ((((x.add h).mul (x.add h)).mul (x.add h)).mul (x.add h))).add (Q.mul
        ((((x.sub h).mul (x.sub h)).mul (x.sub h)).mul (x.sub h))))
      ((((Q.mul (((x.mul x).mul x).mul x)).add (Q.mul (((x.mul x).mul x).mul x))).add ((h.mul h).mul
          (((((((((((((one.add one).add one).add one).add one).add one).add one).add one).add
          one).add one).add one).add one).mul Q).mul (x.mul x)))).add ((one.add one).mul (Q.mul
          (((h.mul h).mul h).mul h)))) :=
  prove rationalRing rationalRingLaws (.cons Q (.cons x (.cons h (Variables.nil rationalRing))))
      (.add (.mul e0 (.mul (.mul (.mul (.add e1 e2) (.add e1 e2)) (.add e1 e2)) (.add e1 e2)))
      (.mul e0 (.mul (.mul (.mul (.sub e1 e2) (.sub e1 e2)) (.sub e1 e2)) (.sub e1 e2))))
      (.add (.add (.add (.mul e0 (.mul (.mul (.mul e1 e1) e1) e1)) (.mul e0 (.mul (.mul (.mul e1 e1)
      e1) e1))) (.mul (.mul e2 e2)
      (.mul (.mul (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one)
      .one) .one) .one) .one) .one) .one) .one) .one) .one) e0) (.mul e1 e1)))) (.mul (.add .one
      .one) (.mul e0 (.mul (.mul (.mul e2 e2) e2) e2)))) rfl

/-- The second difference of the error bound. -/
theorem second_error (h P Q K N δ₀ δ₁ t : FiniteRatio) :
    Equivalent ((quarticError h P Q K N δ₀ δ₁ (t.add h)).add (quarticError h P Q K N δ₀ δ₁ (t.sub
        h)))
      (((((quarticError h P Q K N δ₀ δ₁ t).add (quarticError h P Q K N δ₀ δ₁ t)).add
          ((one.add one).mul (P.mul (((h.mul h).mul h).mul h)))).add ((one.add one).mul (Q.mul
          (((h.mul h).mul h).mul h)))).add (K.mul (((h.mul h).mul h).mul h))) :=
  eqv_of_certificate (mul_congr oneHalf_add (equivalent_refl (K.mul (((h.mul h).mul h).mul h))))
      (prove rationalRing rationalRingLaws (.cons δ₀ (.cons δ₁ (.cons N (.cons h (.cons t (.cons P
      (.cons Q (.cons K (.cons oneHalf (Variables.nil rationalRing))))))))))
      (.add (.add (.add (.add e0 (.mul (.add e1 (.mul e2 (.mul e3 e3))) (.add e4 e3)))
      (.mul (.mul (.add (.add e5 e6) (.mul e7
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))) (.mul e3 e3))
      (.mul (.add e4 e3) (.add e4 e3)))) (.add (.add e0 (.mul (.add e1 (.mul e2 (.mul e3 e3)))
      (.sub e4 e3))) (.mul (.mul (.add (.add e5 e6) (.mul e7
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))) (.mul e3 e3))
      (.mul (.sub e4 e3) (.sub e4 e3))))) (.mul .one (.mul e7 (.mul (.mul (.mul e3 e3) e3) e3))))
      (.add (.add (.add (.add (.add (.add (.add e0 (.mul (.add e1 (.mul e2 (.mul e3 e3))) e4))
      (.mul (.mul (.add (.add e5 e6) (.mul e7
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))) (.mul e3 e3))
      (.mul e4 e4))) (.add (.add e0 (.mul (.add e1 (.mul e2 (.mul e3 e3))) e4))
      (.mul (.mul (.add (.add e5 e6) (.mul e7
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))) (.mul e3 e3))
      (.mul e4 e4)))) (.mul (.add .one .one) (.mul e5 (.mul (.mul (.mul e3 e3) e3) e3))))
      (.mul (.add .one .one) (.mul e6 (.mul (.mul (.mul e3 e3) e3) e3)))) (.mul e7
      (.mul (.mul (.mul e3 e3) e3) e3)))
      (.mul (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))) (.mul e7
      (.mul (.mul (.mul e3 e3) e3) e3)))) rfl)

/-- A number that equals a nonnegative number or its negative has that absolute value at most. -/
theorem abs_le_of_eqv (hy : Le zero y) (h : Or (Equivalent x y) (Equivalent x y.neg)) :
    Le x.abs y :=
  le_of_equivalent (h.elim
    (fun e => equivalent_trans (FiniteRatio.abs_congr e) (FiniteRatio.abs_of_nonneg hy))
    (fun e => equivalent_trans (FiniteRatio.abs_congr e)
      (equivalent_trans (FiniteRatio.abs_neg y) (FiniteRatio.abs_of_nonneg hy))))

private theorem next_time (h : FiniteRatio) (n : Nat) :
    Equivalent ((ofNat n.succ).mul h) (((ofNat n).mul h).add h) :=
  eqv_of_certificate (mul_congr (ofNat_succ n) (equivalent_refl h)) (prove rationalRing
      rationalRingLaws (.cons (ofNat n.succ) (.cons h (.cons (ofNat n) (Variables.nil
      rationalRing)))) (.add (.mul e0 e1) (.mul (.add e2 .one) e1)) (.add (.add (.mul e2 e1) e1)
      (.mul e0 e1)) rfl)

private theorem last_time (h : FiniteRatio) (n : Nat) :
    Equivalent ((ofNat n).mul h) (((ofNat n.succ).mul h).sub h) :=
  eqv_of_certificate (equivalent_symm (next_time h n)) (prove rationalRing rationalRingLaws (.cons
      (ofNat n) (.cons h (.cons (ofNat n.succ) (Variables.nil rationalRing)))) (.add (.mul e0 e1)
      (.mul e2 e1)) (.add (.sub (.mul e2 e1) e1) (.add (.mul e0 e1) e1)) rfl)

private theorem right_place (h : FiniteRatio) (i : Int) :
    Equivalent ((ofInt (i.add Int.one)).mul h) (((ofInt i).mul h).add h) :=
  eqv_of_certificate (mul_congr (ofInt_succ i) (equivalent_refl h)) (prove rationalRing
      rationalRingLaws (.cons (ofInt (i.add Int.one)) (.cons h (.cons (ofInt i) (Variables.nil
      rationalRing)))) (.add (.mul e0 e1) (.mul (.add e2 .one) e1)) (.add (.add (.mul e2 e1) e1)
      (.mul e0 e1)) rfl)

private theorem left_place (h : FiniteRatio) (i : Int) :
    Equivalent ((ofInt (i.sub Int.one)).mul h) (((ofInt i).mul h).sub h) :=
  eqv_of_certificate (mul_congr (ofInt_pred i) (equivalent_refl h)) (prove rationalRing
      rationalRingLaws (.cons (ofInt (i.sub Int.one)) (.cons h (.cons (ofInt i) (Variables.nil
      rationalRing)))) (.add (.mul e0 e1) (.mul (.sub e2 .one) e1)) (.add (.sub (.mul e2 e1) e1)
      (.mul e0 e1)) rfl)

private theorem fourth_nonneg (h : FiniteRatio) (hP : Le zero P) : Le zero (P.mul (((h.mul h).mul
    h).mul h)) :=
  have square : Le zero (h.mul h) := square_nonneg h
  mul_nonneg hP (le_trans (mul_nonneg square square)
    (le_of_equivalent (prove rationalRing rationalRingLaws (.cons h (Variables.nil rationalRing))
        (.mul (.mul e0 e0) (.mul e0 e0)) (.mul (.mul (.mul e0 e0) e0) e0) rfl)))

/-- The samples of the quartic have fourth-order Taylor bounds with the constants `P` and `Q`, and
the equation holds up to `K h²`. -/
theorem quartic_samples (h T : FiniteRatio) (hP : Le zero P) (hQ : Le zero Q) (hK : Le zero K) :
    WaveSamples h T P Q K (fun n i _ => quarticForce h P Q K N ((ofNat n).mul h) ((ofInt i).mul h))
      (quarticSamples h P Q N) (quarticTime h P N) (quarticPlace h Q) where
  later n _ i :=
    let t := ((ofNat n).mul h)
    let x := ((ofInt i).mul h)
    abs_le_of_eqv (fourth_nonneg h hP) (Or.inl
      (eqv_of_certificate (quartic_congr (next_time h n) (equivalent_refl x)) (prove rationalRing
          rationalRingLaws (.cons (quarticSamples h P Q N n.succ i) (.cons N (.cons t (.cons P
          (.cons Q (.cons x (.cons h (Variables.nil rationalRing)))))))) (.add (.sub e0
          (.add (.add (.add (.sub (.add (.mul e1 (.mul (.mul e2 e2) e2)) (.mul e3
          (.mul (.mul (.mul e2 e2) e2) e2))) (.mul e4 (.mul (.mul (.mul e5 e5) e5) e5)))
          (.mul (.add (.mul (.mul (.add (.add .one .one) .one) e1) (.mul e2 e2))
          (.mul (.mul (.add (.add (.add .one .one) .one) .one) e3) (.mul (.mul e2 e2) e2))) e6))
          (.mul (.add (.mul (.mul (.add (.add .one .one) .one) e1) e2)
          (.mul (.mul (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one) e3) (.mul e2
          e2))) (.mul e6 e6))) (.mul (.add e1 (.mul (.mul (.add (.add (.add .one .one) .one) .one)
          e3) e2)) (.mul (.mul e6 e6) e6)))) (.sub (.add (.mul e1 (.mul (.mul (.add e2 e6) (.add e2
          e6)) (.add e2 e6))) (.mul e3 (.mul (.mul (.mul (.add e2 e6) (.add e2 e6)) (.add e2 e6))
          (.add e2 e6)))) (.mul e4 (.mul (.mul (.mul e5 e5) e5) e5)))) (.add (.mul e3
          (.mul (.mul (.mul e6 e6) e6) e6)) e0) rfl)))
  earlier n _ i :=
    let t := ((ofNat n.succ).mul h)
    let x := ((ofInt i).mul h)
    abs_le_of_eqv (fourth_nonneg h hP) (Or.inl
      (eqv_of_certificate (quartic_congr (last_time h n) (equivalent_refl x)) (prove rationalRing
          rationalRingLaws (.cons (quarticSamples h P Q N n i) (.cons N (.cons t (.cons P (.cons Q
          (.cons x (.cons h (Variables.nil rationalRing)))))))) (.add (.sub e0
          (.add (.add (.add (.sub (.add (.mul e1 (.mul (.mul e2 e2) e2)) (.mul e3
          (.mul (.mul (.mul e2 e2) e2) e2))) (.mul e4 (.mul (.mul (.mul e5 e5) e5) e5)))
          (.mul (.add (.mul (.mul (.add (.add .one .one) .one) e1) (.mul e2 e2))
          (.mul (.mul (.add (.add (.add .one .one) .one) .one) e3) (.mul (.mul e2 e2) e2)))
          (.neg e6))) (.mul (.add (.mul (.mul (.add (.add .one .one) .one) e1) e2)
          (.mul (.mul (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one) e3) (.mul e2
          e2))) (.mul (.neg e6) (.neg e6)))) (.mul (.add e1 (.mul (.mul (.add (.add (.add .one .one)
          .one) .one) e3) e2)) (.mul (.mul (.neg e6) (.neg e6)) (.neg e6))))) (.sub (.add (.mul e1
          (.mul (.mul (.sub e2 e6) (.sub e2 e6)) (.sub e2 e6))) (.mul e3
          (.mul (.mul (.mul (.sub e2 e6) (.sub e2 e6)) (.sub e2 e6)) (.sub e2 e6)))) (.mul e4
          (.mul (.mul (.mul e5 e5) e5) e5)))) (.add (.mul e3 (.mul (.mul (.mul e6 e6) e6) e6)) e0)
          rfl)))
  place n _ i :=
    let t := ((ofNat n).mul h)
    let x := ((ofInt i).mul h)
    And.intro
      (abs_le_of_eqv (fourth_nonneg h hQ) (Or.inr
        (eqv_of_certificate (quartic_congr (equivalent_refl t) (right_place h i)) (prove
            rationalRing rationalRingLaws (.cons (quarticSamples h P Q N n (i.add Int.one)) (.cons N
            (.cons t (.cons P (.cons Q (.cons x (.cons h (Variables.nil rationalRing))))))))
            (.add (.sub e0 (.add (.add (.add (.sub (.add (.mul e1 (.mul (.mul e2 e2) e2)) (.mul e3
            (.mul (.mul (.mul e2 e2) e2) e2))) (.mul e4 (.mul (.mul (.mul e5 e5) e5) e5)))
            (.mul (.neg (.mul (.mul (.add (.add (.add .one .one) .one) .one) e4) (.mul (.mul e5 e5)
            e5))) e6)) (.mul (.neg (.mul (.mul (.add (.add (.add (.add (.add .one .one) .one) .one)
            .one) .one) e4) (.mul e5 e5))) (.mul e6 e6)))
            (.mul (.neg (.mul (.mul (.add (.add (.add .one .one) .one) .one) e4) e5)) (.mul (.mul e6
            e6) e6)))) (.sub (.add (.mul e1 (.mul (.mul e2 e2) e2)) (.mul e3 (.mul (.mul (.mul e2
            e2) e2) e2))) (.mul e4 (.mul (.mul (.mul (.add e5 e6) (.add e5 e6)) (.add e5 e6))
            (.add e5 e6))))) (.add (.neg (.mul e4 (.mul (.mul (.mul e6 e6) e6) e6))) e0) rfl))))
      (abs_le_of_eqv (fourth_nonneg h hQ) (Or.inr
        (eqv_of_certificate (quartic_congr (equivalent_refl t) (left_place h i)) (prove rationalRing
            rationalRingLaws (.cons (quarticSamples h P Q N n (i.sub Int.one)) (.cons N (.cons t
            (.cons P (.cons Q (.cons x (.cons h (Variables.nil rationalRing)))))))) (.add (.sub e0
            (.add (.add (.add (.sub (.add (.mul e1 (.mul (.mul e2 e2) e2)) (.mul e3
            (.mul (.mul (.mul e2 e2) e2) e2))) (.mul e4 (.mul (.mul (.mul e5 e5) e5) e5)))
            (.mul (.neg (.mul (.mul (.add (.add (.add .one .one) .one) .one) e4) (.mul (.mul e5 e5)
            e5))) (.neg e6))) (.mul (.neg (.mul (.mul (.add (.add (.add (.add (.add .one .one) .one)
            .one) .one) .one) e4) (.mul e5 e5))) (.mul (.neg e6) (.neg e6))))
            (.mul (.neg (.mul (.mul (.add (.add (.add .one .one) .one) .one) e4) e5))
            (.mul (.mul (.neg e6) (.neg e6)) (.neg e6))))) (.sub (.add (.mul e1 (.mul (.mul e2 e2)
            e2)) (.mul e3 (.mul (.mul (.mul e2 e2) e2) e2))) (.mul e4 (.mul (.mul (.mul (.sub e5 e6)
            (.sub e5 e6)) (.sub e5 e6)) (.sub e5 e6))))) (.add (.neg (.mul e4 (.mul (.mul (.mul e6
            e6) e6) e6))) e0) rfl))))
  equation n _ i :=
    let t := ((ofNat n).mul h)
    let x := ((ofInt i).mul h)
    abs_le_of_eqv (mul_nonneg hK (square_nonneg h)) (Or.inl
      (prove rationalRing rationalRingLaws (.cons N (.cons t (.cons P (.cons Q (.cons x (.cons K
          (.cons h (Variables.nil rationalRing))))))))
          (.sub (.add (.add (.mul (.mul (.add (.add .one .one) .one) e0) e1)
          (.mul (.mul (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one) e2) (.mul e1
          e1))) (.add (.mul (.mul (.add (.add .one .one) .one) e0) e1)
          (.mul (.mul (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one) e2) (.mul e1
          e1)))) (.add (.add (.neg (.mul (.mul (.add (.add (.add (.add (.add .one .one) .one) .one)
          .one) .one) e3) (.mul e4 e4))) (.neg (.mul (.mul (.add (.add (.add (.add (.add .one .one)
          .one) .one) .one) .one) e3) (.mul e4 e4))))
          (.sub (.add (.add (.mul (.mul (.add (.add (.add (.add (.add .one .one) .one) .one) .one)
          .one) e0) e1) (.mul (.mul
          (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one)
          .one) .one) .one) .one) .one) .one) .one) .one) e2) (.mul e1 e1)))
          (.mul (.mul (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one)
          .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) e3) (.mul e4 e4))) (.mul e5
          (.mul e6 e6))))) (.mul e5 (.mul e6 e6)) rfl))

/-- The values computed for the quartic satisfy the equation of the scheme. -/
theorem quartic_step (h P Q K N δ₀ δ₁ : FiniteRatio) (n : Nat) (i : Int) :
    SemilinearStep h (fun n i _ => quarticForce h P Q K N ((ofNat n).mul h) ((ofInt i).mul h))
      (quarticScheme h P Q K N δ₀ δ₁) n i :=
  let v := quarticSamples h P Q N
  let E := quarticError h P Q K N δ₀ δ₁
  let s := ((ofNat n.succ).mul h)
  let x := ((ofInt i).mul h)
  let T₀ := ((ofNat n).mul h)
  let T₂ := ((ofNat n.succ.succ).mul h)
  let a := fun (t : FiniteRatio) => ((N.mul ((t.mul t).mul t)).add (P.mul (((t.mul t).mul t).mul
      t)))
  let b := fun (x : FiniteRatio) => (Q.mul (((x.mul x).mul x).mul x))
  let f := ((((((((one.add one).add one).add one).add one).add one).mul N).mul s).add
      (((((((((((((one.add one).add one).add one).add one).add one).add one).add one).add one).add
      one).add one).add one).mul P).mul (s.mul s)))
  let g := (((((((((((((one.add one).add one).add one).add one).add one).add one).add one).add
      one).add one).add one).add one).mul Q).mul (x.mul x))
  let hP := (P.mul (((h.mul h).mul h).mul h))
  let hQ := (Q.mul (((h.mul h).mul h).mul h))
  (eqv_of_certificate (add_congr (quartic_congr (next_time h n.succ) (equivalent_refl x)) (add_congr
      (quartic_congr (last_time h n) (equivalent_refl x)) (add_congr (equivalent_symm (quartic_congr
      (equivalent_refl s) (right_place h i))) (add_congr (equivalent_symm (quartic_congr
      (equivalent_refl s) (left_place h i))) (add_congr (second_time N P s h) (add_congr
      (second_place Q x h) (add_congr (equivalent_symm (add_congr (quarticError_congr (next_time h
      n.succ)) (quarticError_congr (last_time h n)))) (equivalent_symm (second_error h P Q K N δ₀ δ₁
      s))))))))) (prove rationalRing rationalRingLaws (.cons (v n.succ.succ i) (.cons (E T₂) (.cons
      (a (s.add h)) (.cons (b x) (.cons (a (s.sub h)) (.cons (v n.succ (i.add Int.one)) (.cons
      (v n.succ (i.sub Int.one)) (.cons (a s) (.cons h (.cons f (.cons hP (.cons g (.cons hQ (.cons
      (E T₀) (.cons (E (s.add h)) (.cons (E (s.sub h)) (.cons (E s) (.cons (v n i) (.cons K (.cons
      (b (x.add h)) (.cons (b (x.sub h)) (Variables.nil rationalRing))))))))))))))))))))))
      (.add (.sub e0 e1) (.add (.sub e2 e3) (.add (.sub e4 e3) (.add e5 (.add e6
      (.add (.add (.add (.add e7 e7)
      (.mul (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
      (.mul (.add .one .one) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ .zero))))))))))))) (.add (.add (.add (.add e3 e3)
      (.mul (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      .zero)))))))))))))) (.mul (.add .one .one)
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      .zero))))))))))))))) (.add (.add e1
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ .zero)))))))))))))))
      (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ (.succ (.succ .zero)))))))))))))))
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ (.succ (.succ .zero)))))))))))))))))))))))))
      (.add (.add (.sub (.add (.sub e5
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ (.succ (.succ (.succ .zero)))))))))))))))))) (.sub e6
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ (.succ (.succ (.succ .zero)))))))))))))))))))
      (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ .zero))))))))))))))))
      (.mul (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
      (.sub (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      .zero)))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ .zero)))))))))))))
      (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))
      (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))) (.add e0
      (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))) (.add (.sub e7
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))) (.add (.sub e7
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))
      (.add (.add e2 e4) (.add (.add
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))
      (.add (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ (.succ (.succ .zero)))))))))))))))
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ (.succ (.succ .zero)))))))))))))))))
      (.add (.add (.add (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ (.succ (.succ (.succ .zero)))))))))))))))))) (.mul (.add .one .one)
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))
      (.mul (.add .one .one) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ (.succ (.succ .zero)))))))))))))))
      (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))
      (.mul (.mul (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))) rfl))

/-- The values computed for the quartic satisfy the first step of the scheme. -/
theorem quartic_start (h P Q K N δ₀ δ₁ : FiniteRatio) (i : Int) :
    SemilinearStart h (fun n i _ => quarticForce h P Q K N ((ofNat n).mul h) ((ofInt i).mul h))
      (fun i => ((quarticTime h P N Nat.zero i Nat.one).sub δ₁))
      (quarticScheme h P Q K N δ₀ δ₁) i :=
  let v := quarticSamples h P Q N
  let E := quarticError h P Q K N δ₀ δ₁
  let x := ((ofInt i).mul h)
  let t := (zero.mul h)
  let y := (one.mul h)
  let a := fun (t : FiniteRatio) => ((N.mul ((t.mul t).mul t)).add (P.mul (((t.mul t).mul t).mul
      t)))
  let b := fun (x : FiniteRatio) => (Q.mul (((x.mul x).mul x).mul x))
  let f := ((((((((one.add one).add one).add one).add one).add one).mul N).mul t).add
      (((((((((((((one.add one).add one).add one).add one).add one).add one).add one).add one).add
      one).add one).add one).mul P).mul (t.mul t)))
  let g := (((((((((((((one.add one).add one).add one).add one).add one).add one).add one).add
      one).add one).add one).add one).mul Q).mul (x.mul x))
  let hP := (P.mul (((h.mul h).mul h).mul h))
  let hQ := (Q.mul (((h.mul h).mul h).mul h))
  have origin : Equivalent (E t) δ₀ :=
    prove rationalRing rationalRingLaws (.cons δ₀ (.cons δ₁ (.cons N (.cons h (.cons P (.cons Q
        (.cons K (.cons oneHalf (Variables.nil rationalRing))))))))) (.add (.add e0 (.mul (.add e1
        (.mul e2 (.mul e3 e3))) (.mul .zero e3))) (.mul (.mul (.add (.add e4 e5) (.mul e6 e7))
        (.mul e3 e3)) (.mul (.mul .zero e3) (.mul .zero e3)))) e0 rfl
  have unit : Equivalent (E y) (((((δ₀.add (δ₁.mul h)).add (N.mul ((h.mul h).mul h))).add hP).add
      hQ).add ((K.mul oneHalf).mul (((h.mul h).mul h).mul h))) :=
    prove rationalRing rationalRingLaws (.cons δ₀ (.cons δ₁ (.cons N (.cons h (.cons P (.cons Q
        (.cons K (.cons oneHalf (Variables.nil rationalRing))))))))) (.add (.add e0 (.mul (.add e1
        (.mul e2 (.mul e3 e3))) (.mul .one e3))) (.mul (.mul (.add (.add e4 e5) (.mul e6 e7))
        (.mul e3 e3)) (.mul (.mul .one e3) (.mul .one e3))))
        (.add (.add (.add (.add (.add e0 (.mul e1 e3)) (.mul e2 (.mul (.mul e3 e3) e3))) (.mul e4
        (.mul (.mul (.mul e3 e3) e3) e3))) (.mul e5 (.mul (.mul (.mul e3 e3) e3) e3)))
        (.mul (.mul e6 e7) (.mul (.mul (.mul e3 e3) e3) e3))) rfl
  have begin : Equivalent (a t) zero := prove rationalRing rationalRingLaws (.cons N (.cons h (.cons
      P (Variables.nil rationalRing)))) (.add (.mul e0 (.mul (.mul (.mul .zero e1) (.mul .zero e1))
      (.mul .zero e1))) (.mul e2 (.mul (.mul (.mul (.mul .zero e1) (.mul .zero e1)) (.mul .zero e1))
      (.mul .zero e1)))) .zero rfl
  have next : Equivalent (a y) ((N.mul ((h.mul h).mul h)).add hP) :=
    prove rationalRing rationalRingLaws (.cons N (.cons h (.cons P (Variables.nil rationalRing))))
        (.add (.mul e0 (.mul (.mul (.mul .one e1) (.mul .one e1)) (.mul .one e1))) (.mul e2
        (.mul (.mul (.mul (.mul .one e1) (.mul .one e1)) (.mul .one e1)) (.mul .one e1))))
        (.add (.mul e0 (.mul (.mul e1 e1) e1)) (.mul e2 (.mul (.mul (.mul e1 e1) e1) e1))) rfl
  have still : Equivalent f zero := prove rationalRing rationalRingLaws (.cons N (.cons h (.cons P
      (Variables.nil rationalRing)))) (.add (.mul (.mul (.add (.add (.add (.add (.add .one .one)
      .one) .one) .one) .one) e0) (.mul .zero e1))
      (.mul (.mul (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one)
      .one) .one) .one) .one) .one) .one) .one) .one) .one) e2) (.mul (.mul .zero e1) (.mul .zero
      e1)))) .zero rfl
  have rest : Equivalent (((((one.add one).add one).mul N).mul (t.mul t)).add
      (((((one.add one).add one).add one).mul P).mul ((t.mul t).mul t))) zero :=
    prove rationalRing rationalRingLaws (.cons N (.cons h (.cons P (Variables.nil rationalRing))))
        (.add (.mul (.mul (.add (.add .one .one) .one) e0) (.mul (.mul .zero e1) (.mul .zero e1)))
        (.mul (.mul (.add (.add (.add .one .one) .one) .one) e2) (.mul (.mul (.mul .zero e1)
        (.mul .zero e1)) (.mul .zero e1)))) .zero rfl
  let p := (((((one.add one).add one).mul N).mul (t.mul t)).add (((((one.add one).add one).add
      one).mul P).mul ((t.mul t).mul t)))
  have sides : Equivalent ((v Nat.zero (i.add Int.one)).add (v Nat.zero (i.sub Int.one)))
      ((((b x).add (b x)).add ((h.mul h).mul g)).add ((one.add one).mul hQ)).neg :=
    eqv_of_certificate (add_congr (quartic_congr (equivalent_refl t) (right_place h i)) (add_congr
        (quartic_congr (equivalent_refl t) (left_place h i)) (add_congr begin (add_congr begin
        (equivalent_symm (second_place Q x h)))))) (prove rationalRing rationalRingLaws (.cons
        (v Nat.zero (i.add Int.one)) (.cons (v Nat.zero (i.sub Int.one)) (.cons (a t) (.cons
        (b (x.add h)) (.cons (b (x.sub h)) (.cons (b x) (.cons h (.cons g (.cons hQ (Variables.nil
        rationalRing)))))))))) (.add (.add e0 e1) (.add (.sub e2 e3) (.add (.sub e2 e4) (.add .zero
        (.add .zero (.add e3 e4)))))) (.add (.neg (.add (.add (.add e5 e5) (.mul (.mul e6 e6) e7))
        (.mul (.add .one .one) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
        .zero)))))))))))) (.add e0 (.add e1 (.add e2 (.add e2 (.add (.add (.add e5 e5)
        (.mul (.mul e6 e6) e7)) (.mul (.add .one .one)
        (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))) rfl)
  (eqv_of_certificate (add_congr (quartic_congr (equivalent_refl y) (equivalent_refl x)) (add_congr
      next (add_congr (equivalent_symm unit) (add_congr (mul_congr (equivalent_symm sides)
      (equivalent_refl oneHalf)) (add_congr (mul_congr oneHalf_add (equivalent_refl ((b x).add hQ)))
      (add_congr (mul_congr oneHalf_add origin) (add_congr (mul_congr (equivalent_refl h)
      (equivalent_symm rest)) (mul_congr (equivalent_refl ((h.mul h).mul oneHalf)) (equivalent_symm
      still))))))))) (prove rationalRing rationalRingLaws (.cons (v Nat.one i) (.cons (E y) (.cons
      (a y) (.cons (b x) (.cons N (.cons h (.cons hP (.cons (v Nat.zero (i.add Int.one)) (.cons
      (v Nat.zero (i.sub Int.one)) (.cons oneHalf (.cons hQ (.cons δ₀ (.cons p (.cons f (.cons (E t)
      (.cons δ₁ (.cons g (.cons K (Variables.nil rationalRing))))))))))))))))))) (.add (.sub e0 e1)
      (.add (.sub e2 e3) (.add (.add (.mul e4 (.mul (.mul e5 e5) e5)) e6) (.add e1
      (.add (.mul (.add e7 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      .zero)))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      .zero))))))))))) (.add (.mul .one (.add e3
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))
      (.add (.mul .one (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ .zero))))))))))))) (.add (.mul e5
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      .zero)))))))))))))) (.mul (.mul (.mul e5 e5)
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ .zero)))))))))))))))))))))))
      (.add (.add (.add (.mul (.add (.sub e7
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ (.succ .zero))))))))))))))))
      (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ (.succ .zero)))))))))))))))))
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))) (.mul e5
      (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ .zero)))))))))))))
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ (.succ (.succ .zero))))))))))))))))))) (.mul (.mul (.mul e5 e5)
      (.sub (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ (.succ .zero))))))))))))))
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ (.succ (.succ (.succ .zero))))))))))))))))))
      (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))) (.mul e5 e5))))
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
      (.add e0 (.add e2 (.add (.add
      (.add (.add (.add (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ (.succ .zero))))))))))))
      (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ (.succ (.succ (.succ .zero)))))))))))))))) e5)) (.mul e4 (.mul (.mul e5 e5) e5))) e6)
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
      (.mul (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
      (.mul (.mul (.mul e5 e5) e5) e5))) (.add (.mul (.neg (.add (.add (.add e3 e3) (.mul (.mul e5
      e5) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ (.succ (.succ (.succ .zero))))))))))))))))))) (.mul (.add .one .one)
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      .zero)))))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      .zero))))))))))) (.add (.mul
      (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))) (.add e3
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))
      (.add (.mul (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      .zero)))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      .zero))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ (.succ (.succ (.succ .zero)))))))))))))))) (.add (.mul e5 .zero) (.mul (.mul (.mul e5
      e5) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
      .zero))))))))) rfl))

/-- **The error bound of the linear wave equation is attained.** For all `P, Q, K, N, δ₀, δ₁ ≥ 0`
and all `h ≥ 0` the samples of `N t³ + P t⁴ - Q x⁴` and the values computed by the scheme satisfy
the hypotheses of `wave_convergence`, and the absolute value of the error is equal to its bound at
every grid point. -/
theorem wave_convergence_attained (T : FiniteRatio) (hh : Le zero h) (hP : Le zero P)
    (hQ : Le zero Q) (hK : Le zero K) (hN : Le zero N) (h₀ : Le zero δ₀) (h₁ : Le zero δ₁) :
    let force : Nat → Int → FiniteRatio :=
      fun n i => quarticForce h P Q K N ((ofNat n).mul h) ((ofInt i).mul h)
    let v := quarticSamples h P Q N
    let u := quarticScheme h P Q K N δ₀ δ₁
    let p := quarticTime h P N
    let w : Int → FiniteRatio := fun i => ((p Nat.zero i Nat.one).sub δ₁)
    And (And (WaveSamples h T P Q K (fun n i _ => force n i) v p (quarticPlace h Q))
        (And (∀ i, Le (p Nat.zero i Nat.one.succ.succ).abs N)
          (And (∀ i, Equivalent ((u Nat.zero i).sub (v Nat.zero i)).abs δ₀)
            (∀ i, Equivalent ((w i).sub (p Nat.zero i Nat.one)).abs δ₁))))
      (And (And (∀ i, SemilinearStart h (fun n i _ => force n i) w u i)
          (∀ n i, SemilinearStep h (fun n i _ => force n i) u n i))
        (∀ n i, Equivalent ((u n i).sub (v n i)).abs
          ((δ₀.add ((δ₁.add (N.mul (h.mul h))).mul ((ofNat n).mul h))).add
              ((((P.add Q).add (K.mul oneHalf)).mul (h.mul h)).mul (((ofNat n).mul h).mul
              ((ofNat n).mul h)))))) :=
  let v := quarticSamples h P Q N
  let E := quarticError h P Q K N δ₀ δ₁
  have size {x y : FiniteRatio} (hy : Le zero y) (e : Equivalent x y.neg) : Equivalent x.abs y :=
    equivalent_trans (FiniteRatio.abs_congr e)
      (equivalent_trans (FiniteRatio.abs_neg y) (FiniteRatio.abs_of_nonneg hy))
  have h2 : Le zero (h.mul h) := square_nonneg h
  And.intro
    (And.intro (quartic_samples h T hP hQ hK)
      (And.intro (fun _ => abs_le_of_eqv hN (Or.inl (prove rationalRing rationalRingLaws (.cons N
          (.cons P (.cons h (Variables.nil rationalRing)))) (.add e0
          (.mul (.mul (.add (.add (.add .one .one) .one) .one) e1) (.mul .zero e2))) e0 rfl)))
        (And.intro
          (fun i => size h₀
            (prove rationalRing rationalRingLaws (.cons (v Nat.zero i) (.cons δ₀ (.cons δ₁ (.cons N
                (.cons h (.cons P (.cons Q (.cons K (.cons oneHalf (Variables.nil
                rationalRing)))))))))) (.sub (.sub e0 (.add (.add e1 (.mul (.add e2 (.mul e3
                (.mul e4 e4))) (.mul .zero e4))) (.mul (.mul (.add (.add e5 e6) (.mul e7
                (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
                (.mul e4 e4)) (.mul (.mul .zero e4) (.mul .zero e4))))) e0) (.neg e1) rfl))
          (fun i => size h₁
            (let a := quarticTime h P N Nat.zero i Nat.one
            (prove rationalRing rationalRingLaws (.cons a (.cons δ₁ (Variables.nil rationalRing)))
                (.sub (.sub e0 e1) e0) (.neg e1) rfl))))))
    (And.intro
      (And.intro
        (fun i => quartic_start h P Q K N δ₀ δ₁ i) (fun n i => quartic_step h P Q K N δ₀ δ₁ n i))
      (fun n i =>
        let t := ((ofNat n).mul h)
        have ht : Le zero t := mul_nonneg (ofNat_nonneg n) hh
        size (add_nonneg (add_nonneg h₀ (mul_nonneg (add_nonneg h₁ (mul_nonneg hN h2)) ht))
            (mul_nonneg (mul_nonneg (add_nonneg (add_nonneg hP hQ)
              (mul_nonneg hK oneHalf_pos.left)) h2) (mul_nonneg ht ht)))
          (prove rationalRing rationalRingLaws (.cons (v n i) (.cons (E t) (Variables.nil
              rationalRing))) (.sub (.sub e0 e1) e0) (.neg e1) rfl)))

end Omega.GridScheme
