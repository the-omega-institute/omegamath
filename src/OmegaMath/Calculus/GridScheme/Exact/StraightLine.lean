/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.GridScheme.Exact.StandingWave

/-!
Omega original.

The straight lines `v(t, x) = a + b x` solve the curvature flow of graphs `v_t (1 + v_x²) = v_xx`.
Their values are samples with arbitrarily small Taylor constants, and all bounds come from computed
enclosures of the symbolic derivatives.
-/

noncomputable section

@[expose] public section

namespace Omega.Elementary

open Omega.Polynomial (Variables prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one natDiv ofNat ofInt)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans add_congr mul_congr)
open RatioInterval (Inside Ordered point)
open RatioInterval.Sequence (RealNumber)
open RatioInterval.Sequence.RealNumber
open Integral (StreamExtension)
open Integral.StreamExtension
open GridScheme (RealCurvatureSamples)
open Library (GridValues ComputedPlace ComputedTime taylorCoefficients)

variable {L : Library} {D : RatioInterval} {k : Nat} {a b t x h τ T ε : FiniteRatio}

/-- The expression `a + b x`. -/
def straightLine (S : Type) (a b : FiniteRatio) : PlaneExpression S :=
  .add (.const a) (.mul (.const b) .place)

/-- The derivatives `v`, `c`, `0`, `0`, … of a function with the value `v` and the constant slope
`c`. -/
def linearValue (v : RealNumber) (c : FiniteRatio) (j : Nat) : RealNumber :=
  Nat.casesOn (motive := fun _ => RealNumber) j v (fun j =>
    Nat.casesOn (motive := fun _ => RealNumber) j (ofRatio c) (fun _ => ring.zero))

private def linearFamily (G : StreamExtension D) (c : FiniteRatio) (j : Nat) : StreamExtension D :=
  Nat.casesOn (motive := fun _ => StreamExtension D) j G (fun j =>
    Nat.casesOn (motive := fun _ => StreamExtension D) j (constant D c) (fun _ => constant D zero))

private theorem successive_linear {G : StreamExtension D} {c : FiniteRatio} (n : Nat)
    (first : (constant D c).Primitive G.value D) : Successive (linearFamily G c) n D :=
  fun j _ => Nat.casesOn (motive := fun j =>
      (linearFamily G c j.succ).Primitive (linearFamily G c j).value D) j first
    (fun j => Nat.casesOn (motive := fun j =>
      (linearFamily G c j.succ.succ).Primitive (linearFamily G c j.succ).value D) j
      (primitive_constant D c) (fun _ => primitive_constant D zero))

private theorem real_linear (h : Inside (point x) D) {G : StreamExtension D} {c : FiniteRatio}
    {v : RealNumber} (g : Equal (G.real h) v) (j : Nat) :
    Equal ((linearFamily G c j).real h) (linearValue v c j) :=
  Nat.casesOn (motive := fun j => Equal ((linearFamily G c j).real h) (linearValue v c j)) j g
    (fun j => Nat.casesOn (motive := fun j =>
      Equal ((linearFamily G c j.succ).real h) (linearValue v c j.succ)) j (real_constant c h)
      (fun _ => real_constant zero h))

/-- The value of the symbolic derivative of `a + b x` of order `j` in `x`. -/
theorem straightLine_place (o : Ordered D) (positive : Lt D.lower D.upper) (h : Inside (point x) D)
    (j : Nat) :
    Equal ((L.value k D (L.iterated ((straightLine L.Symbol a b).atTime t) j)).real h)
      (linearValue (ring.add (ofRatio a) (ring.mul (ofRatio b) (ofRatio x))) b j) :=
  let u : Expression L.Symbol := .add (.const a) (.mul (.const b) .var)
  let B := constant D b
  let I := Integral.StreamExtension.identity D
  let G := L.value k D u
  have first : B.Primitive G.value D :=
    (Library.primitive_derivative (L := L) (k := k) o u rfl).transfer
      (prove (functionRing D) (functionRingLaws D) (.cons I (.cons B (Variables.nil (functionRing
          D)))) (.add .zero (.add (.mul .zero e0) (.mul e1 .one))) e1 rfl) ((functionRingLaws
          D).refl G)
  have all := agree_of_successive (Library.successive_derivatives (L := L) (k := k) o u rfl j)
    (successive_linear j first) ((functionRingLaws D).refl G) positive j (Nat.le_refl j)
  ringLaws.trans (real_congr h h (all x h)) (real_linear h
    (real_add h (real_constant a h) (real_mul h (real_constant b h) (real_identity h))) j)

/-- The value of the symbolic derivative of `a + b x` of order `j` in `t`. -/
theorem straightLine_time (o : Ordered D) (positive : Lt D.lower D.upper) (h : Inside (point t) D)
    (j : Nat) :
    Equal ((L.value k D (L.iterated ((straightLine L.Symbol a b).atPlace x) j)).real h)
      (linearValue (ring.add (ofRatio a) (ring.mul (ofRatio b) (ofRatio x))) zero j) :=
  let u : Expression L.Symbol := .add (.const a) (.mul (.const b) (.const x))
  let B := constant D b
  let Y := constant D x
  let G := L.value k D u
  have first : (constant D zero).Primitive G.value D :=
    (Library.primitive_derivative (L := L) (k := k) o u rfl).transfer
      (prove (functionRing D) (functionRingLaws D) (.cons Y (.cons B (Variables.nil (functionRing
          D)))) (.add .zero (.add (.mul .zero e0) (.mul e1 .zero))) .zero rfl) ((functionRingLaws
          D).refl G)
  have all := agree_of_successive (Library.successive_derivatives (L := L) (k := k) o u rfl j)
    (successive_linear j first) ((functionRingLaws D).refl G) positive j (Nat.le_refl j)
  ringLaws.trans (real_congr h h (all t h)) (real_linear h
    (real_add h (real_constant a h) (real_mul h (real_constant b h) (real_constant x h))) j)

private theorem near_zero {v : RealNumber} {c : FiniteRatio} (j : Nat) :
    Near (linearValue v c j.succ.succ) zero zero := near_ofRatio zero

private theorem line_computed_place (hε : Lt zero ε) (hh : Le zero h) (n : Nat) (i : Int) (j : Nat)
    :
    L.ComputedPlace (straightLine L.Symbol a b) h τ n i j.succ.succ ε :=
  let x := ((ofInt i).mul h)
  have p := gridNeighbourhood_positive x hh
  (Library.exists_computed (L := L) (k := 0) (n := j.succ.succ) p.left (rfl : Eq
    (L.check 0 (gridNeighbourhood x h) ((straightLine L.Symbol a b).atTime ((ofNat n).mul τ)))
        Bool.true)
    (fun _ _ hy v => (near_zero j).congr (ringLaws.trans (ringLaws.symm
      (straightLine_place (k := 0) p.left p hy j.succ.succ))
        (v 0 _ hy p.left (Library.check_iterated rfl j.succ.succ)))) hε).elim
    (fun m c => Exists.intro m (Exists.intro _ (And.intro
      (c.weaken (FiniteRatio.le_of_equivalent (prove rationalRing rationalRingLaws (.cons ε
          (Variables.nil rationalRing)) (.add .zero e0) e0 rfl))) (inside_gridNeighbourhood x hh))))

private theorem line_computed_time (hε : Lt zero ε) (hτ : Le zero τ) (n : Nat) (i : Int) :
    L.ComputedTime (straightLine L.Symbol a b) h τ n i 2 ε :=
  let t := ((ofNat n).mul τ)
  have p := gridNeighbourhood_positive t hτ
  (Library.exists_computed (L := L) (k := 0) (n := 2) p.left (rfl : Eq
    (L.check 0 (gridNeighbourhood t τ) ((straightLine L.Symbol a b).atPlace ((ofInt i).mul h)))
        Bool.true)
    (fun _ _ hy v => (near_zero 0).congr (ringLaws.trans (ringLaws.symm
      (straightLine_time (k := 0) p.left p hy 2))
        (v 0 _ hy p.left (Library.check_iterated rfl 2)))) hε).elim
    (fun m c => Exists.intro m (Exists.intro _ (And.intro
      (c.weaken (FiniteRatio.le_of_equivalent (prove rationalRing rationalRingLaws (.cons ε
          (Variables.nil rationalRing)) (.add .zero e0) e0 rfl)))
      (And.intro (inside_gridNeighbourhood t hτ).left (inside_gridNeighbourhood t hτ).right.left))))

/-- **Samples of a straight line from computed intervals.** On every grid of the line and for every
`ε > 0` the values of `a + b x` are samples of a solution of the curvature flow with the Taylor
constants `ε / 2` in time and `ε / 24` in place, and they satisfy the equation exactly. -/
theorem straightLine_samples (L : Library) (a b T : FiniteRatio) (hε : Lt zero ε) (hh : Le zero h)
    (hτ : Le zero τ) :
    RealCurvatureSamples h τ T ((natDiv 1 2).mul ε) ((natDiv 1 24).mul ε) zero (ε.mul (natDiv 1 2))
      (ε.mul (natDiv 1 6)) (fun _ i => (ring.add (ofRatio a) (ring.mul (ofRatio b) (ofRatio
          ((ofInt i).mul h))))) (fun _ _ => ring.zero)
      (fun _ i => taylorCoefficients (linearValue (ring.add (ofRatio a) (ring.mul (ofRatio b)
          (ofRatio ((ofInt i).mul h)))) b)) :=
  have values : L.GridValues (straightLine L.Symbol a b) h τ
      (fun _ i => linearValue (ring.add (ofRatio a) (ring.mul (ofRatio b) (ofRatio ((ofInt i).mul
          h)))) b)
      (fun _ i => linearValue (ring.add (ofRatio a) (ring.mul (ofRatio b) (ofRatio ((ofInt i).mul
          h)))) zero) :=
    { place := fun _ i j _ =>
        have p := gridNeighbourhood_positive ((ofInt i).mul h) hh
        have inside := (inside_gridNeighbourhood ((ofInt i).mul h) hh).left
        (Library.isValue_real (L := L) (k := 0) p.left (Library.check_iterated rfl j)
          inside).congr (equivalent_refl _) (straightLine_place p.left p inside j)
      time := fun n _ j _ =>
        have p := gridNeighbourhood_positive ((ofNat n).mul τ) hτ
        have inside := (inside_gridNeighbourhood ((ofNat n).mul τ) hτ).left
        (Library.isValue_real (L := L) (k := 0) p.left (Library.check_iterated rfl j)
          inside).congr (equivalent_refl _) (straightLine_time p.left p inside j) }
  Library.curvatureSamples_of_computed values hτ (fun n _ i => line_computed_place hε hh n i 0)
    (fun n _ i => line_computed_place hε hh n i 1) (fun n _ i => line_computed_place hε hh n i 2)
    (fun n _ i => line_computed_time hε hτ n i)
    (fun _ _ _ => ((near_ofRatio zero).congr (ringLaws.symm
      (prove ring ringLaws (.cons (ofRatio b) (Variables.nil ring)) (.sub (.mul .zero (.add .one
          (.mul e0 e0))) .zero) .zero rfl))).same (equivalent_refl zero) (prove rationalRing
          rationalRingLaws (.cons h (Variables.nil rationalRing)) .zero (.mul .zero (.mul e0 e0))
          rfl))

end Omega.Elementary
