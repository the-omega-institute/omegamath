/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Matrix.LagrangeSchur.RationalCayleyHighestMoment

/-!
Omega original.

Actual rational-complex norms, unit Cayley nodes, and cleared coordinate identities.
Coordinates are certified after multiplication by the exact rational denominator.
-/

noncomputable section
@[expose] public section

namespace Omega.LagrangeSchur.RationalCayleyIdentifications

open Polynomial
open Omega.RationalAffineReciprocalSpecialization
open Omega.LagrangeSchur.RationalCayleyHighestMoment

/-- The exact rational integer 1+j^2. -/
def denominator (j : Nat) : FiniteRatio :=
  FiniteRatio.ofInt (Int.one.add (Int.square (Int.ofNat j)))

/-- The actual raw node conj(u_j) * inv(u_j). -/
def node (j : Nat) : RatQuadPoly Int.zero Int.one.neg :=
  QuadPoly.mul rationalRing (v j) (q j)

/-- Reuse the existing integer norm theorem and transport its integer argument by Eq. -/
theorem norm_u_integer (j : Nat) :
    (QuadPoly.norm rationalRing (u j)).Equivalent (denominator j) :=
  let vars := Variables.cons (Int.ofNat j) (Variables.nil intRing)
  have integerIdentity :
      Eq ((Int.square Int.one).add (Int.square ((Int.ofNat j).neg)))
        (Int.one.add (Int.square (Int.ofNat j))) :=
    prove intRing intRingLaws vars (.add (Expr.one).square (Expr.neg e0).square)
      (.add .one e0.square) rfl
  Eq.subst (motive := fun z =>
    (QuadPoly.norm rationalRing (u j)).Equivalent (FiniteRatio.ofInt z))
    integerIdentity (integer_pair_norm Int.one ((Int.ofNat j).neg))

private theorem ofInt_mul (a b : Int) :
    ((FiniteRatio.ofInt a).mul (FiniteRatio.ofInt b)).Equivalent
      (FiniteRatio.ofInt (a.mul b)) :=
  rationalRingLaws.refl (FiniteRatio.ofInt (a.mul b))

private theorem ofInt_add (a b : Int) :
    ((FiniteRatio.ofInt a).add (FiniteRatio.ofInt b)).Equivalent
      (FiniteRatio.ofInt (a.add b)) :=
  IntRatio.value_add_same a b Nat.zero.succ

/-- Two rational variables: z.scalar,z.linear. -/
private theorem norm_conj (z : RatQuadPoly Int.zero Int.one.neg) :
    (QuadPoly.norm rationalRing (QuadPoly.conj rationalRing z)).Equivalent
      (QuadPoly.norm rationalRing z) :=
  let vars := Variables.cons z.scalar (.cons z.linear (Variables.nil rationalRing))
  rationalRingLaws.trans
    (ComplexGram.norm_eq_normSq rationalRing rationalRingLaws (QuadPoly.conj rationalRing z))
    (rationalRingLaws.trans
      (prove rationalRing rationalRingLaws vars
        (.add (Expr.add e0 (.mul .zero e1)).square (Expr.neg e1).square)
        (.add e0.square e1.square) rfl)
      (rationalRingLaws.symm (ComplexGram.norm_eq_normSq rationalRing rationalRingLaws z)))

/-- Every actual raw node has canonical quadratic norm one. -/
theorem node_norm_one (j : Nat) :
    (QuadPoly.norm rationalRing (node j)).Equivalent FiniteRatio.one :=
  rationalRingLaws.trans (QuadPoly.norm_mul rationalRingLaws (v j) (q j))
    (rationalRingLaws.trans
      (rationalRingLaws.mul_congr (norm_conj (u j))
        (rationalRingLaws.refl (QuadPoly.norm rationalRing (q j))))
      (rationalRingLaws.trans (rationalRingLaws.symm (QuadPoly.norm_mul rationalRingLaws (u j) (q j)))
        (rationalRingLaws.trans (QuadPoly.norm_congr rationalRingLaws (hq j))
          (QuadPoly.norm_one rationalRingLaws))))

/-- Unit-circle membership also in the explicit sum-of-two-squares coordinates. -/
theorem node_sum_squares_one (j : Nat) :
    (rationalRing.add (rationalRing.square ((node j).scalar))
      (rationalRing.square ((node j).linear))).Equivalent FiniteRatio.one :=
  rationalRingLaws.trans
    (rationalRingLaws.symm (ComplexGram.norm_eq_normSq rationalRing rationalRingLaws (node j)))
    (node_norm_one j)

/-- Clear the rational denominator without inspecting the inverse implementation. -/
theorem denominator_mul_node (j : Nat) :
    QuadPoly.Equivalent rationalRing
      (QuadPoly.mul rationalRing (QuadPoly.ofScalar rationalRing (denominator j)) (node j))
      (QuadPoly.square rationalRing (v j)) :=
  let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
    QuadPoly.ring rationalRing
  let gl : gr.Laws := QuadPoly.ringLaws rationalRingLaws
  have normScalar : gr.eqv (QuadPoly.ofScalar rationalRing (denominator j))
      (QuadPoly.ofScalar rationalRing (QuadPoly.norm rationalRing (u j))) :=
    And.intro (rationalRingLaws.symm (norm_u_integer j)) (rationalRingLaws.refl rationalRing.zero)
  have weight : gr.eqv (QuadPoly.ofScalar rationalRing (denominator j))
      (QuadPoly.mul rationalRing (u j) (v j)) :=
    gl.trans normScalar (gl.symm (weight_is_norm_scalar j))
  let vars := Variables.cons (u j) (.cons (v j) (.cons (q j) (Variables.nil gr)))
  have regroup : gr.eqv
      (gr.mul (gr.mul (u j) (v j)) (gr.mul (v j) (q j)))
      (gr.mul (gr.mul (u j) (q j)) (gr.square (v j))) :=
    prove gr gl vars (.mul (.mul e0 e1) (.mul e1 e2))
      (.mul (.mul e0 e2) e1.square) rfl
  gl.trans (gl.mul_congr weight (gl.refl (node j)))
    (gl.trans regroup
      (gl.trans (gl.mul_congr (hq j) (gl.refl (QuadPoly.square rationalRing (v j))))
        (gl.one_mul (QuadPoly.square rationalRing (v j)))))

private theorem v_integer_pair (j : Nat) :
    QuadPoly.Equivalent rationalRing (v j)
      (QuadPoly.pair FiniteRatio.one (FiniteRatio.ofInt (Int.ofNat j))) :=
  And.intro
    (rationalRingLaws.trans
      (rationalRingLaws.add_congr (rationalRingLaws.refl FiniteRatio.one)
        (rationalRingLaws.zero_mul (FiniteRatio.ofInt ((Int.ofNat j).neg))))
      (rationalRingLaws.add_zero FiniteRatio.one))
    (Eq.subst (motive := fun z =>
      (FiniteRatio.ofInt z).Equivalent (FiniteRatio.ofInt (Int.ofNat j)))
      (Int.neg_neg (Int.ofNat j)).symm
      (rationalRingLaws.refl (FiniteRatio.ofInt (Int.ofNat j))))

/-- The square of conj(u_j) has exact integer coordinates (1-j^2, j+j). -/
theorem v_square_integer (j : Nat) :
    QuadPoly.Equivalent rationalRing (QuadPoly.square rationalRing (v j))
      (QuadPoly.pair
        (FiniteRatio.ofInt (Int.one.add ((Int.square (Int.ofNat j)).neg)))
        (FiniteRatio.ofInt ((Int.ofNat j).add (Int.ofNat j)))) :=
  let x := FiniteRatio.ofInt (Int.ofNat j)
  let vars := Variables.cons x (Variables.nil rationalRing)
  have coordinates : QuadPoly.Equivalent rationalRing
      (QuadPoly.square rationalRing
        (QuadPoly.pair FiniteRatio.one x : RatQuadPoly Int.zero Int.one.neg))
      (QuadPoly.pair (rationalRing.sub rationalRing.one (rationalRing.square x))
        (rationalRing.add x x)) :=
    And.intro
      (prove rationalRing rationalRingLaws vars
        (.add (.mul .one .one) (.mul (.neg .one) (.mul e0 e0)))
        (.sub .one e0.square) rfl)
      (prove rationalRing rationalRingLaws vars
        (.add (.add (.mul .one e0) (.mul e0 .one)) (.mul .zero (.mul e0 e0)))
        (.add e0 e0) rfl)
  have integers : QuadPoly.Equivalent rationalRing
      (QuadPoly.pair (rationalRing.sub rationalRing.one (rationalRing.square x))
        (rationalRing.add x x) : RatQuadPoly Int.zero Int.one.neg)
      (QuadPoly.pair
        (FiniteRatio.ofInt (Int.one.add ((Int.square (Int.ofNat j)).neg)))
        (FiniteRatio.ofInt ((Int.ofNat j).add (Int.ofNat j)))) :=
    And.intro
      (rationalRingLaws.trans
        (rationalRingLaws.add_congr (rationalRingLaws.refl rationalRing.one)
          (rationalRingLaws.neg_congr (ofInt_mul (Int.ofNat j) (Int.ofNat j))))
        (ofInt_add Int.one ((Int.square (Int.ofNat j)).neg)))
      (ofInt_add (Int.ofNat j) (Int.ofNat j))
  QuadPoly.trans rationalRingLaws
    (QuadPoly.mul_congr rationalRingLaws (v_integer_pair j) (v_integer_pair j))
    (QuadPoly.trans rationalRingLaws coordinates integers)

/-- Three variables d,z.scalar,z.linear, only to remove zero coefficient terms. -/
private theorem scalar_mul_coordinates (d : FiniteRatio) (z : RatQuadPoly Int.zero Int.one.neg) :
    QuadPoly.Equivalent rationalRing (QuadPoly.mul rationalRing (QuadPoly.ofScalar rationalRing d) z)
      (QuadPoly.pair (rationalRing.mul d z.scalar) (rationalRing.mul d z.linear)) :=
  let vars := Variables.cons d (.cons z.scalar (.cons z.linear (Variables.nil rationalRing)))
  And.intro
    (prove rationalRing rationalRingLaws vars
      (.add (.mul e0 e1) (.mul (.neg .one) (.mul .zero e2))) (.mul e0 e1) rfl)
    (prove rationalRing rationalRingLaws vars
      (.add (.add (.mul e0 e2) (.mul .zero e1)) (.mul .zero (.mul .zero e2)))
      (.mul e0 e2) rfl)

/-- Cross-multiplied Cayley coordinates, with no unfolding of inv(u_j). -/
theorem node_coordinates_cleared (j : Nat) :
    And (((denominator j).mul ((node j).scalar)).Equivalent
      (FiniteRatio.ofInt (Int.one.add ((Int.square (Int.ofNat j)).neg))))
      (((denominator j).mul ((node j).linear)).Equivalent
        (FiniteRatio.ofInt ((Int.ofNat j).add (Int.ofNat j)))) :=
  QuadPoly.trans rationalRingLaws
    (QuadPoly.symm rationalRingLaws (scalar_mul_coordinates (denominator j) (node j)))
    (QuadPoly.trans rationalRingLaws (denominator_mul_node j) (v_square_integer j))

end Omega.LagrangeSchur.RationalCayleyIdentifications
