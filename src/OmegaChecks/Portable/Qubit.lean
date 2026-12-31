/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Geometry.Qubit

/-! Consumers of clock reversal, the homogeneous moments and the integer obstruction. -/

namespace OmegaChecks.Portable.Qubit

open Omega
open Omega.RingQuaternion (mul neg hopf Equiv)
open Omega.Qubit (Observable variance covariance bracket)

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The j translation gives the antipode on the Hopf sphere and squares to -1. -/
public theorem rightJ (x : RingQuaternion Int) :
    let j : RingQuaternion Int := ⟨Int.zero, Int.zero, Int.one, Int.zero⟩
    And (Equiv intRing (hopf intRing (mul intRing x j)) (neg intRing (hopf intRing x)))
      (Equiv intRing (mul intRing (mul intRing x j) j) (neg intRing x)) :=
  RingQuaternion.unit_clock_reversal intRingLaws x Int.one Int.zero rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- At twice the north pole the two transverse Pauli variances are four,
the covariance vanishes and the oriented bracket is two, even with scalar shifts. -/
public theorem twiceNorth :
    let v : Omega.Qubit.Vector Int := ⟨Int.zero, Int.zero, Int.two⟩
    let a : Observable Int := ⟨Int.one, Int.one, Int.zero, Int.zero⟩
    let b : Observable Int := ⟨Int.two, Int.zero, Int.one, Int.zero⟩
    let four := Int.two.mul Int.two
    And (Eq (variance intRing v a) four)
      (And (Eq (variance intRing v b) four)
        (And (Eq (covariance intRing v a b) Int.zero) (Eq (bracket intRing v a b) Int.two))) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The relation on rational coefficients is cross multiplication. -/
public theorem rationalEquality (v : Omega.Qubit.Vector FiniteRatio) (a b : Observable FiniteRatio) :
    let r := rationalRing
    FiniteRatio.Equivalent (r.mul (variance r v a) (variance r v b))
      (r.add (r.square (covariance r v a b))
        (r.mul (Omega.Qubit.normSq r v) (r.square (bracket r v a b)))) :=
  Omega.Qubit.uncertainty rationalRingLaws v a b

public theorem noSelector : Not (Exists (fun F => Omega.Qubit.OutcomeRule F)) :=
  fun h => h.elim Omega.Qubit.no_covariant_outcome

end OmegaChecks.Portable.Qubit
