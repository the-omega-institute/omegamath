/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Ternion.Heap.Spinor

/-!
Independent signed consumers for the two proposed PythSpinor transport laws.
The producer names are intentionally absent before the actual declaration RED.
The concrete controls use existing certified units and literal signed targets.
-/

noncomputable section

namespace OmegaChecks.Portable.RationalSpinorTransport

open Omega

/-- The existing triad spelling must absorb the repeated right endpoint. -/
public theorem absorption (q p : Omega.PythSpinor) :
    Omega.PythSpinor.Equivalent (Omega.PythSpinor.triad q p p) q :=
  Omega.PythSpinor.triad_right_absorption q p

/-- The same signed contract is required for the explicit multiplication spelling. -/
public theorem absorptionMul (q p : Omega.PythSpinor) :
    Omega.PythSpinor.Equivalent ((q.mul p.conj).mul p) q :=
  Omega.PythSpinor.triad_right_absorption q p

/-- The later transport factor multiplies on the left, for every certified triple. -/
public theorem cocycle (p q t : Omega.PythSpinor) :
    Omega.PythSpinor.Equivalent
      ((t.mul q.conj).mul (q.mul p.conj)) (t.mul p.conj) :=
  Omega.PythSpinor.left_factor_cocycle p q t

-- Direct public proof terms keep these consumer-local fixtures usable in public
-- expected types without exposing a private certificate or requiring a tactic.
set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
@[expose] public def unitI : PythSpinor :=
  PythSpinor.ofNumerator (Quaternion.mk Int.zero Int.one Int.zero Int.zero)
    Nat.zero Omega.rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
@[expose] public def unitJ : PythSpinor :=
  PythSpinor.ofNumerator (Quaternion.mk Int.zero Int.zero Int.one Int.zero)
    Nat.zero Omega.rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
@[expose] public def unitK : PythSpinor :=
  PythSpinor.ofNumerator (Quaternion.mk Int.zero Int.zero Int.zero Int.one)
    Nat.zero Omega.rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
@[expose] public def scalarTwo : PythSpinor :=
  PythSpinor.ofNumerator (Quaternion.scalar (Int.ofNat 2)) Nat.one Omega.rfl

private theorem negOne_ne_one : Not (Eq Int.one.neg Int.one) :=
  fun h => Int.not_nonneg_negSucc Nat.zero
    (Eq.subst (motive := Int.NonNeg) h.symm (Int.NonNeg.mk Nat.one))

private theorem four_ne_one : Not (Eq (4 : Nat) Nat.one) :=
  fun h => Nat.succ_ne_zero 2 (Nat.succ.inj h)

public theorem identityTransport :
    PythSpinor.Equivalent
      (PythSpinor.triad PythSpinor.one PythSpinor.one PythSpinor.one)
      PythSpinor.one :=
  Omega.PythSpinor.triad_right_absorption PythSpinor.one PythSpinor.one

public theorem antipodeTransport :
    PythSpinor.Equivalent
      (PythSpinor.triad PythSpinor.antipode PythSpinor.one PythSpinor.one)
      PythSpinor.antipode :=
  Omega.PythSpinor.triad_right_absorption PythSpinor.antipode PythSpinor.one

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- Signed represented equality keeps the two unit antipodes distinct. -/
public theorem antipode_ne_one :
    Not (PythSpinor.Equivalent PythSpinor.antipode PythSpinor.one) :=
  fun h =>
    have coordinate :=
      ((PythSpinor.equivalent_iff_coordinates PythSpinor.antipode PythSpinor.one).mp h).left
    have cross : Eq (Int.one.neg.mul Int.one) (Int.one.mul Int.one) :=
      (IntRatio.value_cross_iff Int.one.neg Int.one Nat.one Nat.one
        (Nat.succ_ne_zero Nat.zero) (Nat.succ_ne_zero Nat.zero)).mp coordinate
    negOne_ne_one ((Int.mul_one Int.one.neg).symm.trans (cross.trans (Int.mul_one Int.one)))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- A scalar2/radius2 input transports one to the raw scalar4/radius4 representative. -/
public theorem nonreducedCoordinates :
    And
      (Eq ((PythSpinor.one.mul scalarTwo.conj).mul scalarTwo).num
        (Quaternion.scalar (Int.ofNat 4)))
      (Eq ((PythSpinor.one.mul scalarTwo.conj).mul scalarTwo).radius 4) :=
  And.intro Omega.rfl Omega.rfl

public theorem nonreducedTransport :
    PythSpinor.Equivalent
      ((PythSpinor.one.mul scalarTwo.conj).mul scalarTwo) PythSpinor.one :=
  Omega.PythSpinor.triad_right_absorption PythSpinor.one scalarTwo

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- Both raw numerator and radius differ from one's; the contract is Equivalent. -/
public theorem nonreducedRaw_ne_one :
    And
      (Not (Eq ((PythSpinor.one.mul scalarTwo.conj).mul scalarTwo).num
        PythSpinor.one.num))
      (Not (Eq ((PythSpinor.one.mul scalarTwo.conj).mul scalarTwo).radius
        PythSpinor.one.radius)) :=
  And.intro
    (fun h => four_ne_one (Int.ofNat_inj.mp (congrArg Quaternion.w h)))
    (fun h => four_ne_one h)

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- At p=one,q=I,t=J, the earlier factor is I and the later factor is K. -/
public theorem chronologyFactors :
    And (Eq (unitI.mul PythSpinor.one.conj).num unitI.num)
      (And (Eq (unitJ.mul unitI.conj).num unitK.num)
        (And (Eq (unitI.mul PythSpinor.one.conj).radius 1)
          (Eq (unitJ.mul unitI.conj).radius 1))) :=
  And.intro Omega.rfl (And.intro Omega.rfl (And.intro Omega.rfl Omega.rfl))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- Correct K*I has numerator J; reversed I*K has numerator -J. -/
public theorem chronologyCoordinates :
    And
      (Eq ((unitJ.mul unitI.conj).mul (unitI.mul PythSpinor.one.conj)).num unitJ.num)
      (Eq ((unitI.mul PythSpinor.one.conj).mul (unitJ.mul unitI.conj)).num unitJ.conj.num) :=
  And.intro Omega.rfl Omega.rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The literal signed J target is reconstructed from its four signed ratio readings. -/
public theorem correctOrderIsJ :
    PythSpinor.Equivalent
      ((unitJ.mul unitI.conj).mul (unitI.mul PythSpinor.one.conj)) unitJ :=
  (PythSpinor.equivalent_iff_coordinates
    ((unitJ.mul unitI.conj).mul (unitI.mul PythSpinor.one.conj)) unitJ).mpr
      (And.intro Omega.rfl (And.intro Omega.rfl (And.intro Omega.rfl Omega.rfl)))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- Reversing those same factors is not signed Equivalent to J. -/
public theorem reversedOrder_ne_J :
    Not (PythSpinor.Equivalent
      ((unitI.mul PythSpinor.one.conj).mul (unitJ.mul unitI.conj)) unitJ) :=
  fun h => negOne_ne_one (congrArg Quaternion.y h)

public theorem repeatedFirst (p t : PythSpinor) :
    PythSpinor.Equivalent
      ((t.mul p.conj).mul (p.mul p.conj)) (t.mul p.conj) :=
  Omega.PythSpinor.left_factor_cocycle p p t

public theorem repeatedLast (p q : PythSpinor) :
    PythSpinor.Equivalent
      ((q.mul q.conj).mul (q.mul p.conj)) (q.mul p.conj) :=
  Omega.PythSpinor.left_factor_cocycle p q q

end OmegaChecks.Portable.RationalSpinorTransport
