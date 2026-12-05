/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Matrix.LagrangeSchur.RationalSpinorFeatureSix
public import OmegaMath.Matrix.LagrangeSchur.RationalSpinorPairObstruction

/-!
Independent consumer of the proposed signed native pair-obstruction interface.
The second import is intentionally absent before the actual missing-module RED.
No raw quaternion chord, projective identification, or physical claim is tested.
-/

namespace OmegaChecks.Portable.RationalSpinorPairObstruction

open Omega.LagrangeSchur.RationalSpinorPairObstruction

/-- Exact unreduced coordinates, independent of the producer's calculation method. -/
public theorem sourceCoordinates :
    Omega.And
      (Omega.Eq sourcePoint.num
        (Omega.Quaternion.mk (Omega.Int.ofNat 254) (Omega.Int.ofNat 32)
          (Omega.Int.ofNat 32) Omega.Int.zero))
      (Omega.Eq sourcePoint.radius 258) :=
  Omega.LagrangeSchur.RationalSpinorPairObstruction.sourcePoint_coordinates

/-- The target retains its positive radius and the signed four coordinates. -/
public theorem targetCoordinates :
    Omega.And
      (Omega.Eq targetPoint.num
        (Omega.Quaternion.mk (Omega.Int.ofNat 62) (Omega.Int.ofNat 16)
          (Omega.Int.ofNat 16) Omega.Int.zero))
      (Omega.Eq targetPoint.radius 66) :=
  Omega.LagrangeSchur.RationalSpinorPairObstruction.targetPoint_coordinates

/-- Unit certification is consumed from the existing PythSpinor carrier. -/
public theorem sourceNorm :
    Omega.Eq sourcePoint.num.normSq (sourcePoint.radius.mul sourcePoint.radius) :=
  Omega.PythSpinor.normSq_eq sourcePoint

public theorem targetNorm :
    Omega.Eq targetPoint.num.normSq (targetPoint.radius.mul targetPoint.radius) :=
  Omega.PythSpinor.normSq_eq targetPoint

/-- The second FiniteRatio field is 129-1, not the denominator 129. -/
public theorem sourceKernel :
    (Omega.LagrangeSchur.RationalSpinorGram.kernel
      Omega.PythSpinor.one sourcePoint).Equivalent
        (Omega.FiniteRatio.mk (Omega.Int.ofNat 128) 128) :=
  Omega.LagrangeSchur.RationalSpinorPairObstruction.kernel_source

/-- The literal expected target reading is 32/33. -/
public theorem targetKernel :
    (Omega.LagrangeSchur.RationalSpinorGram.kernel
      Omega.PythSpinor.one targetPoint).Equivalent
        (Omega.FiniteRatio.mk (Omega.Int.ofNat 32) 32) :=
  Omega.LagrangeSchur.RationalSpinorPairObstruction.kernel_target

public theorem kernelValuesDiffer :
    Omega.Not
      (Omega.FiniteRatio.Equivalent
        (Omega.FiniteRatio.mk (Omega.Int.ofNat 128) 128)
        (Omega.FiniteRatio.mk (Omega.Int.ofNat 32) 32)) :=
  Omega.LagrangeSchur.RationalSpinorPairObstruction.kernel_values_ne

/-- Both factors are arbitrary existing certified units; the right factor is conjugated. -/
public theorem noFixedBilateralPair (L R : Omega.PythSpinor) :
    Omega.Not
      (Omega.And
        (Omega.PythSpinor.Equivalent
          ((L.mul Omega.PythSpinor.one).mul R.conj) Omega.PythSpinor.one)
        (Omega.PythSpinor.Equivalent
          ((L.mul sourcePoint).mul R.conj) targetPoint)) :=
  Omega.LagrangeSchur.RationalSpinorPairObstruction.no_bilateral_pair L R

/-- Independent existing-supplier control, valid for every six-coordinate input. -/
public theorem identityFeature
    (u : Omega.LagrangeSchur.RationalSpinorFeatureSix.Feature6) :
    (Omega.LagrangeSchur.RationalSpinorFeatureSix.act6
      Omega.PythSpinor.one Omega.PythSpinor.one u).Equivalent u :=
  Omega.LagrangeSchur.RationalSpinorFeatureSix.act6_identity u

-- These local concrete reductions follow the convention of PythSpinor.one_norm.
-- They are uncompiled candidates; no heartbeat or audit policy is changed.
set_option allowUnsafeReducibility true in
attribute [local semireducible]
  Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
public theorem signedOne :
    Omega.IntRatio.Equivalent
      (Omega.PythSpinor.kappa_spin Omega.PythSpinor.one Omega.PythSpinor.one)
      (Omega.IntRatio.ofInt Omega.Int.one) :=
  Omega.IntRatio.value_self _ (Omega.Nat.succ_ne_zero _)

set_option allowUnsafeReducibility true in
attribute [local semireducible]
  Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
public theorem signedAntipode :
    Omega.IntRatio.Equivalent
      (Omega.PythSpinor.kappa_spin Omega.PythSpinor.one Omega.PythSpinor.antipode)
      (Omega.IntRatio.ofInt Omega.Int.zero) :=
  Omega.IntRatio.value_zero _ (Omega.Nat.succ_ne_zero _)

/-- The finite K reading agrees with the signed scalar, not squared projective overlap. -/
public theorem kernelAntipode :
    Omega.IntRatio.Equivalent
      (Omega.LagrangeSchur.RationalSpinorGram.kernel
        Omega.PythSpinor.one Omega.PythSpinor.antipode).toRatio
      (Omega.IntRatio.ofInt Omega.Int.zero) :=
  (Omega.LagrangeSchur.RationalSpinorGram.kernel_toRatio
    Omega.PythSpinor.one Omega.PythSpinor.antipode).trans signedAntipode

set_option allowUnsafeReducibility true in
attribute [local semireducible]
  Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
public theorem projectiveAntipode :
    Omega.IntRatio.Equivalent
      (Omega.PythSpinor.kappa_proj Omega.PythSpinor.one Omega.PythSpinor.antipode)
      (Omega.IntRatio.ofInt Omega.Int.one) :=
  Omega.IntRatio.value_self _ (Omega.Nat.succ_ne_zero _)

end OmegaChecks.Portable.RationalSpinorPairObstruction
