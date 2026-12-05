/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Matrix.LagrangeSchur.RationalSpinorFeatureSix

/-!
Omega original.

An explicit pair of signed rational unit spinors with different affine readings
from one. The existing six-coordinate action excludes a common bilateral match.
-/

noncomputable section
@[expose] public section

namespace Omega.LagrangeSchur.RationalSpinorPairObstruction

open RationalSpinorFeatureSix

private theorem source_input_nonzero :
    (Quaternion.mk (Int.ofNat 16) Int.one Int.one Int.zero).Nonzero :=
  (Quaternion.nonzero_iff_ne_zero _).mpr
    (fun h => Int.ofNat_succ_ne_zero 15 (congrArg Quaternion.w h))

private theorem target_input_nonzero :
    (Quaternion.mk (Int.ofNat 8) Int.one Int.one Int.zero).Nonzero :=
  (Quaternion.nonzero_iff_ne_zero _).mpr
    (fun h => Int.ofNat_succ_ne_zero 7 (congrArg Quaternion.w h))

/-- The public Cayley lift of (16,1,1,0), with its existing unit certificate. -/
def sourcePoint : PythSpinor :=
  PythSpinor.Phi (Int.ofNat 16) Int.one Int.one Int.zero
    ((Quaternion.nonzero_iff_ne_zero _).mpr
      (fun h => Int.ofNat_succ_ne_zero 15 (congrArg Quaternion.w h)))

/-- The public Cayley lift of (8,1,1,0), with its existing unit certificate. -/
def targetPoint : PythSpinor :=
  PythSpinor.Phi (Int.ofNat 8) Int.one Int.one Int.zero
    ((Quaternion.nonzero_iff_ne_zero _).mpr
      (fun h => Int.ofNat_succ_ne_zero 7 (congrArg Quaternion.w h)))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- Exact unreduced signed numerator and positive radius of the source. -/
theorem sourcePoint_coordinates :
    And (Eq sourcePoint.num
      (Quaternion.mk (Int.ofNat 254) (Int.ofNat 32) (Int.ofNat 32) Int.zero))
      (Eq sourcePoint.radius 258) :=
  have coordinates :=
    PythSpinor.phi_coordinates (Int.ofNat 16) Int.one Int.one Int.zero source_input_nonzero
  And.intro (coordinates.left.trans rfl) (coordinates.right.trans rfl)

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- Exact unreduced signed numerator and positive radius of the target. -/
theorem targetPoint_coordinates :
    And (Eq targetPoint.num
      (Quaternion.mk (Int.ofNat 62) (Int.ofNat 16) (Int.ofNat 16) Int.zero))
      (Eq targetPoint.radius 66) :=
  have coordinates :=
    PythSpinor.phi_coordinates (Int.ofNat 8) Int.one Int.one Int.zero target_input_nonzero
  And.intro (coordinates.left.trans rfl) (coordinates.right.trans rfl)

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- K(one,sourcePoint) is 128/129; the stored denominator field is 128. -/
theorem kernel_source :
    (RationalSpinorGram.kernel PythSpinor.one sourcePoint).Equivalent
      (FiniteRatio.mk (Int.ofNat 128) 128) :=
  let reading := fun (q : Quaternion) (r : Nat) =>
    let radius := PythSpinor.one.radius.mul r
    IntRatio.value ((Int.ofNat radius).add (PythSpinor.one.num.dot q))
      (radius.mul Nat.zero.succ.succ)
  have coordinates :=
    Eq.map₂ reading sourcePoint_coordinates.left sourcePoint_coordinates.right
  (RationalSpinorGram.kernel_toRatio PythSpinor.one sourcePoint).trans
    (Eq.subst (motive := fun value =>
      IntRatio.Equivalent value (FiniteRatio.mk (Int.ofNat 128) 128).toRatio)
      coordinates.symm (IntRatio.value_scale (Int.ofNat 128) 129 3))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- K(one,targetPoint) is 32/33; the stored denominator field is 32. -/
theorem kernel_target :
    (RationalSpinorGram.kernel PythSpinor.one targetPoint).Equivalent
      (FiniteRatio.mk (Int.ofNat 32) 32) :=
  let reading := fun (q : Quaternion) (r : Nat) =>
    let radius := PythSpinor.one.radius.mul r
    IntRatio.value ((Int.ofNat radius).add (PythSpinor.one.num.dot q))
      (radius.mul Nat.zero.succ.succ)
  have coordinates :=
    Eq.map₂ reading targetPoint_coordinates.left targetPoint_coordinates.right
  (RationalSpinorGram.kernel_toRatio PythSpinor.one targetPoint).trans
    (Eq.subst (motive := fun value =>
      IntRatio.Equivalent value (FiniteRatio.mk (Int.ofNat 32) 32).toRatio)
      coordinates.symm (IntRatio.value_scale (Int.ofNat 32) 33 3))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- Cross multiplication would assert 4224 = 4128. -/
theorem kernel_values_ne :
    Not (FiniteRatio.Equivalent (FiniteRatio.mk (Int.ofNat 128) 128)
      (FiniteRatio.mk (Int.ofNat 32) 32)) :=
  fun h => Nat.succ_ne_zero 95
    (Nat.add_left_cancel
      (show Eq ((4128 : Nat).add 96) ((4128 : Nat).add Nat.zero)
        from Int.ofNat_inj.mp h))

/-- No two certified rational unit factors fix one and send the source to the target. -/
theorem no_bilateral_pair (L R : PythSpinor) :
    Not (And
      (PythSpinor.Equivalent ((L.mul PythSpinor.one).mul R.conj) PythSpinor.one)
      (PythSpinor.Equivalent ((L.mul sourcePoint).mul R.conj) targetPoint)) :=
  fun matching =>
    have first := equivalent_trans (act6_feature6 L R PythSpinor.one)
      (feature6_respects_equivalent matching.left)
    have second := equivalent_trans (act6_feature6 L R sourcePoint)
      (feature6_respects_equivalent matching.right)
    have dots := rationalRingLaws.trans
      (rationalRingLaws.symm
        (dot6_act6 L R (feature6 PythSpinor.one) (feature6 sourcePoint)))
      (dot6_congr first second)
    have kernels := rationalRingLaws.trans
      (rationalRingLaws.symm (dot6_feature_kernel PythSpinor.one sourcePoint))
      (rationalRingLaws.trans dots (dot6_feature_kernel PythSpinor.one targetPoint))
    kernel_values_ne (rationalRingLaws.trans (rationalRingLaws.symm kernel_source)
      (rationalRingLaws.trans kernels kernel_target))

end Omega.LagrangeSchur.RationalSpinorPairObstruction
