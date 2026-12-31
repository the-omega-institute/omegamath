/-
Copyright (c) 2027 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Geometry.VelocitySpace
public import OmegaMath.Geometry.ElectroweakMassForm

/-! AXIOM-Ω §§10–11. Shared consumers and integer checks of the signs and scales. -/

namespace OmegaChecks.Portable.VelocityAndMass
open Omega
open Omega.RingQuaternion (Complex ComplexMatrix)
open Omega.Velocity
open Omega.Electroweak

variable {A : Type} {rel : A → A → Prop} {r : CommRingOps A rel}

/-- The SL₂ condition implies the two directions of boundary preservation. -/
public theorem sl_boundary (law : r.Laws) (g : ComplexMatrix A)
    (sl : Complex.Equiv r (Composite.determinant r g) ⟨r.one,r.zero⟩) (h : Herm2 A) :
    Iff (r.eqv (Composite.determinant r (congruence r g (pauli r h))).re r.zero)
      (r.eqv (det r h) r.zero) :=
  have d := (det_pauli law h).left
  have b := boundary_matrix law g (pauli r h) (sl_factor law g sl)
  Iff.intro (fun p => law.trans (law.symm d) (b.mp p)) (fun p => b.mpr (law.trans d p))

/-- Complementarity on the normalized slice, with the marginal determinant. -/
public theorem budget (law : r.Laws) (w : Composite.PairState A) (p : Qubit.Vector A)
    (u : r.eqv (Composite.normSq r w) r.one) (v : r.eqv (Qubit.normSq r p) r.one) :
    r.eqv (r.add (r.add (r.square (predictability r w p)) (Qubit.normSq r (visibility r w p)))
      (det r (marginal r w))) r.one :=
  law.trans (law.add_congr (law.refl _) (marginal_det law w)) (jakob_bergou_unit law w p u v)

public theorem photon_density (law : r.Laws) (q : Form A) (inv : Custodial r q)
    (two : Regular r r.two) (g h : A) :
    r.eqv (evalForm r q ⟨r.mul g r.zero, r.mul g r.zero, neutral r g h (photon r g h)⟩) r.zero :=
  let v := photon r g h
  have p := law.trans (law.symm (quadratic law g h v))
    (RingQuaternion.dot_congr law (RingQuaternion.refl law v) (photon_null law g h))
  have vanish := fun a : A => law.mul_zero a
  have n := law.trans p (law.trans (law.add_congr
    (law.add_congr (vanish v.w) (vanish v.x)) (law.add_congr (vanish v.y) (vanish v.z)))
    (law.trans (law.add_congr (law.add_zero _) (law.add_zero _)) (law.add_zero _)))
  law.trans (unique_density law q inv two g h v)
    (law.trans (law.mul_congr (law.refl _) n) (law.mul_zero _))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The simplest integral SL₂ shear has odd trace on the image of I. -/
public theorem shear :
    let o : Complex Int := ⟨Int.one, Int.zero⟩
    let g : ComplexMatrix Int := ⟨o, o, ⟨Int.zero,Int.zero⟩, o⟩
    let m := congruence intRing g (identity intRing)
    And (Eq (factor intRing g) Int.one)
      (And (Eq (ComplexMatrix.trace intRing m).re (Int.two.add Int.one))
        (Eq (Composite.determinant intRing m).re Int.one)) :=
  ⟨rfl, rfl, rfl⟩

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
public theorem mirror :
    let w := Composite.mirror intRing
    let four := Int.two.mul Int.two
    And (Eq (Qubit.normSq intRing (bloch intRing w)) Int.zero)
      (Eq (Composite.concurrenceSqNum intRing w) (four.mul four)) :=
  ⟨rfl, rfl⟩

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- Equal couplings give a primitive null vector even when the displayed photon is divisible. -/
public theorem integer_kernel :
    let v : RingQuaternion Int := ⟨Int.zero, Int.zero, Int.one, Int.one⟩
    And (Eq (mass intRing Int.two Int.two v) (zero intRing))
      (Eq (photon intRing Int.two Int.two) (RingQuaternion.scale intRing Int.two v)) :=
  ⟨rfl, rfl⟩

end OmegaChecks.Portable.VelocityAndMass
