/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Geometry.LocalRotations
public import OmegaMath.Geometry.MirrorEntanglement

/-! Independent consumers of AXIOM-Ω §8 on both backends. -/

namespace OmegaChecks.Portable.CompositeReflection

open Omega
open Omega.Composite

/-- The vector forced by the tests has the right squared length even for nonunits. -/
public theorem forcedNorm {n : Nat} {A : Type} {rel : A → A → Prop} {r : CommRingOps A rel}
    (law : r.Laws) (x w z : Vec n A) (tests : ∀ a, C2 r x w z (basis r a)) :
    And (Equiv r z (reflect r x w))
      (r.eqv (normSq r (reflect r x w)) (r.mul (r.square (normSq r x)) (normSq r w))) :=
  ⟨C2_unique law x w z tests, dot_reflect law x w w⟩

/-- A distance-three generator, including the change of phase. -/
public theorem oppositeCorners {A : Type} {rel : A → A → Prop} {r : CommRingOps A rel}
    (law : r.Laws) :
    let a := cons .false (cons .false (n := Nat.zero) Bool.false)
    let b := cons .true (cons .true (n := Nat.zero) Bool.true)
    Generated r CommonFactor (E r a b) :=
  generate_local law _ _ (fun h =>
    Eq.subst (motive := fun i => Bool.rec (motive := fun _ => Prop) True False i)
      (congrArg head h) True.intro)

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- Each local pairing is -2i for the input (1+i,0). Their product is -4. -/
public theorem phaseCrossTerm :
    let x := ketZero intRing
    let u : Composite.Qubit Int := fun a => Bool.rec Int.one Int.zero (head a)
    Eq (dot intRing (tensor intRing u u) (componentwise intRing x x u u))
      (Int.two.mul Int.two).neg :=
  rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
public theorem integerMirror :
    let m := mirror intRing
    let four := Int.two.mul Int.two
    And (Eq (det2 intRing m).re Int.two.neg)
      (And (Eq (normSq intRing m) four)
        (And (Eq (concurrenceSqNum intRing m) (four.mul four))
          (And (Eq (dot intRing (input intRing) (separate intRing)) Int.zero)
            (Eq (dot intRing (input intRing) m) Int.two.neg)))) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

public theorem noProduct (u v : Composite.Qubit Int) :
    Not (Eq (tensor intRing u v) (mirror intRing)) :=
  fun h => int_entangled ⟨u, v, h⟩

end OmegaChecks.Portable.CompositeReflection
