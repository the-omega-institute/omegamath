/-
Copyright (c) 2027 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Data.Int.Basic
import all OmegaInit.Prelude
public import OmegaMath.Geometry.OctonionComparison

/-! AXIOM-Ω §11. Integral checks of the doubling convention, the two-generator
law and the failure of the unrestricted law. -/

namespace OmegaChecks.Portable.OctonionComparison
open Omega
open Omega.Octonion

/-- Move between the two bracketings inside a single span, with no unit assumption. -/
public theorem subsystem {A : Type} {rel : A → A → Prop} {r : CommRingOps A rel}
    (law : r.Laws) (a b : Octonion A) :
    let c := mul r a b
    let d := add r a b
    Equiv r (heap r (heap r d c a) b c) (heap r d c (heap r a b c)) :=
  let i := inSpan_left r a b
  let j := inSpan_right r a b
  let k := inSpan_product r a b
  span_para_assoc law (span_add i j) k i j k

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- Eight and five nonzero signed coordinates give squared length forty. -/
public theorem eight_squares :
    let p := Int.one
    let m := Int.one.neg
    let o := Int.zero
    let x : Octonion Int := ⟨⟨p, p, p, m⟩, ⟨p, m, p, m⟩⟩
    let y : Octonion Int := ⟨⟨p, o, m, p⟩, ⟨o, p, p, o⟩⟩
    let n := normSq intRing
    let four := Int.two.mul Int.two
    And (Eq (n (mul intRing x y)) ((n x).mul (n y)))
      (Eq (n (mul intRing x y)) ((four.mul Int.two).mul (four.add Int.one))) :=
  ⟨rfl, rfl⟩

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- Three independent imaginary directions in the middle Moufang identity. -/
public theorem middle :
    let m := mul intRing
    let a := e₁ intRing
    let b := e₂ intRing
    let c := e₄ intRing
    Eq (m (m c a) (m b c)) (m c (m (m a b) c)) := rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The mixed generator triple (a, ab, b) with ab = e₃. -/
public theorem two_generators :
    let m := mul intRing
    let a := e₁ intRing
    let b := e₂ intRing
    let c := m a b
    And (Eq c (e₃ intRing)) (Eq (m (m a c) b) (m a (m c b))) :=
  ⟨rfl, rfl⟩

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
public theorem unit_inputs :
    let u := IsUnit intRing
    And (u (one intRing)) (And (u (e₁ intRing)) (And (u (e₂ intRing))
      (And (u (e₄ intRing)) (u (e₇ intRing))))) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem opposite_signs : Not (Eq Int.one Int.one.neg) :=
  fun h => Int.not_nonneg_negSucc Nat.zero
    (Eq.subst (motive := Int.NonNeg) h (Int.NonNeg.mk Nat.one))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
public theorem not_associative :
    let m := mul intRing
    let a := e₁ intRing
    let b := e₂ intRing
    let c := e₄ intRing
    And (Eq (m (m a b) c) (e₇ intRing))
      (And (Eq (m a (m b c)) (neg intRing (e₇ intRing)))
        (Not (Equiv intRing (m (m a b) c) (m a (m b c))))) :=
  ⟨rfl, rfl, fun h => opposite_signs h.right.right.right.right⟩

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
public theorem not_para_associative :
    let h := heap intRing
    let o := one intRing
    let a := e₁ intRing
    let b := e₂ intRing
    let c := e₄ intRing
    Not (Equiv intRing (h (h a o b) o c) (h a o (h b o c))) :=
  fun p => opposite_signs p.right.right.right.right

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
public theorem transport :
    let k := comparison intRing
    let h := heap intRing
    let a := e₁ intRing
    let b := e₂ intRing
    let u := e₄ intRing
    let v := e₇ intRing
    And (Eq (k a b) Int.two)
      (And (Eq (k (h a u v) (h b u v)) (k a b))
        (Eq (k (h u v a) (h u v b)) (k a b))) :=
  ⟨rfl, rfl, rfl⟩

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- Perpendicular and parallel inputs reach the two ends of the comparison interval. -/
public theorem round_trip :
    let k := comparison intRing
    let a := e₁ intRing
    let b := e₄ intRing
    let f := fun w => k w (heap intRing a w a)
    let g := fun w => intRing.square (intRing.mul intRing.two (dot intRing w a))
    And (Eq (f b) (g b)) (And (Eq (f a) (g a)) (And (Eq (f b) Int.zero)
      (Eq (f a) (Int.two.mul Int.two)))) :=
  ⟨rfl, rfl, rfl, rfl⟩

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
public theorem clock :
    let p := Int.one
    let m := Int.one.neg
    let x : Octonion Int := ⟨⟨p, p, p, m⟩, ⟨p, m, p, m⟩⟩
    let t := mul intRing (e₁ intRing)
    let z := toComplex x
    And (Eq (t (t x)) (neg intRing x))
      (And (Eq (toComplex (t x)) (ComplexSplit.scale intRing ⟨Int.zero, Int.one⟩ z))
        (And (Eq (fromComplex z) x) (Eq (ComplexSplit.normSq intRing z) (normSq intRing x)))) :=
  ⟨rfl, rfl, rfl, rfl⟩

end OmegaChecks.Portable.OctonionComparison
