/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Data.Int.Basic
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Quaternion.HopfKernel
public import OmegaMath.Geometry.Cayley3D.RotationQuaternion

/-!
Omega original.

AXIOM-Ω §§5 and 9. Right translations perpendicular to the clock reverse its Hopf
axis (prop:clock, thm:wigner iv). The homogeneous uncertainty equality (thm:unc)
needs no division. An integer half-turn obstructs an equivariant choice of outcome
(prop:nooutcome).
-/

noncomputable section
@[expose] public section

namespace Omega.RingQuaternion

variable {A : Type} {rel : A → A → Prop} (r : CommRingOps A rel)

/-- The full plane of pure quaternions perpendicular to the clock i. -/
def transverse (b c : A) : RingQuaternion A := ⟨r.zero, r.zero, b, c⟩

variable {r} (law : r.Laws)
include law

/-- Right multiplication by bj + ck anticommutes with right multiplication by i. -/
theorem clock_anticommutes (x : RingQuaternion A) (b c : A) :
    let u := transverse r b c
    Equiv r (mul r (mul r x u) (unitI r)) (neg r (mul r (mul r x (unitI r)) u)) :=
  let e := exprRing
  let a := variables Nat.zero
  let u := transverse e Polynomial.e4 Polynomial.e5
  certify law (values x (.cons b (.cons c (.nil r))))
    (mul e (mul e a u) (unitI e)) (neg e (mul e (mul e a (unitI e)) u)) rfl rfl rfl rfl

/-- The Hopf axis reverses with scale b² + c². -/
theorem hopf_transverse (x : RingQuaternion A) (b c : A) :
    Equiv r (hopf r (mul r x (transverse r b c)))
      (scale r (r.neg (r.add (r.square b) (r.square c))) (hopf r x)) :=
  let e := exprRing
  let a := variables Nat.zero
  let u := transverse e Polynomial.e4 Polynomial.e5
  let n := Polynomial.e4.square.add Polynomial.e5.square
  certify law (values x (.cons b (.cons c (.nil r))))
    (hopf e (mul e a u)) (scale e n.neg (hopf e a)) rfl rfl rfl rfl

/-- Two translations act by the negative squared length of the translator. -/
theorem transverse_twice (x : RingQuaternion A) (b c : A) :
    let u := transverse r b c
    Equiv r (mul r (mul r x u) u) (scale r (r.neg (r.add (r.square b) (r.square c))) x) :=
  let e := exprRing
  let a := variables Nat.zero
  let u := transverse e Polynomial.e4 Polynomial.e5
  let n := Polynomial.e4.square.add Polynomial.e5.square
  certify law (values x (.cons b (.cons c (.nil r))))
    (mul e (mul e a u) u) (scale e n.neg a) rfl rfl rfl rfl

/-- A unit translation reverses the Hopf image and squares to the antipodal map. -/
theorem unit_clock_reversal (x : RingQuaternion A) (b c : A)
    (h : r.eqv (r.add (r.square b) (r.square c)) r.one) :
    let u := transverse r b c
    And (Equiv r (hopf r (mul r x u)) (neg r (hopf r x)))
      (Equiv r (mul r (mul r x u) u) (neg r x)) :=
  have step := fun t : A =>
    law.trans (law.neg_mul (r.add (r.square b) (r.square c)) t)
      (law.neg_congr (law.trans (law.mul_congr h (law.refl t)) (law.one_mul t)))
  have reduce : ∀ y : RingQuaternion A,
      Equiv r (scale r (r.neg (r.add (r.square b) (r.square c))) y) (neg r y) :=
    fun y => ⟨step y.w, step y.x, step y.y, step y.z⟩
  And.intro (trans law (hopf_transverse law x b c) (reduce (hopf r x)))
    (trans law (transverse_twice law x b c) (reduce x))

end Omega.RingQuaternion

namespace Omega.Qubit

/-- Three coordinates in the Bloch basis. -/
structure Vector (A : Type) where
  x : A
  y : A
  z : A

/-- The observable a₀ I + a · σ. The scalar shift drops out of all three moments. -/
structure Observable (A : Type) where
  offset : A
  axis : Vector A

variable {A : Type} {rel : A → A → Prop} (r : CommRingOps A rel)

def dot (a b : Vector A) : A :=
  r.add (r.mul a.x b.x) (r.add (r.mul a.y b.y) (r.mul a.z b.z))

def cross (a b : Vector A) : Vector A :=
  ⟨r.sub (r.mul a.y b.z) (r.mul a.z b.y), r.sub (r.mul a.z b.x) (r.mul a.x b.z),
    r.sub (r.mul a.x b.y) (r.mul a.y b.x)⟩

def normSq (a : Vector A) : A := dot r a a

def covariance (v : Vector A) (a b : Observable A) : A :=
  r.sub (r.mul (normSq r v) (dot r a.axis b.axis))
    (r.mul (dot r a.axis v) (dot r b.axis v))

def variance (v : Vector A) (a : Observable A) : A := covariance r v a a

def bracket (v : Vector A) (a b : Observable A) : A := dot r (cross r a.axis b.axis) v

open Polynomial

private def coords (a : Vector A) (tail : Variables A) : Variables A :=
  .cons a.x (.cons a.y (.cons a.z tail))

private def X : Vector Expr := ⟨e0, e1, e2⟩
private def Y : Vector Expr := ⟨e3, e4, e5⟩
private def Z : Vector Expr := ⟨e6, e7, .var Nat.zero.succ.succ.succ.succ.succ.succ.succ.succ⟩

variable {r} (law : r.Laws)
include law

/-- The covariance is the dot product of the two cross products with the state. -/
theorem covariance_cross (v : Vector A) (a b : Observable A) :
    r.eqv (covariance r v a b) (dot r (cross r a.axis v) (cross r b.axis v)) :=
  let e := exprRing
  prove r law (coords a.axis (coords b.axis (coords v (.nil r))))
    (covariance e Z ⟨.zero, X⟩ ⟨.zero, Y⟩) (dot e (cross e X Z) (cross e Y Z)) rfl

private theorem lagrange (x y : Vector A) :
    r.eqv (r.mul (normSq r x) (normSq r y))
      (r.add (r.square (dot r x y)) (normSq r (cross r x y))) :=
  let e := exprRing
  prove r law (coords x (coords y (.nil r))) (e.mul (normSq e X) (normSq e Y))
    (e.add (e.square (dot e X Y)) (normSq e (cross e X Y))) rfl

/-- (a × v) × (b × v) is the bracket times v. Check the three coordinates
before squaring, so that the kernel never has to expand the degree-eight identity. -/
private theorem bracket_norm (v : Vector A) (a b : Observable A) :
    r.eqv (normSq r (cross r (cross r a.axis v) (cross r b.axis v)))
      (r.mul (normSq r v) (r.square (bracket r v a b))) :=
  let e := exprRing
  let vars := coords a.axis (coords b.axis (coords v (.nil r)))
  let t := cross e (cross e X Z) (cross e Y Z)
  let k := dot e (cross e X Y) Z
  have square := fun {s t : A} (h : r.eqv s t) => law.mul_congr h h
  have hx := square (prove r law vars t.x (k.mul Z.x) rfl)
  have hy := square (prove r law vars t.y (k.mul Z.y) rfl)
  have hz := square (prove r law vars t.z (k.mul Z.z) rfl)
  let scaled : Vector Expr := ⟨e3.mul X.x, e3.mul X.y, e3.mul X.z⟩
  law.trans (law.add_congr hx (law.add_congr hy hz))
    (prove r law (coords v (.cons (bracket r v a b) (.nil r)))
      (normSq e scaled) (e.mul (normSq e X) e3.square) rfl)

/-- Homogeneous Schrödinger equality, including null vectors and rings with zero divisors. -/
theorem uncertainty (v : Vector A) (a b : Observable A) :
    r.eqv (r.mul (variance r v a) (variance r v b))
      (r.add (r.square (covariance r v a b)) (r.mul (normSq r v) (r.square (bracket r v a b)))) :=
  have h := law.symm (covariance_cross law v a b)
  law.trans (law.mul_congr (covariance_cross law v a a) (covariance_cross law v b b))
    (law.trans (lagrange law (cross r a.axis v) (cross r b.axis v))
      (law.add_congr (law.mul_congr h h) (bracket_norm law v a b)))

/-- The exact pure-state equality. -/
theorem uncertainty_unit (v : Vector A) (a b : Observable A) (hv : r.eqv (normSq r v) r.one) :
    r.eqv (r.mul (variance r v a) (variance r v b))
      (r.add (r.square (covariance r v a b)) (r.square (bracket r v a b))) :=
  let k := r.square (bracket r v a b)
  law.trans (uncertainty law v a b) (law.add_congr (law.refl _)
    (law.trans (law.mul_congr hv (law.refl k)) (law.one_mul k)))

omit law

/-! ### No covariant outcome on unordered tests -/

def opposite (p : Vec3) : Vec3 := ⟨p.x.neg, p.y.neg, p.z.neg⟩

/-- Only orthogonal unit inputs are constrained. Replacing p by -p presents
the same test, so the selected vector must be unchanged. -/
def OutcomeRule (F : Vec3 → Vec3 → Vec3) : Prop :=
  ∀ q p : Vec3, Eq (q.dot3 q) Int.one → Eq (p.dot3 p) Int.one → Eq (q.dot3 p) Int.zero →
    And (Or (Eq (F q p) p) (Eq (F q p) (opposite p)))
      (And (Eq (F q (opposite p)) (F q p))
        (∀ g : Mat3, g.IsRotation Int.one → Eq (F (g.apply q) (g.apply p)) (g.apply (F q p))))

/-- The adjoint of i, the half-turn diag(1, -1, -1). -/
def halfTurn : Mat3 := Geometry.Cayley3D.adjointMatrixNum ⟨Int.zero, Int.one, Int.zero, Int.zero⟩

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
theorem halfTurn_rotation : halfTurn.IsRotation Int.one := And.intro rfl rfl

theorem halfTurn_rational : RatMat3.SpecialOrthogonal ⟨halfTurn, Nat.zero⟩ :=
  Geometry.Cayley3D.specialOrthogonal_of_isRotation halfTurn_rotation

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- Equivariance forces a fixed point of a rotation exchanging both possible answers. -/
theorem no_covariant_outcome (F : Vec3 → Vec3 → Vec3) : Not (OutcomeRule F) :=
  fun rule =>
    let q : Vec3 := ⟨Int.one, Int.zero, Int.zero⟩
    let p : Vec3 := ⟨Int.zero, Int.one, Int.zero⟩
    have valid := rule q p rfl rfl rfl
    have rotated : Eq (F q (opposite p)) (halfTurn.apply (F q p)) :=
      valid.right.right halfTurn halfTurn_rotation
    have fixed := valid.right.left.symm.trans rotated
    have distinct : Not (Eq p (opposite p)) := fun h =>
      Int.not_nonneg_negSucc Nat.zero (Eq.subst (motive := Int.NonNeg)
        (congrArg Vec3.y h) (Int.NonNeg.mk Nat.one))
    have transfer := fun {v : Vec3} (h : Eq (F q p) v) =>
      h.symm.trans (fixed.trans (congrArg halfTurn.apply h))
    valid.left.elim (fun h => distinct (transfer h)) (fun h => distinct (transfer h).symm)

end Omega.Qubit
