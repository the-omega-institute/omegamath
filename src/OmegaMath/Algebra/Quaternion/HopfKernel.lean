/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Quaternion.OverRing

/-!
Omega original.

Three polynomial forms of the ray kernel `⟨x, y⟩² + ⟨x, y i⟩²` over a commutative ring: the inner
product of Hopf images, the squared modulus of the spinor pairing, and the trace of the product
of unnormalized spinor projections.
-/

noncomputable section

@[expose] public section

namespace Omega.RingQuaternion

open Polynomial (Expr)

/-- A complex number `re + im i` with coordinates in an arbitrary type. -/
structure Complex (A : Type) where
  re : A
  im : A

/-- A pair of complex coordinates. -/
structure Spinor (A : Type) where
  up : Complex A
  down : Complex A

/-- A two-by-two complex matrix. -/
structure ComplexMatrix (A : Type) where
  upUp : Complex A
  upDown : Complex A
  downUp : Complex A
  downDown : Complex A

variable {A : Type} {rel : A → A → Prop} (r : CommRingOps A rel)

namespace Complex

def Equiv (a b : Complex A) : Prop := And (r.eqv a.re b.re) (r.eqv a.im b.im)

def add (a b : Complex A) : Complex A := ⟨r.add a.re b.re, r.add a.im b.im⟩

def mul (a b : Complex A) : Complex A :=
  ⟨r.sub (r.mul a.re b.re) (r.mul a.im b.im), r.add (r.mul a.re b.im) (r.mul a.im b.re)⟩

def conj (a : Complex A) : Complex A := ⟨a.re, r.neg a.im⟩

def scale (k : A) (a : Complex A) : Complex A := ⟨r.mul k a.re, r.mul k a.im⟩

def normSq (a : Complex A) : A := r.add (r.square a.re) (r.square a.im)

end Complex

/-- The spinor `(x₀ + x₁ i, -x₂ + x₃ i)` of a quaternion. -/
def spinor (x : RingQuaternion A) : Spinor A := ⟨⟨x.w, x.x⟩, ⟨r.neg x.y, x.z⟩⟩

/-- The Hermitian pairing `s̄₁ t₁ + s̄₂ t₂`. -/
def pairing (s t : Spinor A) : Complex A :=
  Complex.add r (Complex.mul r (Complex.conj r s.up) t.up)
    (Complex.mul r (Complex.conj r s.down) t.down)

/-- The unnormalized projection `s s†`. -/
def projection (s : Spinor A) : ComplexMatrix A :=
  ⟨Complex.mul r s.up (Complex.conj r s.up), Complex.mul r s.up (Complex.conj r s.down),
    Complex.mul r s.down (Complex.conj r s.up), Complex.mul r s.down (Complex.conj r s.down)⟩

namespace ComplexMatrix

def Equiv (a b : ComplexMatrix A) : Prop :=
  And (Complex.Equiv r a.upUp b.upUp) (And (Complex.Equiv r a.upDown b.upDown)
    (And (Complex.Equiv r a.downUp b.downUp) (Complex.Equiv r a.downDown b.downDown)))

def mul (a b : ComplexMatrix A) : ComplexMatrix A :=
  let entry := fun s t u v => Complex.add r (Complex.mul r s t) (Complex.mul r u v)
  ⟨entry a.upUp b.upUp a.upDown b.downUp, entry a.upUp b.upDown a.upDown b.downDown,
    entry a.downUp b.upUp a.downDown b.downUp, entry a.downUp b.upDown a.downDown b.downDown⟩

def trace (a : ComplexMatrix A) : Complex A := Complex.add r a.upUp a.downDown

/-- Conjugate transpose. -/
def adjoint (a : ComplexMatrix A) : ComplexMatrix A :=
  ⟨Complex.conj r a.upUp, Complex.conj r a.downUp, Complex.conj r a.upDown,
    Complex.conj r a.downDown⟩

def scale (k : A) (a : ComplexMatrix A) : ComplexMatrix A :=
  ⟨Complex.scale r k a.upUp, Complex.scale r k a.upDown, Complex.scale r k a.downUp,
    Complex.scale r k a.downDown⟩

end ComplexMatrix

/-- The Hopf image `x i x*`. -/
def hopf (x : RingQuaternion A) : RingQuaternion A := mul r (mul r x (unitI r)) (conj r x)

/-- The ray kernel `⟨x, y⟩² + ⟨x, y i⟩²` before division by the squared norms. -/
def rayKernel (x y : RingQuaternion A) : A :=
  r.add (r.square (dot r x y)) (r.square (dot r x (mul r y (unitI r))))

variable {r} (law : r.Laws)
include law

/-- The Hopf image is a pure quaternion. -/
theorem hopf_pure (x : RingQuaternion A) : r.eqv (hopf r x).w r.zero :=
  Polynomial.prove r law (valuation r x x)
    (hopf exprRing (variables Nat.zero)).w .zero rfl

/-- The Hopf image has squared norm `N(x)²`. -/
theorem normSq_hopf (x : RingQuaternion A) :
    r.eqv (normSq r (hopf r x)) (r.square (normSq r x)) :=
  have unit : r.eqv (normSq r (unitI r)) r.one :=
    Polynomial.prove r law (Polynomial.Variables.nil r) (normSq exprRing (unitI exprRing)) .one rfl
  have conjugate : r.eqv (normSq r (conj r x)) (normSq r x) :=
    Polynomial.prove r law (valuation r x x) (normSq exprRing (conj exprRing (variables Nat.zero)))
      (normSq exprRing (variables Nat.zero)) rfl
  law.trans (normSq_mul law (mul r x (unitI r)) (conj r x))
    (law.mul_congr (law.trans (normSq_mul law x (unitI r))
      (law.trans (law.mul_congr (law.refl (normSq r x)) unit) (law.mul_one (normSq r x))))
      conjugate)

/-- The Hopf image of `x i` is the Hopf image of `x`. -/
theorem hopf_mul_unitI (x : RingQuaternion A) :
    Equiv r (hopf r (mul r x (unitI r))) (hopf r x) :=
  let image := fun a : RingQuaternion Expr => hopf exprRing a
  let p := image (mul exprRing (variables Nat.zero) (unitI exprRing))
  let q := image (variables Nat.zero)
  let v := valuation r x x
  And.intro (Polynomial.prove r law v p.w q.w rfl)
    (And.intro (Polynomial.prove r law v p.x q.x rfl)
      (And.intro (Polynomial.prove r law v p.y q.y rfl)
        (Polynomial.prove r law v p.z q.z rfl)))

/-- Hopf form of the ray kernel: `2 (⟨x, y⟩² + ⟨x, y i⟩²) = N(x) N(y) + ⟨x i x*, y i y*⟩`. -/
theorem two_mul_rayKernel (x y : RingQuaternion A) :
    r.eqv (r.mul r.two (rayKernel r x y))
      (r.add (r.mul (normSq r x) (normSq r y)) (dot r (hopf r x) (hopf r y))) :=
  let a := (variables Nat.zero)
  let b := variables Nat.zero.succ.succ.succ.succ
  let image := fun a : RingQuaternion Expr => hopf exprRing a
  Polynomial.prove r law (valuation r x y)
    (Expr.two.mul ((dot exprRing a b).square.add
      (dot exprRing a (mul exprRing b (unitI exprRing))).square))
    (((normSq exprRing a).mul (normSq exprRing b)).add (dot exprRing (image a) (image b))) rfl

/-- The spinor of `x i` is `i` times the spinor of `x`. -/
theorem spinor_mul_unitI (x : RingQuaternion A) :
    And (Complex.Equiv r (spinor r (mul r x (unitI r))).up
        (Complex.mul r ⟨r.zero, r.one⟩ (spinor r x).up))
      (Complex.Equiv r (spinor r (mul r x (unitI r))).down
        (Complex.mul r ⟨r.zero, r.one⟩ (spinor r x).down)) :=
  let a := spinor exprRing (mul exprRing (variables Nat.zero) (unitI exprRing))
  let s := spinor exprRing (variables Nat.zero)
  let v := valuation r x x
  let up := Complex.mul exprRing ⟨.zero, .one⟩ s.up
  let down := Complex.mul exprRing ⟨.zero, .one⟩ s.down
  And.intro (And.intro (Polynomial.prove r law v a.up.re up.re rfl)
      (Polynomial.prove r law v a.up.im up.im rfl))
    (And.intro (Polynomial.prove r law v a.down.re down.re rfl)
      (Polynomial.prove r law v a.down.im down.im rfl))

/-- The pairing of spinors is `⟨x, y⟩ - ⟨x, y i⟩ i`. -/
theorem pairing_spinor (x y : RingQuaternion A) :
    Complex.Equiv r (pairing r (spinor r x) (spinor r y))
      ⟨dot r x y, r.neg (dot r x (mul r y (unitI r)))⟩ :=
  let a := (variables Nat.zero)
  let b := variables Nat.zero.succ.succ.succ.succ
  let p := pairing exprRing (spinor exprRing a) (spinor exprRing b)
  let v := valuation r x y
  And.intro (Polynomial.prove r law v p.re (dot exprRing a b) rfl)
    (Polynomial.prove r law v p.im (dot exprRing a (mul exprRing b (unitI exprRing))).neg rfl)

/-- Spinor form of the ray kernel: it is the squared modulus of the pairing of the spinors. -/
theorem normSq_pairing_spinor (x y : RingQuaternion A) :
    r.eqv (Complex.normSq r (pairing r (spinor r x) (spinor r y))) (rayKernel r x y) :=
  have h := pairing_spinor law x y
  law.trans (law.add_congr (law.mul_congr h.left h.left) (law.mul_congr h.right h.right))
    (Polynomial.prove r law (.cons (dot r x y) (.cons (dot r x (mul r y (unitI r)))
        (Polynomial.Variables.nil r)))
      (Polynomial.e0.square.add Polynomial.e1.neg.square)
      (Polynomial.e0.square.add Polynomial.e1.square) rfl)

/-- The unnormalized projection of a spinor is Hermitian, has trace `N(x)`, and satisfies
`P² = N(x) P`. -/
theorem projection_spinor (x : RingQuaternion A) :
    let P := projection r (spinor r x)
    And (ComplexMatrix.Equiv r (ComplexMatrix.adjoint r P) P)
      (And (Complex.Equiv r (ComplexMatrix.trace r P) ⟨normSq r x, r.zero⟩)
        (ComplexMatrix.Equiv r (ComplexMatrix.mul r P P)
          (ComplexMatrix.scale r (normSq r x) P))) :=
  let P := projection exprRing (spinor exprRing (variables Nat.zero))
  let Q := ComplexMatrix.mul exprRing P P
  let n := normSq exprRing (variables Nat.zero)
  let star := Complex.conj exprRing
  let scaled := Complex.scale exprRing n
  let v := valuation r x x
  And.intro
    (And.intro
      (And.intro (Polynomial.prove r law v (star P.upUp).re P.upUp.re rfl)
        (Polynomial.prove r law v (star P.upUp).im P.upUp.im rfl))
      (And.intro
        (And.intro (Polynomial.prove r law v (star P.downUp).re P.upDown.re rfl)
          (Polynomial.prove r law v (star P.downUp).im P.upDown.im rfl))
        (And.intro
          (And.intro (Polynomial.prove r law v (star P.upDown).re P.downUp.re rfl)
            (Polynomial.prove r law v (star P.upDown).im P.downUp.im rfl))
          (And.intro (Polynomial.prove r law v (star P.downDown).re P.downDown.re rfl)
            (Polynomial.prove r law v (star P.downDown).im P.downDown.im rfl)))))
    (And.intro
      (And.intro (Polynomial.prove r law v (Complex.add exprRing P.upUp P.downDown).re n rfl)
        (Polynomial.prove r law v (Complex.add exprRing P.upUp P.downDown).im .zero rfl))
      (And.intro
        (And.intro (Polynomial.prove r law v Q.upUp.re (scaled P.upUp).re rfl)
          (Polynomial.prove r law v Q.upUp.im (scaled P.upUp).im rfl))
        (And.intro
          (And.intro (Polynomial.prove r law v Q.upDown.re (scaled P.upDown).re rfl)
            (Polynomial.prove r law v Q.upDown.im (scaled P.upDown).im rfl))
          (And.intro
            (And.intro (Polynomial.prove r law v Q.downUp.re (scaled P.downUp).re rfl)
              (Polynomial.prove r law v Q.downUp.im (scaled P.downUp).im rfl))
            (And.intro (Polynomial.prove r law v Q.downDown.re (scaled P.downDown).re rfl)
              (Polynomial.prove r law v Q.downDown.im (scaled P.downDown).im rfl))))))

/-- Trace form of the ray kernel: the trace of the product of the unnormalized projections is
real and equals the ray kernel. -/
theorem trace_projection_mul (x y : RingQuaternion A) :
    Complex.Equiv r
      (ComplexMatrix.trace r (ComplexMatrix.mul r (projection r (spinor r x))
        (projection r (spinor r y))))
      ⟨rayKernel r x y, r.zero⟩ :=
  let a := (variables Nat.zero)
  let b := variables Nat.zero.succ.succ.succ.succ
  let Q := ComplexMatrix.mul exprRing (projection exprRing (spinor exprRing a))
    (projection exprRing (spinor exprRing b))
  let t := Complex.add exprRing Q.upUp Q.downDown
  let v := valuation r x y
  And.intro
    (Polynomial.prove r law v t.re
      ((dot exprRing a b).square.add (dot exprRing a (mul exprRing b (unitI exprRing))).square) rfl)
    (Polynomial.prove r law v t.im .zero rfl)

end Omega.RingQuaternion
