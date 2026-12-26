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

private def exprMul (a b : Complex Expr) : Complex Expr :=
  ⟨(a.re.mul b.re).sub (a.im.mul b.im), (a.re.mul b.im).add (a.im.mul b.re)⟩

private def exprAdd (a b : Complex Expr) : Complex Expr := ⟨a.re.add b.re, a.im.add b.im⟩

private def exprConj (a : Complex Expr) : Complex Expr := ⟨a.re, a.im.neg⟩

private def exprScale (k : Expr) (a : Complex Expr) : Complex Expr := ⟨k.mul a.re, k.mul a.im⟩

private def exprSpinor (x : Form) : Spinor Expr := ⟨⟨x.w, x.x⟩, ⟨x.y.neg, x.z⟩⟩

private def exprPairing (s t : Spinor Expr) : Complex Expr :=
  exprAdd (exprMul (exprConj s.up) t.up) (exprMul (exprConj s.down) t.down)

private def exprProjection (s : Spinor Expr) : ComplexMatrix Expr :=
  ⟨exprMul s.up (exprConj s.up), exprMul s.up (exprConj s.down),
    exprMul s.down (exprConj s.up), exprMul s.down (exprConj s.down)⟩

private def exprMatrixMul (a b : ComplexMatrix Expr) : ComplexMatrix Expr :=
  let entry := fun s t u v => exprAdd (exprMul s t) (exprMul u v)
  ⟨entry a.upUp b.upUp a.upDown b.downUp, entry a.upUp b.upDown a.upDown b.downDown,
    entry a.downUp b.upUp a.downDown b.downUp, entry a.downUp b.upDown a.downDown b.downDown⟩

variable {r} (law : r.Laws)
include law

/-- The Hopf image is a pure quaternion. -/
theorem hopf_pure (x : RingQuaternion A) : r.eqv (hopf r x).w r.zero :=
  Polynomial.prove r law (valuation r x x)
    ((Form.first.mul Form.unitI).mul Form.first.conj).w .zero rfl

/-- The Hopf image has squared norm `N(x)²`. -/
theorem normSq_hopf (x : RingQuaternion A) :
    r.eqv (normSq r (hopf r x)) (r.square (normSq r x)) :=
  have unit : r.eqv (normSq r (unitI r)) r.one :=
    Polynomial.prove r law (Polynomial.Variables.nil r) (Form.unitI.dot Form.unitI) .one rfl
  have conjugate : r.eqv (normSq r (conj r x)) (normSq r x) :=
    Polynomial.prove r law (valuation r x x) (Form.first.conj.dot Form.first.conj)
      (Form.first.dot Form.first) rfl
  law.trans (normSq_mul law (mul r x (unitI r)) (conj r x))
    (law.mul_congr (law.trans (normSq_mul law x (unitI r))
      (law.trans (law.mul_congr (law.refl (normSq r x)) unit) (law.mul_one (normSq r x))))
      conjugate)

/-- The Hopf image of `x i` is the Hopf image of `x`. -/
theorem hopf_mul_unitI (x : RingQuaternion A) :
    Equiv r (hopf r (mul r x (unitI r))) (hopf r x) :=
  let image := fun a : Form => (a.mul Form.unitI).mul a.conj
  let p := image (Form.first.mul Form.unitI)
  let q := image Form.first
  let v := valuation r x x
  And.intro (Polynomial.prove r law v p.w q.w rfl)
    (And.intro (Polynomial.prove r law v p.x q.x rfl)
      (And.intro (Polynomial.prove r law v p.y q.y rfl)
        (Polynomial.prove r law v p.z q.z rfl)))

/-- Hopf form of the ray kernel: `2 (⟨x, y⟩² + ⟨x, y i⟩²) = N(x) N(y) + ⟨x i x*, y i y*⟩`. -/
theorem two_mul_rayKernel (x y : RingQuaternion A) :
    r.eqv (r.mul r.two (rayKernel r x y))
      (r.add (r.mul (normSq r x) (normSq r y)) (dot r (hopf r x) (hopf r y))) :=
  let a := Form.first
  let b := Form.second
  let image := fun a : Form => (a.mul Form.unitI).mul a.conj
  Polynomial.prove r law (valuation r x y)
    (Expr.two.mul ((a.dot b).square.add (a.dot (b.mul Form.unitI)).square))
    (((a.dot a).mul (b.dot b)).add ((image a).dot (image b))) rfl

/-- The spinor of `x i` is `i` times the spinor of `x`. -/
theorem spinor_mul_unitI (x : RingQuaternion A) :
    And (Complex.Equiv r (spinor r (mul r x (unitI r))).up
        (Complex.mul r ⟨r.zero, r.one⟩ (spinor r x).up))
      (Complex.Equiv r (spinor r (mul r x (unitI r))).down
        (Complex.mul r ⟨r.zero, r.one⟩ (spinor r x).down)) :=
  let a := exprSpinor (Form.first.mul Form.unitI)
  let s := exprSpinor Form.first
  let v := valuation r x x
  let up := exprMul ⟨.zero, .one⟩ s.up
  let down := exprMul ⟨.zero, .one⟩ s.down
  And.intro (And.intro (Polynomial.prove r law v a.up.re up.re rfl)
      (Polynomial.prove r law v a.up.im up.im rfl))
    (And.intro (Polynomial.prove r law v a.down.re down.re rfl)
      (Polynomial.prove r law v a.down.im down.im rfl))

/-- The pairing of spinors is `⟨x, y⟩ - ⟨x, y i⟩ i`. -/
theorem pairing_spinor (x y : RingQuaternion A) :
    Complex.Equiv r (pairing r (spinor r x) (spinor r y))
      ⟨dot r x y, r.neg (dot r x (mul r y (unitI r)))⟩ :=
  let a := Form.first
  let b := Form.second
  let p := exprPairing (exprSpinor a) (exprSpinor b)
  let v := valuation r x y
  And.intro (Polynomial.prove r law v p.re (a.dot b) rfl)
    (Polynomial.prove r law v p.im (a.dot (b.mul Form.unitI)).neg rfl)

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
  let P := exprProjection (exprSpinor Form.first)
  let Q := exprMatrixMul P P
  let n := Form.first.dot Form.first
  let v := valuation r x x
  And.intro
    (And.intro
      (And.intro (Polynomial.prove r law v (exprConj P.upUp).re P.upUp.re rfl)
        (Polynomial.prove r law v (exprConj P.upUp).im P.upUp.im rfl))
      (And.intro
        (And.intro (Polynomial.prove r law v (exprConj P.downUp).re P.upDown.re rfl)
          (Polynomial.prove r law v (exprConj P.downUp).im P.upDown.im rfl))
        (And.intro
          (And.intro (Polynomial.prove r law v (exprConj P.upDown).re P.downUp.re rfl)
            (Polynomial.prove r law v (exprConj P.upDown).im P.downUp.im rfl))
          (And.intro (Polynomial.prove r law v (exprConj P.downDown).re P.downDown.re rfl)
            (Polynomial.prove r law v (exprConj P.downDown).im P.downDown.im rfl)))))
    (And.intro
      (And.intro (Polynomial.prove r law v (exprAdd P.upUp P.downDown).re n rfl)
        (Polynomial.prove r law v (exprAdd P.upUp P.downDown).im .zero rfl))
      (And.intro
        (And.intro (Polynomial.prove r law v Q.upUp.re (exprScale n P.upUp).re rfl)
          (Polynomial.prove r law v Q.upUp.im (exprScale n P.upUp).im rfl))
        (And.intro
          (And.intro (Polynomial.prove r law v Q.upDown.re (exprScale n P.upDown).re rfl)
            (Polynomial.prove r law v Q.upDown.im (exprScale n P.upDown).im rfl))
          (And.intro
            (And.intro (Polynomial.prove r law v Q.downUp.re (exprScale n P.downUp).re rfl)
              (Polynomial.prove r law v Q.downUp.im (exprScale n P.downUp).im rfl))
            (And.intro (Polynomial.prove r law v Q.downDown.re (exprScale n P.downDown).re rfl)
              (Polynomial.prove r law v Q.downDown.im (exprScale n P.downDown).im rfl))))))

/-- Trace form of the ray kernel: the trace of the product of the unnormalized projections is
real and equals the ray kernel. -/
theorem trace_projection_mul (x y : RingQuaternion A) :
    Complex.Equiv r
      (ComplexMatrix.trace r (ComplexMatrix.mul r (projection r (spinor r x))
        (projection r (spinor r y))))
      ⟨rayKernel r x y, r.zero⟩ :=
  let a := Form.first
  let b := Form.second
  let Q := exprMatrixMul (exprProjection (exprSpinor a)) (exprProjection (exprSpinor b))
  let t := exprAdd Q.upUp Q.downDown
  let v := valuation r x y
  And.intro
    (Polynomial.prove r law v t.re
      ((a.dot b).square.add (a.dot (b.mul Form.unitI)).square) rfl)
    (Polynomial.prove r law v t.im .zero rfl)

end Omega.RingQuaternion
