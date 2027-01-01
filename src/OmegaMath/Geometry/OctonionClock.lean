/-
Copyright (c) 2027 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Octonion.CayleyDickson
public import OmegaMath.Algebra.Quaternion.HopfKernel

/-!
Omega original. AXIOM-Ω §11, Proposition moufang (i) and the clock in (iii).

The two bracketings of i, j and the doubling unit give opposite signs on
the eighth axis. Left multiplication by i acts on the low quaternion on
the left and on the high quaternion on the right. This reverses the order
of the last pair of coordinates in the complex chart.
-/

noncomputable section
@[expose] public section

namespace Omega.Octonion
open Polynomial
open RingQuaternion (Complex)

variable {A : Type} {rel : A → A → Prop} (r : CommRingOps A rel)

def e₀ : Octonion A := one r
def e₁ : Octonion A := ⟨RingQuaternion.unitI r, (zero r).hi⟩
def e₂ : Octonion A := ⟨⟨r.zero, r.zero, r.one, r.zero⟩, (zero r).hi⟩
def e₃ : Octonion A := ⟨⟨r.zero, r.zero, r.zero, r.one⟩, (zero r).hi⟩
def e₄ : Octonion A := ⟨(zero r).lo, (e₀ r).lo⟩
def e₅ : Octonion A := ⟨(zero r).lo, (e₁ r).lo⟩
def e₆ : Octonion A := ⟨(zero r).lo, (e₂ r).lo⟩
def e₇ : Octonion A := ⟨(zero r).lo, (e₃ r).lo⟩

variable {r} (law : r.Laws)
include law

theorem unit_e₀ : IsUnit r (e₀ r) :=
  prove r law (.nil r) (normSq exprRing (e₀ exprRing)) .one rfl

theorem unit_e₁ : IsUnit r (e₁ r) :=
  prove r law (.nil r) (normSq exprRing (e₁ exprRing)) .one rfl

theorem unit_e₂ : IsUnit r (e₂ r) :=
  prove r law (.nil r) (normSq exprRing (e₂ exprRing)) .one rfl

theorem unit_e₃ : IsUnit r (e₃ r) :=
  prove r law (.nil r) (normSq exprRing (e₃ exprRing)) .one rfl

theorem unit_e₄ : IsUnit r (e₄ r) :=
  prove r law (.nil r) (normSq exprRing (e₄ exprRing)) .one rfl

theorem unit_e₅ : IsUnit r (e₅ r) :=
  prove r law (.nil r) (normSq exprRing (e₅ exprRing)) .one rfl

theorem unit_e₆ : IsUnit r (e₆ r) :=
  prove r law (.nil r) (normSq exprRing (e₆ exprRing)) .one rfl

theorem unit_e₇ : IsUnit r (e₇ r) :=
  prove r law (.nil r) (normSq exprRing (e₇ exprRing)) .one rfl

/-- The left bracketing has last coordinate 1. -/
theorem basis_left : Equiv r (mul r (mul r (e₁ r) (e₂ r)) (e₄ r)) (e₇ r) :=
  let e := exprRing
  certify law (.nil r) (mul e (mul e (e₁ e) (e₂ e)) (e₄ e)) (e₇ e)
    rfl rfl rfl rfl rfl rfl rfl rfl

/-- The right bracketing has last coordinate -1. -/
theorem basis_right : Equiv r (mul r (e₁ r) (mul r (e₂ r) (e₄ r))) (neg r (e₇ r)) :=
  let e := exprRing
  certify law (.nil r) (mul e (e₁ e) (mul e (e₂ e) (e₄ e))) (neg e (e₇ e))
    rfl rfl rfl rfl rfl rfl rfl rfl

theorem basis_opposite :
    Equiv r (mul r (mul r (e₁ r) (e₂ r)) (e₄ r)) (neg r (mul r (e₁ r) (mul r (e₂ r) (e₄ r)))) :=
  trans law (basis_left law) (symm law (trans law (neg_congr law (basis_right law))
    (neg_neg law (e₇ r))))

/-- The two products agree exactly when 2 vanishes. -/
theorem basis_assoc_iff :
    Iff (Equiv r (mul r (mul r (e₁ r) (e₂ r)) (e₄ r)) (mul r (e₁ r) (mul r (e₂ r) (e₄ r))))
      (r.eqv r.two r.zero) :=
  Iff.intro
    (fun h =>
      have sign := (trans law (symm law (basis_left law))
        (trans law h (basis_right law))).right.right.right.right
      law.trans (law.add_congr (law.refl r.one) sign) (law.add_neg r.one))
    (fun h =>
      have z := law.symm law.neg_zero
      have sign : Equiv r (e₇ r) (neg r (e₇ r)) :=
        ⟨⟨z, z, z, z⟩, ⟨z, z, z, law.eq_neg_of_add_eq_zero h⟩⟩
      trans law (basis_left law) (trans law sign (symm law (basis_right law))))

theorem not_associative (h₂ : Not (r.eqv r.two r.zero)) :
    Not (Equiv r (mul r (mul r (e₁ r) (e₂ r)) (e₄ r)) (mul r (e₁ r) (mul r (e₂ r) (e₄ r)))) :=
  fun h => h₂ ((basis_assoc_iff law).mp h)

/-- Fixing the middle input at one recovers multiplication. -/
theorem heap_one (x y : Octonion A) : Equiv r (heap r x (one r) y) (mul r x y) :=
  let e := exprRing
  have h : Equiv r (conj r (one r)) (one r) :=
    certify law (.nil r) (conj e (one e)) (one e) rfl rfl rfl rfl rfl rfl rfl rfl
  mul_congr law (trans law (mul_congr law (refl law x) h) (mul_one law x)) (refl law y)

/-- A failure of (Ω1)(iii) with all five arguments on the unit sphere. -/
theorem not_para_associative (h₂ : Not (r.eqv r.two r.zero)) :
    Not (Equiv r (heap r (heap r (e₁ r) (one r) (e₂ r)) (one r) (e₄ r))
      (heap r (e₁ r) (one r) (heap r (e₂ r) (one r) (e₄ r)))) :=
  have l := trans law (heap_one law (heap r (e₁ r) (one r) (e₂ r)) (e₄ r))
    (mul_congr law (heap_one law (e₁ r) (e₂ r)) (refl law (e₄ r)))
  have p := trans law (heap_one law (e₁ r) (heap r (e₂ r) (one r) (e₄ r)))
    (mul_congr law (refl law (e₁ r)) (heap_one law (e₂ r) (e₄ r)))
  fun h => not_associative law h₂ (trans law (symm law l) (trans law h p))

/-! ### Imaginary unit clocks -/

/-- Left multiplication by any imaginary unit is a complex structure. -/
theorem clock_twice (u x : Octonion A) (pure : r.eqv (dot r u (one r)) r.zero)
    (unit : IsUnit r u) : Equiv r (mul r u (mul r u x)) (neg r x) :=
  let e := exprRing
  have t : r.eqv (trace r u) r.zero :=
    law.trans (law.mul_congr (law.refl r.two) pure) (law.mul_zero r.two)
  have sq : Equiv r (mul r u u) (neg r (one r)) :=
    trans law (square_eq law u)
      (trans law (add_congr law (scale_congr law t (refl law u))
        (neg_congr law (scale_congr law unit (refl law (one r)))))
        (certify law (values u (.nil r))
          (sub e (scale e .zero (variables Nat.zero)) (scale e .one (one e))) (neg e (one e))
          rfl rfl rfl rfl rfl rfl rfl rfl))
  trans law (symm law (left_alternative law u x))
    (trans law (mul_congr law (trans law sq (neg_eq law (one r))) (refl law x))
      (trans law (scale_mul law (r.neg r.one) (one r) x)
        (trans law (scale_congr law (law.refl _) (one_mul law x)) (symm law (neg_eq law x)))))

theorem e₁_twice (x : Octonion A) : Equiv r (mul r (e₁ r) (mul r (e₁ r) x)) (neg r x) :=
  clock_twice law (e₁ r) x
    (prove r law (.nil r) (dot exprRing (e₁ exprRing) (one exprRing)) .zero rfl) (unit_e₁ law)

omit law

/-- A complex line and three complex coordinates perpendicular to it. -/
abbrev ComplexSplit (A : Type) :=
  Prod (Complex A) (Prod (Complex A) (Prod (Complex A) (Complex A)))

/-- The oriented pairs are (0,1), (2,3), (4,5) and (7,6). -/
def toComplex (x : Octonion A) : ComplexSplit A :=
  ⟨⟨x.lo.w, x.lo.x⟩, ⟨x.lo.y, x.lo.z⟩, ⟨x.hi.w, x.hi.x⟩, ⟨x.hi.z, x.hi.y⟩⟩

def fromComplex (z : ComplexSplit A) : Octonion A :=
  ⟨⟨z.fst.re, z.fst.im, z.snd.fst.re, z.snd.fst.im⟩,
    ⟨z.snd.snd.fst.re, z.snd.snd.fst.im, z.snd.snd.snd.im, z.snd.snd.snd.re⟩⟩

theorem fromComplex_toComplex (x : Octonion A) : Eq (fromComplex (toComplex x)) x := rfl

theorem toComplex_fromComplex (z : ComplexSplit A) : Eq (toComplex (fromComplex z)) z := rfl

variable (r)

def ComplexSplit.Equiv (z w : ComplexSplit A) : Prop :=
  And (Complex.Equiv r z.fst w.fst) (And (Complex.Equiv r z.snd.fst w.snd.fst)
    (And (Complex.Equiv r z.snd.snd.fst w.snd.snd.fst)
      (Complex.Equiv r z.snd.snd.snd w.snd.snd.snd)))

def ComplexSplit.scale (a : Complex A) (z : ComplexSplit A) : ComplexSplit A :=
  let f := Complex.mul r a
  ⟨f z.fst, f z.snd.fst, f z.snd.snd.fst, f z.snd.snd.snd⟩

def ComplexSplit.normSq (z : ComplexSplit A) : A :=
  let n := Complex.normSq r
  r.add (r.add (n z.fst) (n z.snd.fst)) (r.add (n z.snd.snd.fst) (n z.snd.snd.snd))

/-- Embed the complex scalar s + ti along the chosen clock. -/
def clockScalar (a : Complex A) : Octonion A :=
  ⟨⟨a.re, a.im, r.zero, r.zero⟩, (zero r).hi⟩

theorem toComplex_equiv (x y : Octonion A) :
    Iff (Equiv r x y) (ComplexSplit.Equiv r (toComplex x) (toComplex y)) :=
  Iff.intro
    (fun h => ⟨⟨h.left.left, h.left.right.left⟩, h.left.right.right,
      ⟨h.right.left, h.right.right.left⟩, ⟨h.right.right.right.right, h.right.right.right.left⟩⟩)
    (fun h => ⟨⟨h.left.left, h.left.right, h.right.left⟩,
      ⟨h.right.right.left.left, h.right.right.left.right,
        h.right.right.right.right, h.right.right.right.left⟩⟩)

theorem toComplex_add (x y : Octonion A) :
    Eq (toComplex (add r x y))
      (let a := toComplex x
       let b := toComplex y
       let f := Complex.add r
       ⟨f a.fst b.fst, f a.snd.fst b.snd.fst, f a.snd.snd.fst b.snd.snd.fst,
        f a.snd.snd.snd b.snd.snd.snd⟩) := rfl

variable {r}
include law

/-- The norm is the sum of the four squared complex moduli. -/
theorem normSq_toComplex (x : Octonion A) :
    r.eqv (ComplexSplit.normSq r (toComplex x)) (normSq r x) :=
  law.add_congr (law.refl _) (law.add_congr (law.refl _) (law.add_comm _ _))

/-- Left multiplication by a clock scalar is complex scaling on all four coordinates. -/
theorem toComplex_clockScalar (a : Complex A) (x : Octonion A) :
    ComplexSplit.Equiv r (toComplex (mul r (clockScalar r a) x))
      (ComplexSplit.scale r a (toComplex x)) :=
  let e := exprRing
  let w := variables Nat.zero
  let c : Complex Expr := ⟨.var Nat.zero.succ.succ.succ.succ.succ.succ.succ.succ,
    .var Nat.zero.succ.succ.succ.succ.succ.succ.succ.succ.succ⟩
  (toComplex_equiv r (mul r (clockScalar r a) x)
    (fromComplex (ComplexSplit.scale r a (toComplex x)))).mp
      (certify law (values x (.cons a.re (.cons a.im (.nil r)))) (mul e (clockScalar e c) w)
        (fromComplex (ComplexSplit.scale e c (toComplex w))) rfl rfl rfl rfl rfl rfl rfl rfl)

theorem toComplex_e₁ (x : Octonion A) :
    ComplexSplit.Equiv r (toComplex (mul r (e₁ r) x))
      (ComplexSplit.scale r ⟨r.zero, r.one⟩ (toComplex x)) :=
  toComplex_clockScalar law ⟨r.zero, r.one⟩ x

end Omega.Octonion
