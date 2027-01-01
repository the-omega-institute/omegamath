/-
Copyright (c) 2027 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Quaternion.OverRing

/-!
Omega original. AXIOM-Ω §11, Proposition on weakened associativity.

Cayley–Dickson doubling with the second component written on the left of the
new imaginary unit. Equalities use the coefficient relation in all eight
coordinates. The adjoint laws give polarized composition without cancelling
two, even over rings with torsion.
-/

noncomputable section
@[expose] public section

namespace Omega

-- Lean's optional mk.injEq uses propositional extensionality on the official backend.
-- All componentwise proofs below use the two projections directly.
set_option genInjectivity false in
structure Octonion (A : Type) where
  lo : RingQuaternion A
  hi : RingQuaternion A

namespace Octonion
open Polynomial

variable {A : Type} {rel : A → A → Prop} (r : CommRingOps A rel)

def Equiv (x y : Octonion A) : Prop :=
  And (RingQuaternion.Equiv r x.lo y.lo) (RingQuaternion.Equiv r x.hi y.hi)

def zero : Octonion A := ⟨RingQuaternion.scalar r r.zero, RingQuaternion.scalar r r.zero⟩
def one : Octonion A := ⟨RingQuaternion.one r, RingQuaternion.scalar r r.zero⟩

def add (x y : Octonion A) : Octonion A :=
  ⟨RingQuaternion.add r x.lo y.lo, RingQuaternion.add r x.hi y.hi⟩

def neg (x : Octonion A) : Octonion A := ⟨RingQuaternion.neg r x.lo, RingQuaternion.neg r x.hi⟩

def sub (x y : Octonion A) := add r x (neg r y)

def scale (s : A) (x : Octonion A) : Octonion A :=
  ⟨RingQuaternion.scale r s x.lo, RingQuaternion.scale r s x.hi⟩

def conj (x : Octonion A) : Octonion A := ⟨RingQuaternion.conj r x.lo, RingQuaternion.neg r x.hi⟩

def mul (x y : Octonion A) : Octonion A :=
  let m := RingQuaternion.mul r
  let c := RingQuaternion.conj r
  ⟨RingQuaternion.sub r (m x.lo y.lo) (m (c y.hi) x.hi),
   RingQuaternion.add r (m y.hi x.lo) (m x.hi (c y.lo))⟩

def dot (x y : Octonion A) := r.add (RingQuaternion.dot r x.lo y.lo) (RingQuaternion.dot r x.hi y.hi)
def normSq (x : Octonion A) := dot r x x
def trace (x : Octonion A) := r.mul r.two (dot r x (one r))
def IsUnit (x : Octonion A) := r.eqv (normSq r x) r.one

/-- Ternary transport with the parentheses fixed as in §11. -/
def heap (x y z : Octonion A) := mul r (mul r x (conj r y)) z

/-! ### Coordinate certificates and congruences -/

def variables (n : Nat) : Octonion Expr :=
  ⟨RingQuaternion.variables n, RingQuaternion.variables n.succ.succ.succ.succ⟩

def values (x : Octonion A) (tail : Variables A) :=
  RingQuaternion.values x.lo (RingQuaternion.values x.hi tail)

def evaluate (vars : Variables A) (x : Octonion Expr) : Octonion A :=
  ⟨RingQuaternion.evaluate r vars x.lo, RingQuaternion.evaluate r vars x.hi⟩

private def eight := Nat.zero.succ.succ.succ.succ.succ.succ.succ.succ
private def X := variables Nat.zero
private def Y := variables eight
private def Z := variables eight.succ.succ.succ.succ.succ.succ.succ.succ

variable {r} (law : r.Laws)
include law

theorem certify (vars : Variables A) (a b : Octonion Expr)
    (hlow : Eq (balance a.lo.w b.lo.w) (balance b.lo.w a.lo.w))
    (hlox : Eq (balance a.lo.x b.lo.x) (balance b.lo.x a.lo.x))
    (hloy : Eq (balance a.lo.y b.lo.y) (balance b.lo.y a.lo.y))
    (hloz : Eq (balance a.lo.z b.lo.z) (balance b.lo.z a.lo.z))
    (hhiw : Eq (balance a.hi.w b.hi.w) (balance b.hi.w a.hi.w))
    (hhix : Eq (balance a.hi.x b.hi.x) (balance b.hi.x a.hi.x))
    (hhiy : Eq (balance a.hi.y b.hi.y) (balance b.hi.y a.hi.y))
    (hhiz : Eq (balance a.hi.z b.hi.z) (balance b.hi.z a.hi.z)) :
    Equiv r (evaluate r vars a) (evaluate r vars b) :=
  ⟨RingQuaternion.certify law vars a.lo b.lo hlow hlox hloy hloz,
   RingQuaternion.certify law vars a.hi b.hi hhiw hhix hhiy hhiz⟩

theorem refl (x : Octonion A) : Equiv r x x :=
  ⟨RingQuaternion.refl law _, RingQuaternion.refl law _⟩

theorem symm {x y : Octonion A} (h : Equiv r x y) : Equiv r y x :=
  ⟨RingQuaternion.symm law h.left, RingQuaternion.symm law h.right⟩

theorem trans {x y z : Octonion A} (h : Equiv r x y) (k : Equiv r y z) : Equiv r x z :=
  ⟨RingQuaternion.trans law h.left k.left, RingQuaternion.trans law h.right k.right⟩

theorem add_congr {x y u v : Octonion A} (h : Equiv r x y) (k : Equiv r u v) :
    Equiv r (add r x u) (add r y v) :=
  ⟨RingQuaternion.add_congr law h.left k.left, RingQuaternion.add_congr law h.right k.right⟩

theorem scale_congr {s t : A} {x y : Octonion A} (h : r.eqv s t) (k : Equiv r x y) :
    Equiv r (scale r s x) (scale r t y) :=
  ⟨RingQuaternion.scale_congr law h k.left, RingQuaternion.scale_congr law h k.right⟩

private theorem qneg {x y : RingQuaternion A} (h : RingQuaternion.Equiv r x y) :
    RingQuaternion.Equiv r (RingQuaternion.neg r x) (RingQuaternion.neg r y) :=
  ⟨law.neg_congr h.left, law.neg_congr h.right.left,
   law.neg_congr h.right.right.left, law.neg_congr h.right.right.right⟩

private theorem qconj {x y : RingQuaternion A} (h : RingQuaternion.Equiv r x y) :
    RingQuaternion.Equiv r (RingQuaternion.conj r x) (RingQuaternion.conj r y) :=
  ⟨h.left, (qneg law h).right⟩

theorem neg_congr {x y : Octonion A} (h : Equiv r x y) : Equiv r (neg r x) (neg r y) :=
  ⟨qneg law h.left, qneg law h.right⟩

theorem conj_congr {x y : Octonion A} (h : Equiv r x y) : Equiv r (conj r x) (conj r y) :=
  ⟨qconj law h.left, qneg law h.right⟩

theorem mul_congr {x y u v : Octonion A} (h : Equiv r x y) (k : Equiv r u v) :
    Equiv r (mul r x u) (mul r y v) :=
  ⟨RingQuaternion.add_congr law (RingQuaternion.mul_congr law h.left k.left)
     (qneg law (RingQuaternion.mul_congr law (qconj law k.right) h.right)),
   RingQuaternion.add_congr law (RingQuaternion.mul_congr law k.right h.left)
     (RingQuaternion.mul_congr law h.right (qconj law k.left))⟩

theorem dot_congr {x y u v : Octonion A} (h : Equiv r x y) (k : Equiv r u v) :
    r.eqv (dot r x u) (dot r y v) :=
  law.add_congr (RingQuaternion.dot_congr law h.left k.left)
    (RingQuaternion.dot_congr law h.right k.right)

theorem normSq_congr {x y : Octonion A} (h : Equiv r x y) : r.eqv (normSq r x) (normSq r y) :=
  dot_congr law h h

theorem add_cancel_left {x y z : Octonion A} (h : Equiv r (add r x y) (add r x z)) :
    Equiv r y z :=
  ⟨⟨law.add_left_cancel h.left.left, law.add_left_cancel h.left.right.left,
    law.add_left_cancel h.left.right.right.left, law.add_left_cancel h.left.right.right.right⟩,
   ⟨law.add_left_cancel h.right.left, law.add_left_cancel h.right.right.left,
    law.add_left_cancel h.right.right.right.left, law.add_left_cancel h.right.right.right.right⟩⟩

/-! ### Linearity, conjugation and the quadratic equation -/

theorem add_comm (x y : Octonion A) :
    Equiv r (add r x y) (add r y x) :=
  let e := exprRing
  certify law (values x (values y (Variables.nil r)))
    (add e X Y) (add e Y X)
    rfl rfl rfl rfl rfl rfl rfl rfl

theorem add_assoc (x y z : Octonion A) :
    Equiv r (add r (add r x y) z) (add r x (add r y z)) :=
  let e := exprRing
  certify law (values x (values y (values z (Variables.nil r))))
    (add e (add e X Y) Z) (add e X (add e Y Z))
    rfl rfl rfl rfl rfl rfl rfl rfl

theorem add_zero (x : Octonion A) :
    Equiv r (add r x (zero r)) x :=
  let e := exprRing
  certify law (values x (Variables.nil r))
    (add e X (zero e)) X
    rfl rfl rfl rfl rfl rfl rfl rfl

theorem add_neg (x : Octonion A) :
    Equiv r (add r x (neg r x)) (zero r) :=
  let e := exprRing
  certify law (values x (Variables.nil r))
    (add e X (neg e X)) (zero e)
    rfl rfl rfl rfl rfl rfl rfl rfl

theorem sub_add_cancel (x y : Octonion A) :
    Equiv r (add r (sub r x y) y) x :=
  let e := exprRing
  certify law (values x (values y (Variables.nil r)))
    (add e (sub e X Y) Y) X
    rfl rfl rfl rfl rfl rfl rfl rfl

theorem neg_neg (x : Octonion A) :
    Equiv r (neg r (neg r x)) x :=
  let e := exprRing
  certify law (values x (Variables.nil r))
    (neg e (neg e X)) X
    rfl rfl rfl rfl rfl rfl rfl rfl

theorem neg_eq (x : Octonion A) :
    Equiv r (neg r x) (scale r (r.neg r.one) x) :=
  let e := exprRing
  certify law (values x (Variables.nil r))
    (neg e X) (scale e (e.neg e.one) X)
    rfl rfl rfl rfl rfl rfl rfl rfl

theorem one_scale (x : Octonion A) :
    Equiv r (scale r r.one x) x :=
  let e := exprRing
  certify law (values x (Variables.nil r))
    (scale e e.one X) X
    rfl rfl rfl rfl rfl rfl rfl rfl

theorem one_mul (x : Octonion A) :
    Equiv r (mul r (one r) x) x :=
  let e := exprRing
  certify law (values x (Variables.nil r))
    (mul e (one e) X) X
    rfl rfl rfl rfl rfl rfl rfl rfl

theorem mul_one (x : Octonion A) :
    Equiv r (mul r x (one r)) x :=
  let e := exprRing
  certify law (values x (Variables.nil r))
    (mul e X (one e)) X
    rfl rfl rfl rfl rfl rfl rfl rfl

theorem mul_add (x y z : Octonion A) :
    Equiv r (mul r x (add r y z)) (add r (mul r x y) (mul r x z)) :=
  let e := exprRing
  certify law (values x (values y (values z (Variables.nil r))))
    (mul e X (add e Y Z)) (add e (mul e X Y) (mul e X Z))
    rfl rfl rfl rfl rfl rfl rfl rfl

theorem add_mul (x y z : Octonion A) :
    Equiv r (mul r (add r x y) z) (add r (mul r x z) (mul r y z)) :=
  let e := exprRing
  certify law (values x (values y (values z (Variables.nil r))))
    (mul e (add e X Y) Z) (add e (mul e X Z) (mul e Y Z))
    rfl rfl rfl rfl rfl rfl rfl rfl

theorem scale_mul (s : A) (x y : Octonion A) :
    Equiv r (mul r (scale r s x) y) (scale r s (mul r x y)) :=
  let e := exprRing
  let X := variables Nat.zero.succ
  let Y := variables eight.succ
  certify law (Variables.cons s (values x (values y (Variables.nil r))))
    (mul e (scale e e0 X) Y) (scale e e0 (mul e X Y))
    rfl rfl rfl rfl rfl rfl rfl rfl

theorem mul_scale (s : A) (x y : Octonion A) :
    Equiv r (mul r x (scale r s y)) (scale r s (mul r x y)) :=
  let e := exprRing
  let X := variables Nat.zero.succ
  let Y := variables eight.succ
  certify law (Variables.cons s (values x (values y (Variables.nil r))))
    (mul e X (scale e e0 Y)) (scale e e0 (mul e X Y))
    rfl rfl rfl rfl rfl rfl rfl rfl

theorem conj_conj (x : Octonion A) :
    Equiv r (conj r (conj r x)) x :=
  let e := exprRing
  certify law (values x (Variables.nil r))
    (conj e (conj e X)) X
    rfl rfl rfl rfl rfl rfl rfl rfl

theorem conj_add (x y : Octonion A) :
    Equiv r (conj r (add r x y)) (add r (conj r x) (conj r y)) :=
  let e := exprRing
  certify law (values x (values y (Variables.nil r)))
    (conj e (add e X Y)) (add e (conj e X) (conj e Y))
    rfl rfl rfl rfl rfl rfl rfl rfl

theorem conj_scale (s : A) (x : Octonion A) :
    Equiv r (conj r (scale r s x)) (scale r s (conj r x)) :=
  let e := exprRing
  let X := variables Nat.zero.succ
  certify law (Variables.cons s (values x (Variables.nil r)))
    (conj e (scale e e0 X)) (scale e e0 (conj e X))
    rfl rfl rfl rfl rfl rfl rfl rfl

theorem conj_mul (x y : Octonion A) :
    Equiv r (conj r (mul r x y)) (mul r (conj r y) (conj r x)) :=
  let e := exprRing
  certify law (values x (values y (Variables.nil r)))
    (conj e (mul e X Y)) (mul e (conj e Y) (conj e X))
    rfl rfl rfl rfl rfl rfl rfl rfl

theorem conj_eq (x : Octonion A) :
    Equiv r (conj r x) (sub r (scale r (trace r x) (one r)) x) :=
  let e := exprRing
  certify law (values x (Variables.nil r))
    (conj e X) (sub e (scale e (trace e X) (one e)) X)
    rfl rfl rfl rfl rfl rfl rfl rfl

theorem square_eq (x : Octonion A) :
    Equiv r (mul r x x) (sub r (scale r (trace r x) x) (scale r (normSq r x) (one r))) :=
  let e := exprRing
  certify law (values x (Variables.nil r))
    (mul e X X) (sub e (scale e (trace e X) X) (scale e (normSq e X) (one e)))
    rfl rfl rfl rfl rfl rfl rfl rfl

/-- The scalar correction to the anticommutator is −2⟨x,y⟩. -/
theorem reverse_mul (x y : Octonion A) :
    Equiv r (mul r y x)
      (sub r (sub r (add r (scale r (trace r y) x) (scale r (trace r x) y))
        (scale r (r.mul r.two (dot r x y)) (one r))) (mul r x y)) :=
  let e := exprRing
  certify law (values x (values y (Variables.nil r)))
    (mul e Y X) (sub e (sub e (add e (scale e (trace e Y) X) (scale e (trace e X) Y))
      (scale e (e.mul e.two (dot e X Y)) (one e))) (mul e X Y))
    rfl rfl rfl rfl rfl rfl rfl rfl

theorem trace_pair (x y : Octonion A) :
    Equiv r (add r (mul r x (conj r y)) (mul r y (conj r x))) (scale r (r.mul r.two (dot r x y)) (one r)) :=
  let e := exprRing
  certify law (values x (values y (Variables.nil r)))
    (add e (mul e X (conj e Y)) (mul e Y (conj e X))) (scale e (e.mul e.two (dot e X Y)) (one e))
    rfl rfl rfl rfl rfl rfl rfl rfl

theorem mul_conj_self (x : Octonion A) :
    Equiv r (mul r x (conj r x)) (scale r (normSq r x) (one r)) :=
  let e := exprRing
  certify law (values x (Variables.nil r))
    (mul e X (conj e X)) (scale e (normSq e X) (one e))
    rfl rfl rfl rfl rfl rfl rfl rfl

theorem conj_mul_self (x : Octonion A) :
    Equiv r (mul r (conj r x) x) (scale r (normSq r x) (one r)) :=
  let e := exprRing
  certify law (values x (Variables.nil r))
    (mul e (conj e X) X) (scale e (normSq e X) (one e))
    rfl rfl rfl rfl rfl rfl rfl rfl

theorem dot_comm (x y : Octonion A) :
    r.eqv (dot r x y) (dot r y x) :=
  let e := exprRing
  prove r law (values x (values y (Variables.nil r)))
    (dot e X Y) (dot e Y X)
    rfl

theorem normSq_conj (x : Octonion A) :
    r.eqv (normSq r (conj r x)) (normSq r x) :=
  let e := exprRing
  prove r law (values x (Variables.nil r))
    (normSq e (conj e X)) (normSq e X)
    rfl

theorem normSq_scale (s : A) (x : Octonion A) :
    r.eqv (normSq r (scale r s x)) (r.mul (r.square s) (normSq r x)) :=
  let e := exprRing
  let X := variables Nat.zero.succ
  prove r law (Variables.cons s (values x (Variables.nil r)))
    (normSq e (scale e e0 X)) (e.mul (e.square e0) (normSq e X))
    rfl

/-! ### Alternativity and inverse laws -/

theorem left_alternative (x y : Octonion A) :
    Equiv r (mul r (mul r x x) y) (mul r x (mul r x y)) :=
  let e := exprRing
  certify law (values x (values y (Variables.nil r)))
    (mul e (mul e X X) Y) (mul e X (mul e X Y))
    rfl rfl rfl rfl rfl rfl rfl rfl

theorem right_alternative (y x : Octonion A) :
    Equiv r (mul r (mul r y x) x) (mul r y (mul r x x)) :=
  let e := exprRing
  certify law (values x (values y (Variables.nil r)))
    (mul e (mul e Y X) X) (mul e Y (mul e X X))
    rfl rfl rfl rfl rfl rfl rfl rfl

theorem flexible (x y : Octonion A) :
    Equiv r (mul r (mul r x y) x) (mul r x (mul r y x)) :=
  let e := exprRing
  certify law (values x (values y (Variables.nil r)))
    (mul e (mul e X Y) X) (mul e X (mul e Y X))
    rfl rfl rfl rfl rfl rfl rfl rfl

theorem mul_conj_mul (x y : Octonion A) :
    Equiv r (mul r (mul r x (conj r y)) y) (scale r (normSq r y) x) :=
  let e := exprRing
  certify law (values x (values y (Variables.nil r)))
    (mul e (mul e X (conj e Y)) Y) (scale e (normSq e Y) X)
    rfl rfl rfl rfl rfl rfl rfl rfl

theorem mul_conj_left (x y : Octonion A) :
    Equiv r (mul r x (mul r (conj r x) y)) (scale r (normSq r x) y) :=
  let e := exprRing
  certify law (values x (values y (Variables.nil r)))
    (mul e X (mul e (conj e X) Y)) (scale e (normSq e X) Y)
    rfl rfl rfl rfl rfl rfl rfl rfl

theorem conj_mul_left (x y : Octonion A) :
    Equiv r (mul r (conj r x) (mul r x y)) (scale r (normSq r x) y) :=
  trans law (mul_congr law (refl law _) (mul_congr law (symm law (conj_conj law x)) (refl law y)))
    (trans law (mul_conj_left law (conj r x) y)
      (scale_congr law (normSq_conj law x) (refl law y)))

theorem mul_conj_right (x y : Octonion A) :
    Equiv r (mul r (mul r x y) (conj r y)) (scale r (normSq r y) x) :=
  trans law (mul_congr law (mul_congr law (refl law x) (symm law (conj_conj law y))) (refl law _))
    (trans law (mul_conj_mul law x (conj r y))
      (scale_congr law (normSq_conj law y) (refl law x)))

/-! ### Adjoint operators -/

theorem dot_mul_left (x y z : Octonion A) :
    r.eqv (dot r (mul r x y) z) (dot r y (mul r (conj r x) z)) :=
  let e := exprRing
  prove r law (values x (values y (values z (Variables.nil r))))
    (dot e (mul e X Y) Z) (dot e Y (mul e (conj e X) Z))
    rfl

theorem dot_mul_right (x y z : Octonion A) :
    r.eqv (dot r (mul r x y) z) (dot r x (mul r z (conj r y))) :=
  let e := exprRing
  prove r law (values x (values y (values z (Variables.nil r))))
    (dot e (mul e X Y) Z) (dot e X (mul e Z (conj e Y)))
    rfl

theorem dot_scale (s : A) (x y : Octonion A) :
    r.eqv (dot r x (scale r s y)) (r.mul s (dot r x y)) :=
  let e := exprRing
  let X := variables Nat.zero.succ
  let Y := variables eight.succ
  prove r law (Variables.cons s (values x (values y (Variables.nil r))))
    (dot e X (scale e e0 Y)) (e.mul e0 (dot e X Y))
    rfl

/-- Right translations are similarities, including in characteristic two. -/
theorem dot_right (x y z : Octonion A) :
    r.eqv (dot r (mul r x z) (mul r y z)) (r.mul (dot r x y) (normSq r z)) :=
  law.trans (dot_mul_right law x z (mul r y z))
    (law.trans (dot_congr law (refl law x) (mul_conj_right law y z))
      (law.trans (dot_scale law _ x y) (law.mul_comm _ _)))

theorem dot_left (x y z : Octonion A) :
    r.eqv (dot r (mul r z x) (mul r z y)) (r.mul (normSq r z) (dot r x y)) :=
  law.trans (dot_mul_left law z x (mul r z y))
    (law.trans (dot_congr law (refl law x) (conj_mul_left law z y))
      (dot_scale law _ x y))

/-- Degen–Graves eight-square identity. -/
theorem normSq_mul (x y : Octonion A) :
    r.eqv (normSq r (mul r x y)) (r.mul (normSq r x) (normSq r y)) :=
  dot_right law x x y

theorem dot_right_unit (x y z : Octonion A) (hz : IsUnit r z) :
    r.eqv (dot r (mul r x z) (mul r y z)) (dot r x y) :=
  law.trans (dot_right law x y z) (law.trans (law.mul_congr (law.refl _) hz) (law.mul_one _))

theorem dot_left_unit (x y z : Octonion A) (hz : IsUnit r z) :
    r.eqv (dot r (mul r z x) (mul r z y)) (dot r x y) :=
  law.trans (dot_left law x y z) (law.trans (law.mul_congr hz (law.refl _)) (law.one_mul _))

theorem mul_conj_left_unit (x y : Octonion A) (hx : IsUnit r x) :
    Equiv r (mul r x (mul r (conj r x) y)) y :=
  trans law (mul_conj_left law x y)
    (trans law (scale_congr law hx (refl law y)) (one_scale law y))

end Omega.Octonion
