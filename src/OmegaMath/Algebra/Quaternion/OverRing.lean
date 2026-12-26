/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.QuadraticExt.Polynomial

/-!
Omega original.

Hamilton quaternions over a commutative ring with a congruence, together with coordinatewise
polynomial certificates.
-/

noncomputable section

@[expose] public section

namespace Omega

/-- A quaternion with coordinates in an arbitrary type. -/
structure RingQuaternion (A : Type) where
  w : A
  x : A
  y : A
  z : A

namespace RingQuaternion

variable {A : Type} {rel : A → A → Prop} (r : CommRingOps A rel)

/-- Coordinatewise congruence. -/
def Equiv (a b : RingQuaternion A) : Prop :=
  And (r.eqv a.w b.w) (And (r.eqv a.x b.x) (And (r.eqv a.y b.y) (r.eqv a.z b.z)))

def add (a b : RingQuaternion A) : RingQuaternion A :=
  ⟨r.add a.w b.w, r.add a.x b.x, r.add a.y b.y, r.add a.z b.z⟩

def scale (k : A) (a : RingQuaternion A) : RingQuaternion A :=
  ⟨r.mul k a.w, r.mul k a.x, r.mul k a.y, r.mul k a.z⟩

/-- The combination `k a - l b`. -/
def combine (k : A) (a : RingQuaternion A) (l : A) (b : RingQuaternion A) : RingQuaternion A :=
  ⟨r.sub (r.mul k a.w) (r.mul l b.w), r.sub (r.mul k a.x) (r.mul l b.x),
    r.sub (r.mul k a.y) (r.mul l b.y), r.sub (r.mul k a.z) (r.mul l b.z)⟩

def conj (a : RingQuaternion A) : RingQuaternion A := ⟨a.w, r.neg a.x, r.neg a.y, r.neg a.z⟩

def mul (a b : RingQuaternion A) : RingQuaternion A :=
  ⟨r.sub (r.sub (r.mul a.w b.w) (r.mul a.x b.x)) (r.add (r.mul a.y b.y) (r.mul a.z b.z)),
    r.add (r.add (r.mul a.w b.x) (r.mul a.x b.w)) (r.sub (r.mul a.y b.z) (r.mul a.z b.y)),
    r.add (r.add (r.mul a.w b.y) (r.mul a.y b.w)) (r.sub (r.mul a.z b.x) (r.mul a.x b.z)),
    r.add (r.add (r.mul a.w b.z) (r.mul a.z b.w)) (r.sub (r.mul a.x b.y) (r.mul a.y b.x))⟩

def dot (a b : RingQuaternion A) : A :=
  r.add (r.add (r.mul a.w b.w) (r.mul a.x b.x)) (r.add (r.mul a.y b.y) (r.mul a.z b.z))

def normSq (a : RingQuaternion A) : A := dot r a a

/-- The quaternion unit `i`. -/
def unitI : RingQuaternion A := ⟨r.zero, r.one, r.zero, r.zero⟩

/-- Coordinates given by polynomial expressions. -/
abbrev Form := RingQuaternion Polynomial.Expr

namespace Form

def conj (a : Form) : Form := ⟨a.w, a.x.neg, a.y.neg, a.z.neg⟩

def combine (k : Polynomial.Expr) (a : Form) (l : Polynomial.Expr) (b : Form) : Form :=
  ⟨(k.mul a.w).sub (l.mul b.w), (k.mul a.x).sub (l.mul b.x),
    (k.mul a.y).sub (l.mul b.y), (k.mul a.z).sub (l.mul b.z)⟩

def mul (a b : Form) : Form :=
  ⟨((a.w.mul b.w).sub (a.x.mul b.x)).sub ((a.y.mul b.y).add (a.z.mul b.z)),
    ((a.w.mul b.x).add (a.x.mul b.w)).add ((a.y.mul b.z).sub (a.z.mul b.y)),
    ((a.w.mul b.y).add (a.y.mul b.w)).add ((a.z.mul b.x).sub (a.x.mul b.z)),
    ((a.w.mul b.z).add (a.z.mul b.w)).add ((a.x.mul b.y).sub (a.y.mul b.x))⟩

def dot (a b : Form) : Polynomial.Expr :=
  ((a.w.mul b.w).add (a.x.mul b.x)).add ((a.y.mul b.y).add (a.z.mul b.z))

def unitI : Form := ⟨.zero, .one, .zero, .zero⟩

/-- The first four variables. -/
def first : Form := ⟨Polynomial.e0, Polynomial.e1, Polynomial.e2, Polynomial.e3⟩

/-- The next four variables. -/
def second : Form := ⟨Polynomial.e4, Polynomial.e5, Polynomial.e6, Polynomial.e7⟩

end Form

/-- The valuation listing the coordinates of two quaternions. -/
def valuation (a b : RingQuaternion A) : Polynomial.Variables A :=
  .cons a.w (.cons a.x (.cons a.y (.cons a.z
    (.cons b.w (.cons b.x (.cons b.y (.cons b.z (Polynomial.Variables.nil r))))))))

variable {r}

theorem Equiv.refl (law : r.Laws) (a : RingQuaternion A) : Equiv r a a :=
  And.intro (law.refl a.w) (And.intro (law.refl a.x) (And.intro (law.refl a.y) (law.refl a.z)))

theorem Equiv.symm (law : r.Laws) {a b : RingQuaternion A} (h : Equiv r a b) : Equiv r b a :=
  And.intro (law.symm h.left) (And.intro (law.symm h.right.left)
    (And.intro (law.symm h.right.right.left) (law.symm h.right.right.right)))

theorem Equiv.trans (law : r.Laws) {a b c : RingQuaternion A} (h : Equiv r a b)
    (g : Equiv r b c) : Equiv r a c :=
  And.intro (law.trans h.left g.left) (And.intro (law.trans h.right.left g.right.left)
    (And.intro (law.trans h.right.right.left g.right.right.left)
      (law.trans h.right.right.right g.right.right.right)))

theorem dot_congr (law : r.Laws) {a b c d : RingQuaternion A} (h : Equiv r a b)
    (g : Equiv r c d) : r.eqv (dot r a c) (dot r b d) :=
  law.add_congr
    (law.add_congr (law.mul_congr h.left g.left) (law.mul_congr h.right.left g.right.left))
    (law.add_congr (law.mul_congr h.right.right.left g.right.right.left)
      (law.mul_congr h.right.right.right g.right.right.right))

theorem combine_congr (law : r.Laws) {k l k' l' : A} {a b a' b' : RingQuaternion A}
    (hk : r.eqv k k') (ha : Equiv r a a') (hl : r.eqv l l') (hb : Equiv r b b') :
    Equiv r (combine r k a l b) (combine r k' a' l' b') :=
  let entry := fun {s s' t t' : A} (h : r.eqv s s') (g : r.eqv t t') =>
    (law.sub_congr (law.mul_congr hk h) (law.mul_congr hl g)
      : r.eqv (r.sub (r.mul k s) (r.mul l t)) (r.sub (r.mul k' s') (r.mul l' t')))
  And.intro (entry ha.left hb.left) (And.intro (entry ha.right.left hb.right.left)
    (And.intro (entry ha.right.right.left hb.right.right.left)
      (entry ha.right.right.right hb.right.right.right)))

theorem dot_comm (law : r.Laws) (a b : RingQuaternion A) : r.eqv (dot r a b) (dot r b a) :=
  law.add_congr (law.add_congr (law.mul_comm a.w b.w) (law.mul_comm a.x b.x))
    (law.add_congr (law.mul_comm a.y b.y) (law.mul_comm a.z b.z))

/-- Reflection: `a b* a = 2 ⟨a, b⟩ a - N(a) b`. -/
theorem reflection (law : r.Laws) (a b : RingQuaternion A) :
    Equiv r (mul r (mul r a (conj r b)) a)
      (combine r (r.mul r.two (dot r a b)) a (normSq r a) b) :=
  let a' := Form.first
  let b' := Form.second
  let p := (a'.mul b'.conj).mul a'
  let q := Form.combine (Polynomial.Expr.two.mul (a'.dot b')) a' (a'.dot a') b'
  let v := valuation r a b
  And.intro (Polynomial.prove r law v p.w q.w rfl)
    (And.intro (Polynomial.prove r law v p.x q.x rfl)
      (And.intro (Polynomial.prove r law v p.y q.y rfl)
        (Polynomial.prove r law v p.z q.z rfl)))

/-- The squared norm of a product is the product of the squared norms. -/
theorem normSq_mul (law : r.Laws) (a b : RingQuaternion A) :
    r.eqv (normSq r (mul r a b)) (r.mul (normSq r a) (normSq r b)) :=
  let p := Form.first.mul Form.second
  Polynomial.prove r law (valuation r a b) (p.dot p)
    ((Form.first.dot Form.first).mul (Form.second.dot Form.second)) rfl

theorem dot_combine (law : r.Laws) (k l : A) (a b c : RingQuaternion A) :
    r.eqv (dot r c (combine r k a l b)) (r.sub (r.mul k (dot r c a)) (r.mul l (dot r c b))) :=
  let half := fun (p q s t p' q' : A) =>
    (Polynomial.prove r law (.cons k (.cons l (.cons p (.cons q (.cons s (.cons t
        (.cons p' (.cons q' (Polynomial.Variables.nil r)))))))))
      ((Polynomial.e6.mul ((Polynomial.e0.mul Polynomial.e2).sub
          (Polynomial.e1.mul Polynomial.e3))).add
        (Polynomial.e7.mul ((Polynomial.e0.mul Polynomial.e4).sub
          (Polynomial.e1.mul Polynomial.e5))))
      ((Polynomial.e0.mul ((Polynomial.e6.mul Polynomial.e2).add
          (Polynomial.e7.mul Polynomial.e4))).sub
        (Polynomial.e1.mul ((Polynomial.e6.mul Polynomial.e3).add
          (Polynomial.e7.mul Polynomial.e5)))) rfl
      : r.eqv (r.add (r.mul p' (r.sub (r.mul k p) (r.mul l q)))
          (r.mul q' (r.sub (r.mul k s) (r.mul l t))))
        (r.sub (r.mul k (r.add (r.mul p' p) (r.mul q' s)))
          (r.mul l (r.add (r.mul p' q) (r.mul q' t)))))
  law.trans (law.add_congr (half a.w b.w a.x b.x c.w c.x) (half a.y b.y a.z b.z c.y c.z))
    (Polynomial.prove r law (.cons k (.cons l
        (.cons (r.add (r.mul c.w a.w) (r.mul c.x a.x))
          (.cons (r.add (r.mul c.w b.w) (r.mul c.x b.x))
            (.cons (r.add (r.mul c.y a.y) (r.mul c.z a.z))
              (.cons (r.add (r.mul c.y b.y) (r.mul c.z b.z)) (Polynomial.Variables.nil r)))))))
      (((Polynomial.e0.mul Polynomial.e2).sub (Polynomial.e1.mul Polynomial.e3)).add
        ((Polynomial.e0.mul Polynomial.e4).sub (Polynomial.e1.mul Polynomial.e5)))
      ((Polynomial.e0.mul (Polynomial.e2.add Polynomial.e4)).sub
        (Polynomial.e1.mul (Polynomial.e3.add Polynomial.e5))) rfl)

end RingQuaternion
end Omega
