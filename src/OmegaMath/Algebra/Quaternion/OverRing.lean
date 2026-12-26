/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Algebra.Quaternion
public import OmegaMath.Algebra.QuadraticExt.Polynomial

/-!
Omega original.

Quaternions with coefficients in any commutative ring, with the Hamilton product written exactly
as for the integer quaternions. Every equality is the relation of the coefficient ring, taken
coordinate by coordinate. Over the integers this is the existing quaternion algebra.
-/

noncomputable section

@[expose] public section

namespace Omega

/-- A quaternion `w + xi + yj + zk` with coefficients in `A`. -/
structure RingQuaternion (A : Type) where
  w : A
  x : A
  y : A
  z : A

namespace RingQuaternion

variable {A : Type} {rel : A → A → Prop} (r : CommRingOps A rel)

/-- Two quaternions are equal when their four coordinates are equal in the coefficient ring. -/
def Equivalent (a b : RingQuaternion A) : Prop :=
  And (r.eqv a.w b.w) (And (r.eqv a.x b.x) (And (r.eqv a.y b.y) (r.eqv a.z b.z)))

/-- Another name for equality of quaternions. -/
abbrev Equiv (a b : RingQuaternion A) : Prop := Equivalent r a b

/-- A ring element as a quaternion without imaginary part. -/
def scalar (s : A) : RingQuaternion A := ⟨s, r.zero, r.zero, r.zero⟩

/-- The quaternion one. -/
def one : RingQuaternion A := scalar r r.one

/-- Every coordinate multiplied by the same ring element. -/
def scale (k : A) (a : RingQuaternion A) : RingQuaternion A :=
  ⟨r.mul k a.w, r.mul k a.x, r.mul k a.y, r.mul k a.z⟩

/-- Quaternions are added coordinate by coordinate. -/
def add (a b : RingQuaternion A) : RingQuaternion A :=
  ⟨r.add a.w b.w, r.add a.x b.x, r.add a.y b.y, r.add a.z b.z⟩

/-- Quaternions are negated coordinate by coordinate. -/
def neg (a : RingQuaternion A) : RingQuaternion A := ⟨r.neg a.w, r.neg a.x, r.neg a.y, r.neg a.z⟩

/-- The difference of two quaternions. -/
def sub (a b : RingQuaternion A) : RingQuaternion A := add r a (neg r b)

/-- The conjugate changes the sign of the imaginary part. -/
def conj (a : RingQuaternion A) : RingQuaternion A := ⟨a.w, r.neg a.x, r.neg a.y, r.neg a.z⟩

/-- The Hamilton product. -/
def mul (a b : RingQuaternion A) : RingQuaternion A :=
  ⟨r.sub (r.sub (r.sub (r.mul a.w b.w) (r.mul a.x b.x)) (r.mul a.y b.y)) (r.mul a.z b.z),
   r.sub (r.add (r.add (r.mul a.w b.x) (r.mul a.x b.w)) (r.mul a.y b.z)) (r.mul a.z b.y),
   r.add (r.add (r.sub (r.mul a.w b.y) (r.mul a.x b.z)) (r.mul a.y b.w)) (r.mul a.z b.x),
   r.add (r.sub (r.add (r.mul a.w b.z) (r.mul a.x b.y)) (r.mul a.y b.x)) (r.mul a.z b.w)⟩

/-- The sum of the products of matching coordinates. -/
def dot (a b : RingQuaternion A) : A :=
  r.add (r.add (r.mul a.w b.w) (r.mul a.x b.x)) (r.add (r.mul a.y b.y) (r.mul a.z b.z))

/-- The sum of the squares of the four coordinates. -/
def normSq (a : RingQuaternion A) : A := dot r a a

/-- The combination `k a - l b`. -/
def combine (k : A) (a : RingQuaternion A) (l : A) (b : RingQuaternion A) : RingQuaternion A :=
  ⟨r.sub (r.mul k a.w) (r.mul l b.w), r.sub (r.mul k a.x) (r.mul l b.x),
   r.sub (r.mul k a.y) (r.mul l b.y), r.sub (r.mul k a.z) (r.mul l b.z)⟩

/-- The quaternion unit `i`. -/
def unitI : RingQuaternion A := ⟨r.zero, r.one, r.zero, r.zero⟩

/-- A quaternion is pure when its real coordinate is zero. -/
def Pure (a : RingQuaternion A) : Prop := r.eqv a.w r.zero

/-! ### Coordinatewise certificates -/

open Polynomial

/-- Polynomial expressions with their formal operations. They let one formula serve both as a
statement about quaternions and as its certificate. -/
def exprRing : CommRingOps Expr Eq where
  constant := fun b => Bool.rec Expr.zero Expr.one b
  add := Expr.add
  mul := Expr.mul
  neg := Expr.neg

/-- The quaternion whose coordinates are four consecutive variables. -/
def variables (n : Nat) : RingQuaternion Expr :=
  ⟨.var n, .var n.succ, .var n.succ.succ, .var n.succ.succ.succ⟩

/-- A quaternion whose coordinates are polynomial expressions. -/
abbrev Form : Type := RingQuaternion Expr

namespace Form

/-- The conjugate of a quaternion of expressions. -/
def conj (a : Form) : Form := RingQuaternion.conj exprRing a

/-- The combination `k a - l b` of quaternions of expressions. -/
def combine (k : Expr) (a : Form) (l : Expr) (b : Form) : Form :=
  RingQuaternion.combine exprRing k a l b

/-- The Hamilton product of quaternions of expressions. -/
def mul (a b : Form) : Form := RingQuaternion.mul exprRing a b

/-- The sum of the products of matching expressions. -/
def dot (a b : Form) : Expr := RingQuaternion.dot exprRing a b

/-- The unit `i` as a quaternion of expressions. -/
def unitI : Form := RingQuaternion.unitI exprRing

/-- The quaternion of the first four variables. -/
def first : Form := variables Nat.zero

/-- The quaternion of the next four variables. -/
def second : Form := variables Nat.zero.succ.succ.succ.succ

end Form

/-- A valuation that starts with the four coordinates of a quaternion. -/
def values (a : RingQuaternion A) (rest : Variables A) : Variables A :=
  Variables.cons a.w (Variables.cons a.x (Variables.cons a.y (Variables.cons a.z rest)))

/-- The valuation that lists the coordinates of two quaternions. -/
def valuation (a b : RingQuaternion A) : Variables A := values a (values b (Variables.nil r))

/-- The value of a quaternion of expressions. -/
def evaluate (vars : Variables A) (a : RingQuaternion Expr) : RingQuaternion A :=
  ⟨eval r vars a.w, eval r vars a.x, eval r vars a.y, eval r vars a.z⟩

variable {r} (law : r.Laws)
include law

/-- Four matching pairs of monomial lists certify an equality of quaternions. -/
theorem certify (vars : Variables A) (a b : RingQuaternion Expr)
    (hw : Eq (balance a.w b.w) (balance b.w a.w)) (hx : Eq (balance a.x b.x) (balance b.x a.x))
    (hy : Eq (balance a.y b.y) (balance b.y a.y)) (hz : Eq (balance a.z b.z) (balance b.z a.z)) :
    Equivalent r (evaluate r vars a) (evaluate r vars b) :=
  And.intro (prove r law vars a.w b.w hw) (And.intro (prove r law vars a.x b.x hx)
    (And.intro (prove r law vars a.y b.y hy) (prove r law vars a.z b.z hz)))

/-! ### The relation -/

/-- Every quaternion equals itself. -/
theorem refl (a : RingQuaternion A) : Equivalent r a a :=
  And.intro (law.refl a.w) (And.intro (law.refl a.x) (And.intro (law.refl a.y) (law.refl a.z)))

/-- Equality of quaternions is symmetric. -/
theorem symm {a b : RingQuaternion A} (h : Equivalent r a b) : Equivalent r b a :=
  And.intro (law.symm h.left) (And.intro (law.symm h.right.left)
    (And.intro (law.symm h.right.right.left) (law.symm h.right.right.right)))

/-- Equality of quaternions is transitive. -/
theorem trans {a b c : RingQuaternion A} (h : Equivalent r a b) (k : Equivalent r b c) :
    Equivalent r a c :=
  And.intro (law.trans h.left k.left) (And.intro (law.trans h.right.left k.right.left)
    (And.intro (law.trans h.right.right.left k.right.right.left)
      (law.trans h.right.right.right k.right.right.right)))

/-- Every quaternion equals itself, under the second name of the relation. -/
theorem Equiv.refl (a : RingQuaternion A) : Equiv r a a := RingQuaternion.refl law a

/-- Equality of quaternions is symmetric, under the second name of the relation. -/
theorem Equiv.symm {a b : RingQuaternion A} (h : Equiv r a b) : Equiv r b a :=
  RingQuaternion.symm law h

/-- Equality of quaternions is transitive, under the second name of the relation. -/
theorem Equiv.trans {a b c : RingQuaternion A} (h : Equiv r a b) (g : Equiv r b c) :
    Equiv r a c := RingQuaternion.trans law h g

/-- A quaternion of a scalar depends only on the value of the scalar. -/
theorem scalar_congr {s t : A} (h : r.eqv s t) : Equivalent r (scalar r s) (scalar r t) :=
  And.intro h (And.intro (law.refl r.zero) (And.intro (law.refl r.zero) (law.refl r.zero)))

/-- Two scalar quaternions are equal exactly when the scalars are. -/
theorem scalar_equivalent_iff {s t : A} :
    Iff (Equivalent r (scalar r s) (scalar r t)) (r.eqv s t) :=
  Iff.intro (fun h => h.left) (scalar_congr law)

/-- A scaled quaternion depends only on the values of the two factors. -/
theorem scale_congr {s t : A} {a b : RingQuaternion A} (h : r.eqv s t) (k : Equivalent r a b) :
    Equivalent r (scale r s a) (scale r t b) :=
  And.intro (law.mul_congr h k.left) (And.intro (law.mul_congr h k.right.left)
    (And.intro (law.mul_congr h k.right.right.left) (law.mul_congr h k.right.right.right)))

/-- A sum depends only on the values of its two terms. -/
theorem add_congr {a b c d : RingQuaternion A} (h : Equivalent r a b) (k : Equivalent r c d) :
    Equivalent r (add r a c) (add r b d) :=
  And.intro (law.add_congr h.left k.left) (And.intro (law.add_congr h.right.left k.right.left)
    (And.intro (law.add_congr h.right.right.left k.right.right.left)
      (law.add_congr h.right.right.right k.right.right.right)))

/-- A product depends only on the values of its two factors. -/
theorem mul_congr {a b c d : RingQuaternion A} (h : Equivalent r a b) (k : Equivalent r c d) :
    Equivalent r (mul r a c) (mul r b d) :=
  have hw := h.left
  have hx := h.right.left
  have hy := h.right.right.left
  have hz := h.right.right.right
  have kw := k.left
  have kx := k.right.left
  have ky := k.right.right.left
  have kz := k.right.right.right
  And.intro
    (law.sub_congr (law.sub_congr (law.sub_congr (law.mul_congr hw kw) (law.mul_congr hx kx))
      (law.mul_congr hy ky)) (law.mul_congr hz kz))
    (And.intro
      (law.sub_congr (law.add_congr (law.add_congr (law.mul_congr hw kx) (law.mul_congr hx kw))
        (law.mul_congr hy kz)) (law.mul_congr hz ky))
      (And.intro
        (law.add_congr (law.add_congr (law.sub_congr (law.mul_congr hw ky) (law.mul_congr hx kz))
          (law.mul_congr hy kw)) (law.mul_congr hz kx))
        (law.add_congr (law.sub_congr (law.add_congr (law.mul_congr hw kz) (law.mul_congr hx ky))
          (law.mul_congr hy kx)) (law.mul_congr hz kw))))

/-- The sum of products of coordinates depends only on the values of the two quaternions. -/
theorem dot_congr {a b c d : RingQuaternion A} (h : Equivalent r a b) (k : Equivalent r c d) :
    r.eqv (dot r a c) (dot r b d) :=
  law.add_congr (law.add_congr (law.mul_congr h.left k.left)
      (law.mul_congr h.right.left k.right.left))
    (law.add_congr (law.mul_congr h.right.right.left k.right.right.left)
      (law.mul_congr h.right.right.right k.right.right.right))

/-- The squared norm depends only on the value of the quaternion. -/
theorem normSq_congr {a b : RingQuaternion A} (h : Equivalent r a b) :
    r.eqv (normSq r a) (normSq r b) := dot_congr law h h

/-- The combination `k a - l b` depends only on the values of its four arguments. -/
theorem combine_congr {k l k' l' : A} {a b a' b' : RingQuaternion A} (hk : r.eqv k k')
    (ha : Equiv r a a') (hl : r.eqv l l') (hb : Equiv r b b') :
    Equiv r (combine r k a l b) (combine r k' a' l' b') :=
  And.intro (law.sub_congr (law.mul_congr hk ha.left) (law.mul_congr hl hb.left))
    (And.intro (law.sub_congr (law.mul_congr hk ha.right.left) (law.mul_congr hl hb.right.left))
      (And.intro
        (law.sub_congr (law.mul_congr hk ha.right.right.left)
          (law.mul_congr hl hb.right.right.left))
        (law.sub_congr (law.mul_congr hk ha.right.right.right)
          (law.mul_congr hl hb.right.right.right))))

/-! ### The algebra -/

private def A0 : RingQuaternion Expr := Form.first
private def A4 : RingQuaternion Expr := Form.second
private def A8 : RingQuaternion Expr :=
  variables Nat.zero.succ.succ.succ.succ.succ.succ.succ.succ

/-- The Hamilton product is associative over every commutative ring. -/
theorem mul_assoc (a b c : RingQuaternion A) :
    Equivalent r (mul r (mul r a b) c) (mul r a (mul r b c)) :=
  let vars := values a (values b (values c (Variables.nil r)))
  let e := exprRing
  certify law vars (mul e (mul e A0 A4) A8) (mul e A0 (mul e A4 A8)) rfl rfl rfl rfl

/-- One is neutral on the left. -/
theorem one_mul (a : RingQuaternion A) : Equivalent r (mul r (one r) a) a :=
  let vars := values a (Variables.nil r)
  certify law vars (mul exprRing (one exprRing) A0) A0 rfl rfl rfl rfl

/-- One is neutral on the right. -/
theorem mul_one (a : RingQuaternion A) : Equivalent r (mul r a (one r)) a :=
  let vars := values a (Variables.nil r)
  certify law vars (mul exprRing A0 (one exprRing)) A0 rfl rfl rfl rfl

/-- The product distributes over sums on the right factor. -/
theorem mul_add (a b c : RingQuaternion A) :
    Equivalent r (mul r a (add r b c)) (add r (mul r a b) (mul r a c)) :=
  let vars := values a (values b (values c (Variables.nil r)))
  let e := exprRing
  certify law vars (mul e A0 (add e A4 A8)) (add e (mul e A0 A4) (mul e A0 A8)) rfl rfl rfl rfl

/-- The product distributes over sums on the left factor. -/
theorem add_mul (a b c : RingQuaternion A) :
    Equivalent r (mul r (add r a b) c) (add r (mul r a c) (mul r b c)) :=
  let vars := values a (values b (values c (Variables.nil r)))
  let e := exprRing
  certify law vars (mul e (add e A0 A4) A8) (add e (mul e A0 A8) (mul e A4 A8)) rfl rfl rfl rfl

/-- The conjugate of a product is the product of the conjugates in the opposite order. -/
theorem conj_mul (a b : RingQuaternion A) :
    Equivalent r (conj r (mul r a b)) (mul r (conj r b) (conj r a)) :=
  let vars := values a (values b (Variables.nil r))
  let e := exprRing
  certify law vars (conj e (mul e A0 A4)) (mul e (conj e A4) (conj e A0)) rfl rfl rfl rfl

/-- A quaternion times its conjugate is its squared norm. -/
theorem mul_conj_self (a : RingQuaternion A) :
    Equivalent r (mul r a (conj r a)) (scalar r (normSq r a)) :=
  let vars := values a (Variables.nil r)
  let e := exprRing
  certify law vars (mul e A0 (conj e A0)) (scalar e (normSq e A0)) rfl rfl rfl rfl

/-- The conjugate times the quaternion is the squared norm. -/
theorem conj_mul_self (a : RingQuaternion A) :
    Equivalent r (mul r (conj r a) a) (scalar r (normSq r a)) :=
  let vars := values a (Variables.nil r)
  let e := exprRing
  certify law vars (mul e (conj e A0) A0) (scalar e (normSq e A0)) rfl rfl rfl rfl

/-- The squared norm is multiplicative. -/
theorem normSq_mul (a b : RingQuaternion A) :
    r.eqv (normSq r (mul r a b)) (r.mul (normSq r a) (normSq r b)) :=
  let vars := values a (values b (Variables.nil r))
  let e := exprRing
  prove r law vars (normSq e (mul e A0 A4)) (e.mul (normSq e A0) (normSq e A4)) rfl

/-- The sum of products of coordinates is symmetric in the two quaternions. -/
theorem dot_comm (a b : RingQuaternion A) : r.eqv (dot r a b) (dot r b a) :=
  law.add_congr (law.add_congr (law.mul_comm a.w b.w) (law.mul_comm a.x b.x))
    (law.add_congr (law.mul_comm a.y b.y) (law.mul_comm a.z b.z))

/-- The product `a b* a` is the combination `2⟨a, b⟩ a - N(a) b`. -/
theorem reflection (a b : RingQuaternion A) :
    Equiv r (mul r (mul r a (conj r b)) a)
      (combine r (r.mul r.two (dot r a b)) a (normSq r a) b) :=
  let e := exprRing
  certify law (valuation r a b) (mul e (mul e A0 (conj e A4)) A0)
    (combine e (e.mul e.two (dot e A0 A4)) A0 (normSq e A0) A4) rfl rfl rfl rfl

/-- The inner product with `k a - l b` is `k⟨c, a⟩ - l⟨c, b⟩`. -/
theorem dot_combine (k l : A) (a b c : RingQuaternion A) :
    r.eqv (dot r c (combine r k a l b)) (r.sub (r.mul k (dot r c a)) (r.mul l (dot r c b))) :=
  let vars := Variables.cons k (Variables.cons l (values a (values b (values c
    (Variables.nil r)))))
  let e := exprRing
  let two := Nat.zero.succ.succ
  let U := variables two
  let V := variables two.succ.succ.succ.succ
  let W := variables two.succ.succ.succ.succ.succ.succ.succ.succ
  prove r law vars (dot e W (combine e e0 U e1 V))
    (e.sub (e.mul e0 (dot e W U)) (e.mul e1 (dot e W V))) rfl

/-- A scalar quaternion multiplies like a scale. -/
theorem scalar_mul (s : A) (a : RingQuaternion A) :
    Equivalent r (mul r (scalar r s) a) (scale r s a) :=
  let vars := Variables.cons s (values a (Variables.nil r))
  let e := exprRing
  let V := variables Nat.zero.succ
  certify law vars (mul e (scalar e e0) V) (scale e e0 V) rfl rfl rfl rfl

/-- Scaling a quaternion by `s` multiplies its squared norm by the square of `s`. -/
theorem normSq_scale (s : A) (a : RingQuaternion A) :
    r.eqv (normSq r (scale r s a)) (r.mul (r.mul s s) (normSq r a)) :=
  let vars := Variables.cons s (values a (Variables.nil r))
  let e := exprRing
  let V := variables Nat.zero.succ
  prove r law vars (normSq e (scale e e0 V)) (e.mul (e.mul e0 e0) (normSq e V)) rfl

/-- Scaling both quaternions scales their inner product by both factors. -/
theorem dot_scale_scale (s t : A) (a b : RingQuaternion A) :
    r.eqv (dot r (scale r s a) (scale r t b)) (r.mul (r.mul s t) (dot r a b)) :=
  let vars := Variables.cons s (Variables.cons t (values a (values b (Variables.nil r))))
  let e := exprRing
  let V := variables Nat.zero.succ.succ
  let W := variables Nat.zero.succ.succ.succ.succ.succ.succ
  prove r law vars (dot e (scale e e0 V) (scale e e1 W)) (e.mul (e.mul e0 e1) (dot e V W)) rfl

/-- The square of a pure quaternion is minus its squared norm. -/
theorem mul_self_of_pure {a : RingQuaternion A} (pure : Pure r a) :
    Equivalent r (mul r a a) (scalar r (r.neg (normSq r a))) :=
  let vars := values a (Variables.nil r)
  let e := exprRing
  let V : RingQuaternion Expr := ⟨.zero, e1, e2, e3⟩
  have flat : Equivalent r a (evaluate r vars V) :=
    And.intro pure (refl law a).right
  trans law (mul_congr law flat flat)
    (trans law (certify law vars (mul e V V) (scalar e (e.neg (normSq e V))) rfl rfl rfl rfl)
      (scalar_congr law (law.neg_congr (normSq_congr law (symm law flat)))))

omit law

/-! ### Integer quaternions -/

/-- An integer quaternion, read as a quaternion over the ring of integers. -/
def ofInt (a : Quaternion) : RingQuaternion Int := ⟨a.w, a.x, a.y, a.z⟩

/-- Over the integers this product is the product of the integer quaternions. -/
theorem ofInt_mul (a b : Quaternion) : Eq (ofInt (a.mul b)) (mul intRing (ofInt a) (ofInt b)) := rfl

/-- Over the integers this conjugate is the conjugate of the integer quaternions. -/
theorem ofInt_conj (a : Quaternion) : Eq (ofInt a.conj) (conj intRing (ofInt a)) := rfl

/-- Over the integers this sum of products is the one of the integer quaternions. -/
theorem ofInt_dot (a b : Quaternion) : Eq (a.dot b) (dot intRing (ofInt a) (ofInt b)) := rfl

/-- Over the integers this equality is equality of integer quaternions. -/
theorem ofInt_equivalent_iff (a b : Quaternion) :
    Iff (Equivalent intRing (ofInt a) (ofInt b)) (Eq a b) :=
  Iff.intro (fun h => Quaternion.ext h.left h.right.left h.right.right.left h.right.right.right)
    (fun h => Eq.subst (motive := fun c => Equivalent intRing (ofInt a) (ofInt c)) h
      (refl intRingLaws (ofInt a)))

end RingQuaternion
end Omega
