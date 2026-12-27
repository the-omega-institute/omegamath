/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

import all OmegaInit.Prelude
public import OmegaMath.Algebra.Group.Relational
public import OmegaMath.Algebra.QuadraticExt.Polynomial

/-!
Omega original.

Quaternions over a commutative ring with `i² = -a`, `j² = -b` and `ij = -ji = k`: the product,
the inner product with coordinate weights `1`, `a`, `b`, `ab`, and the group of elements of norm
one.
-/

noncomputable section

@[expose] public section

namespace Omega

/-- Four coordinates with respect to the basis `1`, `i`, `j`, `k`. -/
structure WeightedQuat (A : Type) where
  re : A
  im₁ : A
  im₂ : A
  im₃ : A

namespace WeightedQuat

variable {A : Type} {rel : A → A → Prop} (r : CommRingOps A rel) (a b : A)

/-- Coordinatewise comparison. -/
def Same (_ : CommRingOps A rel) (x y : WeightedQuat A) : Prop :=
  And (rel x.re y.re) (And (rel x.im₁ y.im₁) (And (rel x.im₂ y.im₂) (rel x.im₃ y.im₃)))

/-- The product with `i² = -a`, `j² = -b` and `ij = -ji = k`. -/
def mul (x y : WeightedQuat A) : WeightedQuat A where
  re := r.sub (r.sub (r.sub (r.mul x.re y.re) (r.mul a (r.mul x.im₁ y.im₁)))
    (r.mul b (r.mul x.im₂ y.im₂))) (r.mul (r.mul a b) (r.mul x.im₃ y.im₃))
  im₁ := r.add (r.add (r.mul x.re y.im₁) (r.mul x.im₁ y.re))
    (r.mul b (r.sub (r.mul x.im₂ y.im₃) (r.mul x.im₃ y.im₂)))
  im₂ := r.add (r.add (r.mul x.re y.im₂) (r.mul x.im₂ y.re))
    (r.mul a (r.sub (r.mul x.im₃ y.im₁) (r.mul x.im₁ y.im₃)))
  im₃ := r.add (r.add (r.mul x.re y.im₃) (r.mul x.im₃ y.re))
    (r.sub (r.mul x.im₁ y.im₂) (r.mul x.im₂ y.im₁))

/-- The unit quaternion. -/
def one : WeightedQuat A := ⟨r.one, r.zero, r.zero, r.zero⟩

/-- The conjugate, with the three imaginary coordinates negated. -/
def conj (x : WeightedQuat A) : WeightedQuat A :=
  ⟨x.re, r.neg x.im₁, r.neg x.im₂, r.neg x.im₃⟩

/-- The negative of a quaternion. -/
def neg (x : WeightedQuat A) : WeightedQuat A :=
  ⟨r.neg x.re, r.neg x.im₁, r.neg x.im₂, r.neg x.im₃⟩

/-- The sum of two quaternions. -/
def add (x y : WeightedQuat A) : WeightedQuat A :=
  ⟨r.add x.re y.re, r.add x.im₁ y.im₁, r.add x.im₂ y.im₂, r.add x.im₃ y.im₃⟩

/-- The multiple of a quaternion by a scalar. -/
def scale (s : A) (x : WeightedQuat A) : WeightedQuat A :=
  ⟨r.mul s x.re, r.mul s x.im₁, r.mul s x.im₂, r.mul s x.im₃⟩

/-- The inner product with coordinate weights `1`, `a`, `b`, `ab`. -/
def inner (x y : WeightedQuat A) : A :=
  r.add (r.add (r.add (r.mul x.re y.re) (r.mul a (r.mul x.im₁ y.im₁)))
    (r.mul b (r.mul x.im₂ y.im₂))) (r.mul (r.mul a b) (r.mul x.im₃ y.im₃))

/-- The norm, the inner product of a quaternion with itself. -/
def norm (x : WeightedQuat A) : A := inner r a b x x

/-! ### Certificates -/

open Polynomial (Expr Variables)

private def exprOps : CommRingOps Expr (fun _ _ => True) where
  constant := fun flag => Bool.rec Expr.zero Expr.one flag
  add := Expr.add
  mul := Expr.mul
  neg := Expr.neg

private def coordinates (x : WeightedQuat A) (rest : Variables A) : Variables A :=
  .cons x.re (.cons x.im₁ (.cons x.im₂ (.cons x.im₃ rest)))

private def symbol (n : Nat) : WeightedQuat Expr :=
  ⟨.var n, .var (n.add 1), .var (n.add 2), .var (n.add 3)⟩

variable {r a b} (law : r.Laws)
include law

/-- The product of weighted quaternions is associative. -/
theorem mul_assoc (x y z : WeightedQuat A) :
    Same r (mul r a b (mul r a b x y) z) (mul r a b x (mul r a b y z)) :=
  let vars := Variables.cons a (.cons b (coordinates x (coordinates y (coordinates z
    (Variables.nil r)))))
  let p := Polynomial.e0
  let q := Polynomial.e1
  let l := mul exprOps p q (mul exprOps p q (symbol 2) (symbol 6)) (symbol 10)
  let s := mul exprOps p q (symbol 2) (mul exprOps p q (symbol 6) (symbol 10))
  And.intro (Polynomial.prove r law vars l.re s.re rfl)
    (And.intro (Polynomial.prove r law vars l.im₁ s.im₁ rfl)
      (And.intro (Polynomial.prove r law vars l.im₂ s.im₂ rfl)
        (Polynomial.prove r law vars l.im₃ s.im₃ rfl)))

/-- The unit quaternion is neutral on the left. -/
theorem one_mul (x : WeightedQuat A) : Same r (mul r a b (one r) x) x :=
  let vars := Variables.cons a (.cons b (coordinates x (Variables.nil r)))
  let l := mul exprOps Polynomial.e0 Polynomial.e1 (one exprOps) (symbol 2)
  let s := symbol 2
  And.intro (Polynomial.prove r law vars l.re s.re rfl)
    (And.intro (Polynomial.prove r law vars l.im₁ s.im₁ rfl)
      (And.intro (Polynomial.prove r law vars l.im₂ s.im₂ rfl)
        (Polynomial.prove r law vars l.im₃ s.im₃ rfl)))

/-- A conjugate times its quaternion is the norm. -/
theorem conj_mul (x : WeightedQuat A) :
    Same r (mul r a b (conj r x) x) ⟨norm r a b x, r.zero, r.zero, r.zero⟩ :=
  let vars := Variables.cons a (.cons b (coordinates x (Variables.nil r)))
  let l := mul exprOps Polynomial.e0 Polynomial.e1 (conj exprOps (symbol 2)) (symbol 2)
  And.intro (Polynomial.prove r law vars l.re
      (norm exprOps Polynomial.e0 Polynomial.e1 (symbol 2)) rfl)
    (And.intro (Polynomial.prove r law vars l.im₁ .zero rfl)
      (And.intro (Polynomial.prove r law vars l.im₂ .zero rfl)
        (Polynomial.prove r law vars l.im₃ .zero rfl)))

/-- Multiplying both arguments on the left by `g` multiplies the inner product by the norm of
`g`. -/
theorem inner_mul_left (g x y : WeightedQuat A) :
    r.eqv (inner r a b (mul r a b g x) (mul r a b g y))
      (r.mul (norm r a b g) (inner r a b x y)) :=
  let vars := Variables.cons a (.cons b (coordinates g (coordinates x (coordinates y
    (Variables.nil r)))))
  let p := Polynomial.e0
  let q := Polynomial.e1
  Polynomial.prove r law vars
    (inner exprOps p q (mul exprOps p q (symbol 2) (symbol 6))
      (mul exprOps p q (symbol 2) (symbol 10)))
    (.mul (norm exprOps p q (symbol 2)) (inner exprOps p q (symbol 6) (symbol 10))) rfl

/-- Multiplying both arguments on the right by `g` multiplies the inner product by the norm of
`g`. -/
theorem inner_mul_right (g x y : WeightedQuat A) :
    r.eqv (inner r a b (mul r a b x g) (mul r a b y g))
      (r.mul (norm r a b g) (inner r a b x y)) :=
  let vars := Variables.cons a (.cons b (coordinates g (coordinates x (coordinates y
    (Variables.nil r)))))
  let p := Polynomial.e0
  let q := Polynomial.e1
  Polynomial.prove r law vars
    (inner exprOps p q (mul exprOps p q (symbol 6) (symbol 2))
      (mul exprOps p q (symbol 10) (symbol 2)))
    (.mul (norm exprOps p q (symbol 2)) (inner exprOps p q (symbol 6) (symbol 10))) rfl

/-- The norm of a product is the product of the norms. -/
theorem norm_mul (x y : WeightedQuat A) :
    r.eqv (norm r a b (mul r a b x y)) (r.mul (norm r a b x) (norm r a b y)) :=
  inner_mul_left law x y y

/-- The inner product is symmetric. -/
theorem inner_comm (x y : WeightedQuat A) : r.eqv (inner r a b x y) (inner r a b y x) :=
  let vars := Variables.cons a (.cons b (coordinates x (coordinates y (Variables.nil r))))
  let p := Polynomial.e0
  let q := Polynomial.e1
  Polynomial.prove r law vars (inner exprOps p q (symbol 2) (symbol 6))
    (inner exprOps p q (symbol 6) (symbol 2)) rfl

/-- A quaternion and its conjugate have the same norm. -/
theorem norm_conj (x : WeightedQuat A) : r.eqv (norm r a b (conj r x)) (norm r a b x) :=
  let vars := Variables.cons a (.cons b (coordinates x (Variables.nil r)))
  let p := Polynomial.e0
  let q := Polynomial.e1
  Polynomial.prove r law vars (norm exprOps p q (conj exprOps (symbol 2)))
    (norm exprOps p q (symbol 2)) rfl

/-- A quaternion and its negative have the same norm. -/
theorem norm_neg (x : WeightedQuat A) : r.eqv (norm r a b (neg r x)) (norm r a b x) :=
  let vars := Variables.cons a (.cons b (coordinates x (Variables.nil r)))
  let p := Polynomial.e0
  let q := Polynomial.e1
  Polynomial.prove r law vars (norm exprOps p q (neg exprOps (symbol 2)))
    (norm exprOps p q (symbol 2)) rfl

/-- The unit quaternion has norm one. -/
theorem norm_one : r.eqv (norm r a b (one r)) r.one :=
  let vars := Variables.cons a (.cons b (Variables.nil r))
  Polynomial.prove r law vars (norm exprOps Polynomial.e0 Polynomial.e1 (one exprOps)) .one rfl

/-- The norm of a sum with a multiple: `N(x + s y) = N(x) + 2 s ⟨x, y⟩ + s² N(y)`. -/
theorem norm_add_scale (s : A) (x y : WeightedQuat A) :
    r.eqv (norm r a b (add r x (scale r s y)))
      (r.add (r.add (norm r a b x) (r.mul r.two (r.mul s (inner r a b x y))))
        (r.mul (r.mul s s) (norm r a b y))) :=
  let vars := Variables.cons a (.cons b (.cons s (coordinates x (coordinates y
    (Variables.nil r)))))
  let p := Polynomial.e0
  let q := Polynomial.e1
  let t := Polynomial.e2
  Polynomial.prove r law vars
    (norm exprOps p q (add exprOps (symbol 3) (scale exprOps t (symbol 7))))
    (.add (.add (norm exprOps p q (symbol 3))
        (.mul Expr.two (.mul t (inner exprOps p q (symbol 3) (symbol 7)))))
      (.mul (.mul t t) (norm exprOps p q (symbol 7)))) rfl

/-- The inner product is additive and homogeneous in its first argument. -/
theorem inner_add_scale_left (s : A) (x y z : WeightedQuat A) :
    r.eqv (inner r a b (add r x (scale r s y)) z)
      (r.add (inner r a b x z) (r.mul s (inner r a b y z))) :=
  let vars := Variables.cons a (.cons b (.cons s (coordinates x (coordinates y (coordinates z
    (Variables.nil r))))))
  let p := Polynomial.e0
  let q := Polynomial.e1
  let t := Polynomial.e2
  Polynomial.prove r law vars
    (inner exprOps p q (add exprOps (symbol 3) (scale exprOps t (symbol 7))) (symbol 11))
    (.add (inner exprOps p q (symbol 3) (symbol 11))
      (.mul t (inner exprOps p q (symbol 7) (symbol 11)))) rfl

/-! ### Comparison -/

/-- Every quaternion is the same as itself. -/
theorem same_refl (x : WeightedQuat A) : Same r x x :=
  And.intro (law.refl _) (And.intro (law.refl _) (And.intro (law.refl _) (law.refl _)))

/-- The comparison of quaternions is symmetric. -/
theorem same_symm {x y : WeightedQuat A} (h : Same r x y) : Same r y x :=
  And.intro (law.symm h.left) (And.intro (law.symm h.right.left)
    (And.intro (law.symm h.right.right.left) (law.symm h.right.right.right)))

/-- The comparison of quaternions is transitive. -/
theorem same_trans {x y z : WeightedQuat A} (h : Same r x y) (g : Same r y z) : Same r x z :=
  And.intro (law.trans h.left g.left) (And.intro (law.trans h.right.left g.right.left)
    (And.intro (law.trans h.right.right.left g.right.right.left)
      (law.trans h.right.right.right g.right.right.right)))

/-- Products of related quaternions are related. -/
theorem mul_congr {x x' y y' : WeightedQuat A} (h : Same r x x') (g : Same r y y') :
    Same r (mul r a b x y) (mul r a b x' y') :=
  And.intro
    (law.sub_congr (law.sub_congr (law.sub_congr (law.mul_congr h.left g.left)
          (law.mul_congr (law.refl a) (law.mul_congr h.right.left g.right.left)))
        (law.mul_congr (law.refl b) (law.mul_congr h.right.right.left g.right.right.left)))
      (law.mul_congr (law.refl _) (law.mul_congr h.right.right.right g.right.right.right)))
    (And.intro
      (law.add_congr (law.add_congr (law.mul_congr h.left g.right.left)
          (law.mul_congr h.right.left g.left))
        (law.mul_congr (law.refl b) (law.sub_congr
          (law.mul_congr h.right.right.left g.right.right.right)
          (law.mul_congr h.right.right.right g.right.right.left))))
      (And.intro
        (law.add_congr (law.add_congr (law.mul_congr h.left g.right.right.left)
            (law.mul_congr h.right.right.left g.left))
          (law.mul_congr (law.refl a) (law.sub_congr
            (law.mul_congr h.right.right.right g.right.left)
            (law.mul_congr h.right.left g.right.right.right))))
        (law.add_congr (law.add_congr (law.mul_congr h.left g.right.right.right)
            (law.mul_congr h.right.right.right g.left))
          (law.sub_congr (law.mul_congr h.right.left g.right.right.left)
            (law.mul_congr h.right.right.left g.right.left)))))

/-- The inner product depends only on the values of the coordinates. -/
theorem inner_congr {x x' y y' : WeightedQuat A} (h : Same r x x') (g : Same r y y') :
    r.eqv (inner r a b x y) (inner r a b x' y') :=
  law.add_congr (law.add_congr (law.add_congr (law.mul_congr h.left g.left)
        (law.mul_congr (law.refl a) (law.mul_congr h.right.left g.right.left)))
      (law.mul_congr (law.refl b) (law.mul_congr h.right.right.left g.right.right.left)))
    (law.mul_congr (law.refl _) (law.mul_congr h.right.right.right g.right.right.right))

end WeightedQuat

/-! ### The norm-one group -/

/-- A weighted quaternion of norm one. -/
structure UnitQuat {A : Type} {rel : A → A → Prop} (r : CommRingOps A rel) (a b : A) where
  val : WeightedQuat A
  unit : r.eqv (WeightedQuat.norm r a b val) r.one

namespace UnitQuat

variable {A : Type} {rel : A → A → Prop} {r : CommRingOps A rel} {a b : A}

/-- Coordinatewise comparison of norm-one quaternions. -/
def Same (x y : UnitQuat r a b) : Prop := WeightedQuat.Same r x.val y.val

variable (law : r.Laws)
include law

/-- The unit element. -/
def one : UnitQuat r a b := ⟨WeightedQuat.one r, WeightedQuat.norm_one law⟩

/-- The product, which again has norm one. -/
def mul (x y : UnitQuat r a b) : UnitQuat r a b :=
  ⟨WeightedQuat.mul r a b x.val y.val, law.trans (WeightedQuat.norm_mul law x.val y.val)
    (law.trans (law.mul_congr x.unit y.unit) (law.mul_one r.one))⟩

/-- The inverse of a norm-one quaternion is its conjugate. -/
def inv (x : UnitQuat r a b) : UnitQuat r a b :=
  ⟨WeightedQuat.conj r x.val, law.trans (WeightedQuat.norm_conj law x.val) x.unit⟩

/-- The negative of a norm-one quaternion. -/
def neg (x : UnitQuat r a b) : UnitQuat r a b :=
  ⟨WeightedQuat.neg r x.val, law.trans (WeightedQuat.norm_neg law x.val) x.unit⟩

omit law in
/-- The group operations on the quaternions of norm one with weights `a` and `b`. -/
def group (law : r.Laws) (a b : A) : GroupOps (UnitQuat r a b) Same where
  oneAt := fun _ => one law
  mul := mul law
  inv := inv law

/-- The norm-one quaternions form a group, up to coordinatewise comparison. -/
theorem group_laws : (group law a b).Laws :=
  And.intro
    (And.intro (fun x => WeightedQuat.same_refl law x.val)
      (And.intro (fun _ _ h => WeightedQuat.same_symm law h)
        (fun _ _ _ h g => WeightedQuat.same_trans law h g)))
    (And.intro (fun _ _ _ _ h g => WeightedQuat.mul_congr law h g)
      (And.intro (fun x y z => WeightedQuat.mul_assoc law x.val y.val z.val)
        (And.intro (fun x => WeightedQuat.one_mul law x.val)
          (fun x => WeightedQuat.same_trans law (WeightedQuat.conj_mul law x.val)
            (And.intro x.unit (And.intro (law.refl _) (And.intro (law.refl _)
              (law.refl _))))))))

end UnitQuat
end Omega
