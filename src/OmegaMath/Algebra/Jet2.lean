/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Algebra.QuadraticExt.Polynomial

/-!
Omega original.

Second-order jets over any commutative ring: triples `a₀ + a₁η + a₂η²` with `η³ = 0`.
They form a commutative ring, a jet is invertible exactly when its constant coefficient is,
and an inverse, like every quotient by an invertible jet, is given by an explicit formula.
Every equality is the relation of the coefficient ring, taken coefficient by coefficient.
-/

noncomputable section

@[expose] public section

namespace Omega

namespace CommRingOps.Laws

variable {A : Type} {rel : A → A → Prop} {r : CommRingOps A rel} (law : r.Laws)
include law

/-- An invertible left factor may be cancelled. -/
theorem mul_left_cancel_of_inverse {b u x y : A} (hu : r.eqv (r.mul b u) r.one)
    (h : r.eqv (r.mul b x) (r.mul b y)) : r.eqv x y :=
  have strip (t : A) : r.eqv (r.mul u (r.mul b t)) t :=
    law.trans (law.symm (law.mul_assoc u b t))
      (law.trans (law.mul_congr (law.trans (law.mul_comm u b) hu) (law.refl t)) (law.one_mul t))
  law.trans (law.symm (strip x)) (law.trans (law.mul_congr (law.refl u) h) (strip y))

/-- Two inverses of the same element are equal in the ring. -/
theorem inverse_unique {b u v : A} (hu : r.eqv (r.mul b u) r.one)
    (hv : r.eqv (r.mul b v) r.one) : r.eqv u v :=
  law.mul_left_cancel_of_inverse hu (law.trans hu (law.symm hv))

end CommRingOps.Laws

/-- A second-order jet `j0 + j1 η + j2 η²` with coefficients in `A`. -/
structure RingJet2 (A : Type) where
  j0 : A
  j1 : A
  j2 : A

namespace RingJet2

variable {A : Type} {rel : A → A → Prop} (r : CommRingOps A rel)

/-- Two jets are equal when their three coefficients are equal in the coefficient ring. -/
def Equivalent (a b : RingJet2 A) : Prop :=
  And (r.eqv a.j0 b.j0) (And (r.eqv a.j1 b.j1) (r.eqv a.j2 b.j2))

/-- A constant, as a jet without higher coefficients. -/
def const (c : A) : RingJet2 A := ⟨c, r.zero, r.zero⟩

/-- The increment `η`. -/
def eta : RingJet2 A := ⟨r.zero, r.one, r.zero⟩

/-- Jets are added coefficient by coefficient. -/
def add (a b : RingJet2 A) : RingJet2 A := ⟨r.add a.j0 b.j0, r.add a.j1 b.j1, r.add a.j2 b.j2⟩

/-- Jets are negated coefficient by coefficient. -/
def neg (a : RingJet2 A) : RingJet2 A := ⟨r.neg a.j0, r.neg a.j1, r.neg a.j2⟩

/-- The product of polynomials in `η`, with every term from `η³` on dropped. -/
def mul (a b : RingJet2 A) : RingJet2 A :=
  ⟨r.mul a.j0 b.j0, r.add (r.mul a.j0 b.j1) (r.mul a.j1 b.j0),
    r.add (r.add (r.mul a.j0 b.j2) (r.mul a.j1 b.j1)) (r.mul a.j2 b.j0)⟩

/-- The operations of the ring of second-order jets. -/
def ring : CommRingOps (RingJet2 A) (Equivalent r) where
  constant := fun flag => const r (r.constant flag)
  add := add r
  mul := mul r
  neg := neg r

/-- The jet `u - u²b₁η + (u³b₁² - u²b₂)η²`, the inverse of `b` when `u` is the inverse of the
constant coefficient of `b`. -/
def inv (u : A) (b : RingJet2 A) : RingJet2 A :=
  let s := r.mul u u
  ⟨u, r.neg (r.mul s b.j1),
    r.sub (r.mul (r.mul s u) (r.mul b.j1 b.j1)) (r.mul s b.j2)⟩

/-- The jet solving `b f = a` when `u` is the inverse of the constant coefficient of `b`, one
coefficient after another. -/
def quotient (u : A) (a b : RingJet2 A) : RingJet2 A :=
  let f0 := r.mul u a.j0
  let f1 := r.mul u (r.sub a.j1 (r.mul f0 b.j1))
  ⟨f0, f1, r.mul u (r.sub (r.sub a.j2 (r.mul f1 b.j1)) (r.mul f0 b.j2))⟩

variable {r} (law : r.Laws)
include law

open Polynomial

private def expr1 (a0 a1 b0 b1 : Expr) : Expr := (a0.mul b1).add (a1.mul b0)
private def expr2 (a0 a1 a2 b0 b1 b2 : Expr) : Expr :=
  ((a0.mul b2).add (a1.mul b1)).add (a2.mul b0)
private def e8 : Expr :=
  .var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

private theorem mul_congr {a b c d : RingJet2 A} (h : Equivalent r a b) (k : Equivalent r c d) :
    Equivalent r (mul r a c) (mul r b d) :=
  And.intro (law.mul_congr h.left k.left)
    (And.intro
      (law.add_congr (law.mul_congr h.left k.right.left) (law.mul_congr h.right.left k.left))
      (law.add_congr
        (law.add_congr (law.mul_congr h.left k.right.right)
          (law.mul_congr h.right.left k.right.left))
        (law.mul_congr h.right.right k.left)))

private theorem mul_comm (a b : RingJet2 A) : Equivalent r (mul r a b) (mul r b a) :=
  let vars := Variables.cons a.j0 (Variables.cons a.j1 (Variables.cons a.j2
    (Variables.cons b.j0 (Variables.cons b.j1 (Variables.cons b.j2 (Variables.nil r))))))
  And.intro (law.mul_comm a.j0 b.j0)
    (And.intro (prove r law vars (expr1 e0 e1 e3 e4) (expr1 e3 e4 e0 e1) rfl)
      (prove r law vars (expr2 e0 e1 e2 e3 e4 e5) (expr2 e3 e4 e5 e0 e1 e2) rfl))

private theorem mul_assoc (a b c : RingJet2 A) :
    Equivalent r (mul r (mul r a b) c) (mul r a (mul r b c)) :=
  let vars := Variables.cons a.j0 (Variables.cons a.j1 (Variables.cons a.j2
    (Variables.cons b.j0 (Variables.cons b.j1 (Variables.cons b.j2
      (Variables.cons c.j0 (Variables.cons c.j1 (Variables.cons c.j2 (Variables.nil r)))))))))
  And.intro (law.mul_assoc a.j0 b.j0 c.j0)
    (And.intro
      (prove r law vars (expr1 (e0.mul e3) (expr1 e0 e1 e3 e4) e6 e7)
        (expr1 e0 e1 (e3.mul e6) (expr1 e3 e4 e6 e7)) rfl)
      (prove r law vars
        (expr2 (e0.mul e3) (expr1 e0 e1 e3 e4) (expr2 e0 e1 e2 e3 e4 e5) e6 e7 e8)
        (expr2 e0 e1 e2 (e3.mul e6) (expr1 e3 e4 e6 e7) (expr2 e3 e4 e5 e6 e7 e8)) rfl))

private theorem mul_add (a b c : RingJet2 A) :
    Equivalent r (mul r a (add r b c)) (add r (mul r a b) (mul r a c)) :=
  let vars := Variables.cons a.j0 (Variables.cons a.j1 (Variables.cons a.j2
    (Variables.cons b.j0 (Variables.cons b.j1 (Variables.cons b.j2
      (Variables.cons c.j0 (Variables.cons c.j1 (Variables.cons c.j2 (Variables.nil r)))))))))
  And.intro (law.mul_add a.j0 b.j0 c.j0)
    (And.intro
      (prove r law vars (expr1 e0 e1 (e3.add e6) (e4.add e7))
        ((expr1 e0 e1 e3 e4).add (expr1 e0 e1 e6 e7)) rfl)
      (prove r law vars (expr2 e0 e1 e2 (e3.add e6) (e4.add e7) (e5.add e8))
        ((expr2 e0 e1 e2 e3 e4 e5).add (expr2 e0 e1 e2 e6 e7 e8)) rfl))

private theorem mul_one (a : RingJet2 A) : Equivalent r (mul r a (const r r.one)) a :=
  let vars := Variables.cons a.j0 (Variables.cons a.j1 (Variables.cons a.j2 (Variables.nil r)))
  And.intro (law.mul_one a.j0)
    (And.intro (prove r law vars (expr1 e0 e1 .one .zero) e1 rfl)
      (prove r law vars (expr2 e0 e1 e2 .one .zero .zero) e2 rfl))

private theorem mul_zero (a : RingJet2 A) :
    Equivalent r (mul r a (const r r.zero)) (const r r.zero) :=
  let vars := Variables.cons a.j0 (Variables.cons a.j1 (Variables.cons a.j2 (Variables.nil r)))
  And.intro (law.mul_zero a.j0)
    (And.intro (prove r law vars (expr1 e0 e1 .zero .zero) .zero rfl)
      (prove r law vars (expr2 e0 e1 e2 .zero .zero .zero) .zero rfl))

/-- The second-order jets over a commutative ring form a commutative ring. -/
theorem ringLaws : (ring r).Laws :=
  CommRingOps.Laws.intro (r := ring r)
    (fun a => And.intro (law.refl a.j0) (And.intro (law.refl a.j1) (law.refl a.j2)))
    (fun h => And.intro (law.symm h.left)
      (And.intro (law.symm h.right.left) (law.symm h.right.right)))
    (fun h k => And.intro (law.trans h.left k.left)
      (And.intro (law.trans h.right.left k.right.left) (law.trans h.right.right k.right.right)))
    (fun h k => And.intro (law.add_congr h.left k.left)
      (And.intro (law.add_congr h.right.left k.right.left)
        (law.add_congr h.right.right k.right.right)))
    (mul_congr law)
    (fun h => And.intro (law.neg_congr h.left)
      (And.intro (law.neg_congr h.right.left) (law.neg_congr h.right.right)))
    (fun a b => And.intro (law.add_comm a.j0 b.j0)
      (And.intro (law.add_comm a.j1 b.j1) (law.add_comm a.j2 b.j2)))
    (fun a b c => And.intro (law.add_assoc a.j0 b.j0 c.j0)
      (And.intro (law.add_assoc a.j1 b.j1 c.j1) (law.add_assoc a.j2 b.j2 c.j2)))
    (fun a => And.intro (law.add_zero a.j0)
      (And.intro (law.add_zero a.j1) (law.add_zero a.j2)))
    (fun a => And.intro (law.add_neg a.j0)
      (And.intro (law.add_neg a.j1) (law.add_neg a.j2)))
    (mul_comm law) (mul_assoc law) (mul_one law) (mul_zero law) (mul_add law)

/-! ### Constants and the increment -/

/-- Two constants are equal as jets exactly when they are equal in the coefficient ring. -/
theorem const_equivalent_iff {c d : A} :
    Iff (Equivalent r (const r c) (const r d)) (r.eqv c d) :=
  Iff.intro (fun h => h.left)
    (fun h => And.intro h (And.intro (law.refl r.zero) (law.refl r.zero)))

/-- The constant jet of a sum is the sum of the constant jets. -/
theorem const_add (c d : A) :
    Equivalent r (const r (r.add c d)) (add r (const r c) (const r d)) :=
  have h := law.symm (law.add_zero r.zero)
  And.intro (law.refl (r.add c d)) (And.intro h h)

/-- The constant jet of a negative is the negative of the constant jet. -/
theorem const_neg (c : A) : Equivalent r (const r (r.neg c)) (neg r (const r c)) :=
  have h := law.symm law.neg_zero
  And.intro (law.refl (r.neg c)) (And.intro h h)

/-- The constant jet of a product is the product of the constant jets. -/
theorem const_mul (c d : A) :
    Equivalent r (const r (r.mul c d)) (mul r (const r c) (const r d)) :=
  let vars := Variables.cons c (Variables.cons d (Variables.nil r))
  And.intro (law.refl (r.mul c d))
    (And.intro (prove r law vars .zero (expr1 e0 .zero e1 .zero) rfl)
      (prove r law vars .zero (expr2 e0 .zero .zero e1 .zero .zero) rfl))

/-- The square of the increment is the jet with coefficients `0`, `0`, `1`. -/
theorem eta_sq : Equivalent r (mul r (eta r) (eta r)) ⟨r.zero, r.zero, r.one⟩ :=
  let vars := Variables.nil r
  And.intro (law.mul_zero r.zero)
    (And.intro (prove r law vars (expr1 .zero .one .zero .one) .zero rfl)
      (prove r law vars (expr2 .zero .one .zero .zero .one .zero) .one rfl))

/-- The cube of the increment is zero. -/
theorem eta_cube :
    Equivalent r (mul r (mul r (eta r) (eta r)) (eta r)) (const r r.zero) :=
  let vars := Variables.nil r
  (ringLaws law).trans (mul_congr law (eta_sq law) ((ringLaws law).refl (eta r)))
    (And.intro (law.mul_zero r.zero)
      (And.intro (prove r law vars (expr1 .zero .zero .zero .one) .zero rfl)
        (prove r law vars (expr2 .zero .zero .one .zero .one .zero) .zero rfl)))

/-- The square of the increment is zero only over the zero ring. -/
theorem eta_sq_eq_zero_iff :
    Iff (Equivalent r (mul r (eta r) (eta r)) (const r r.zero)) (r.eqv r.one r.zero) :=
  Iff.intro (fun h => ((ringLaws law).trans ((ringLaws law).symm (eta_sq law)) h).right.right)
    (fun h => (ringLaws law).trans (eta_sq law)
      (And.intro (law.refl r.zero) (And.intro (law.refl r.zero) h)))

/-- Every jet is the polynomial `a₀ + a₁η + a₂η²` in its coefficients. -/
theorem eq_const_add_eta (a : RingJet2 A) :
    Equivalent r a
      (add r (add r (const r a.j0) (mul r (const r a.j1) (eta r)))
        (mul r (const r a.j2) (mul r (eta r) (eta r)))) :=
  let vars := Variables.cons a.j0 (Variables.cons a.j1 (Variables.cons a.j2 (Variables.nil r)))
  let z := Expr.zero
  let s0 := z.mul z
  let s1 := expr1 z .one z .one
  let s2 := expr2 z .one z z .one z
  And.intro
    (prove r law vars e0 ((e0.add (e1.mul z)).add (e2.mul s0)) rfl)
    (And.intro
      (prove r law vars e1 ((z.add (expr1 e1 z z .one)).add (expr1 e2 z s0 s1)) rfl)
      (prove r law vars e2 ((z.add (expr2 e1 z z z .one z)).add (expr2 e2 z z s0 s1 s2)) rfl))

/-! ### Quotients and inverses -/

private theorem mul_quotient {b : RingJet2 A} {u : A} (hu : r.eqv (r.mul b.j0 u) r.one)
    (a : RingJet2 A) : Equivalent r (mul r b (quotient r u a b)) a :=
  let q := quotient r u a b
  have strip (x : A) : r.eqv (r.mul b.j0 (r.mul u x)) x :=
    law.trans (law.symm (law.mul_assoc b.j0 u x))
      (law.trans (law.mul_congr hu (law.refl x)) (law.one_mul x))
  let vars1 := Variables.cons a.j1 (Variables.cons (r.mul q.j0 b.j1) (Variables.nil r))
  let vars2 := Variables.cons a.j2 (Variables.cons (r.mul q.j1 b.j1)
    (Variables.cons (r.mul q.j0 b.j2) (Variables.nil r)))
  And.intro (strip a.j0)
    (And.intro
      (law.trans (law.add_congr (strip _) (law.mul_comm b.j1 q.j0))
        (prove r law vars1 ((e0.sub e1).add e1) e0 rfl))
      (law.trans
        (law.add_congr (law.add_congr (strip _) (law.mul_comm b.j1 q.j1))
          (law.mul_comm b.j2 q.j0))
        (prove r law vars2 ((((e0.sub e1).sub e2).add e1).add e2) e0 rfl)))

/-- When `u` inverts the constant coefficient of `b`, the equation `b f = a` has exactly one
solution, with coefficients `f₀ = u a₀`, `f₁ = u(a₁ - f₀b₁)` and `f₂ = u(a₂ - f₁b₁ - f₀b₂)`. -/
theorem mul_equivalent_iff {b : RingJet2 A} {u : A} (hu : r.eqv (r.mul b.j0 u) r.one)
    (a f : RingJet2 A) :
    Iff (Equivalent r (mul r b f) a) (Equivalent r f (quotient r u a b)) :=
  let l := ringLaws law
  have solves := mul_quotient law hu a
  Iff.intro
    (fun h => l.mul_left_cancel_of_inverse (mul_quotient law hu (const r r.one))
      (l.trans h (l.symm solves)))
    (fun h => l.trans (mul_congr law (l.refl b) h) solves)

/-- The quotient of one by `b` is given by the formula for the inverse. -/
theorem quotient_one (u : A) (b : RingJet2 A) :
    Equivalent r (quotient r u (const r r.one) b) (inv r u b) :=
  let vars := Variables.cons u (Variables.cons b.j1 (Variables.cons b.j2 (Variables.nil r)))
  let f0 := e0.mul .one
  let f1 := e0.mul (Expr.zero.sub (f0.mul e1))
  let s := e0.mul e0
  And.intro (law.mul_one u)
    (And.intro (prove r law vars f1 (s.mul e1).neg rfl)
      (prove r law vars (e0.mul ((Expr.zero.sub (f1.mul e1)).sub (f0.mul e2)))
        (((s.mul e0).mul (e1.mul e1)).sub (s.mul e2)) rfl))

/-- An inverse `u` of the constant coefficient gives the inverse
`u - u²b₁η + (u³b₁² - u²b₂)η²` of the jet. -/
theorem mul_inv {b : RingJet2 A} {u : A} (hu : r.eqv (r.mul b.j0 u) r.one) :
    Equivalent r (mul r b (inv r u b)) (const r r.one) :=
  (mul_equivalent_iff law hu (const r r.one) (inv r u b)).mpr
    ((ringLaws law).symm (quotient_one law u b))

/-- A jet `c` is an inverse of `b` exactly when its constant coefficient is an inverse of the
constant coefficient of `b` and the other two coefficients follow the inverse formula. -/
theorem mul_equivalent_one_iff (b c : RingJet2 A) :
    Iff (Equivalent r (mul r b c) (const r r.one))
      (And (r.eqv (r.mul b.j0 c.j0) r.one) (Equivalent r c (inv r c.j0 b))) :=
  let l := ringLaws law
  Iff.intro (fun h => And.intro h.left (l.inverse_unique h (mul_inv law h.left)))
    (fun h => l.trans (mul_congr law (l.refl b) h.right) (mul_inv law h.left))

/-- A jet is invertible exactly when its constant coefficient is. -/
theorem exists_inverse_iff (b : RingJet2 A) :
    Iff (Exists fun c => Equivalent r (mul r b c) (const r r.one))
      (Exists fun u => r.eqv (r.mul b.j0 u) r.one) :=
  Iff.intro (fun h => h.elim fun c hc => Exists.intro c.j0 hc.left)
    (fun h => h.elim fun u hu => Exists.intro (inv r u b) (mul_inv law hu))

/-- Any two inverses of a jet are equal. -/
theorem inverse_unique {b c d : RingJet2 A} (hc : Equivalent r (mul r b c) (const r r.one))
    (hd : Equivalent r (mul r b d) (const r r.one)) : Equivalent r c d :=
  (ringLaws law).inverse_unique hc hd

/-- Two quotients by invertible jets are equal exactly when their cross products are, so a
quotient does not depend on the numerator and denominator chosen for it. -/
theorem quotient_equivalent_iff {b d : RingJet2 A} {u v : A}
    (hu : r.eqv (r.mul b.j0 u) r.one) (hv : r.eqv (r.mul d.j0 v) r.one) (a c : RingJet2 A) :
    Iff (Equivalent r (quotient r u a b) (quotient r v c d))
      (Equivalent r (mul r a d) (mul r c b)) :=
  let l := ringLaws law
  let f := quotient r u a b
  let g := quotient r v c d
  have left (x : RingJet2 A) : Equivalent r (mul r (mul r b x) d) (mul r b (mul r d x)) :=
    l.trans (l.mul_assoc b x d) (l.mul_congr (l.refl b) (l.mul_comm x d))
  have hf : Equivalent r (mul r a d) (mul r b (mul r d f)) :=
    l.trans (l.mul_congr (l.symm (mul_quotient law hu a)) (l.refl d)) (left f)
  have hg : Equivalent r (mul r c b) (mul r b (mul r d g)) :=
    l.trans (l.mul_comm c b)
      (l.mul_congr (l.refl b) (l.symm (mul_quotient law hv c)))
  Iff.intro
    (fun h => l.trans hf
      (l.trans (l.mul_congr (l.refl b) (l.mul_congr (l.refl d) h)) (l.symm hg)))
    (fun h => l.mul_left_cancel_of_inverse (mul_inv law hv)
      (l.mul_left_cancel_of_inverse (mul_inv law hu) (l.trans (l.symm hf) (l.trans h hg))))

end RingJet2
end Omega
