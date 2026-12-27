/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import OmegaInit.Data.Nat.MinMax
public import OmegaMath.Data.FiniteRatio.Order
public import OmegaMath.Algebra.QuadraticExt.Polynomial

/-!
Omega original.

The exact chain rule at a midpoint. A polynomial of degree at most two in any number of
coordinates changes, over a finite step, by its derivative at the midpoint applied to the step.
The midpoint `m` is only required to satisfy `m + m = x₀ + x`, so nothing is divided by two and
the statement holds over every commutative ring. In degree three the rule fails by one quarter of
the cube of the step.
-/

noncomputable section

@[expose] public section

namespace Omega.Calculus

/-- A polynomial with coefficients in `A` in coordinates indexed by `I`. -/
inductive CoordinatePolynomial (A I : Type) where
  | const (c : A)
  | coordinate (i : I)
  | add (p q : CoordinatePolynomial A I)
  | mul (p q : CoordinatePolynomial A I)

namespace CoordinatePolynomial

variable {A I : Type} {rel : A → A → Prop} (r : CommRingOps A rel)

/-- The value of the polynomial at a point. -/
def value (p : CoordinatePolynomial A I) (x : I → A) : A :=
  CoordinatePolynomial.rec (fun c => c) x (fun _ _ a b => r.add a b) (fun _ _ a b => r.mul a b) p

/-- The derivative of the polynomial at the point `m`, applied to the step `d`. -/
def derivative (p : CoordinatePolynomial A I) (m d : I → A) : A :=
  CoordinatePolynomial.rec (fun _ => r.zero) d (fun _ _ a b => r.add a b)
    (fun p q a b => r.add (r.mul a (q.value r m)) (r.mul (p.value r m) b)) p

/-- The degree of the polynomial as written: sums take the maximum, products add. -/
def degree (p : CoordinatePolynomial A I) : Nat :=
  CoordinatePolynomial.rec (fun _ => Nat.zero) (fun _ => Nat.zero.succ)
    (fun _ _ a b => Nat.max a b) (fun _ _ a b => a.add b) p

/-- The point `m` is halfway between `x₀` and `x` in every coordinate. -/
def IsMidpoint (m x₀ x : I → A) : Prop := ∀ i, r.eqv (r.add (m i) (m i)) (r.add (x₀ i) (x i))

variable {r} (law : r.Laws)
include law

open Polynomial

private def one : Nat := Nat.zero.succ
private def two : Nat := one.succ

private def Constant (m x₀ x : I → A) (p : CoordinatePolynomial A I) : Prop :=
  And (r.eqv (p.value r x) (p.value r x₀))
    (And (r.eqv (p.value r m) (p.value r x₀))
      (r.eqv (p.derivative r m (fun i => r.sub (x i) (x₀ i))) r.zero))

private def Chain (m x₀ x : I → A) (p : CoordinatePolynomial A I) : Prop :=
  r.eqv (r.sub (p.value r x) (p.value r x₀))
    (p.derivative r m (fun i => r.sub (x i) (x₀ i)))

private def Affine (m x₀ x : I → A) (p : CoordinatePolynomial A I) : Prop :=
  And (r.eqv (r.add (p.value r m) (p.value r m)) (r.add (p.value r x₀) (p.value r x)))
    (Chain (r := r) m x₀ x p)

variable {m x₀ x : I → A}

private theorem affine_of_constant {p : CoordinatePolynomial A I}
    (h : Constant (r := r) m x₀ x p) : Affine (r := r) m x₀ x p :=
  And.intro (law.add_congr h.right.left (law.trans h.right.left (law.symm h.left)))
    (law.trans (law.sub_congr h.left (law.refl (p.value r x₀)))
      (law.trans (law.add_neg (p.value r x₀)) (law.symm h.right.right)))

private theorem constant_add {p q : CoordinatePolynomial A I}
    (h : Constant (r := r) m x₀ x p) (k : Constant (r := r) m x₀ x q) :
    Constant (r := r) m x₀ x (.add p q) :=
  And.intro (law.add_congr h.left k.left)
    (And.intro (law.add_congr h.right.left k.right.left)
      (law.trans (law.add_congr h.right.right k.right.right) (law.add_zero r.zero)))

private theorem constant_mul {p q : CoordinatePolynomial A I}
    (h : Constant (r := r) m x₀ x p) (k : Constant (r := r) m x₀ x q) :
    Constant (r := r) m x₀ x (.mul p q) :=
  And.intro (law.mul_congr h.left k.left)
    (And.intro (law.mul_congr h.right.left k.right.left)
      (law.trans (law.add_congr
        (law.trans (law.mul_congr h.right.right (law.refl (q.value r m)))
          (law.zero_mul (q.value r m)))
        (law.trans (law.mul_congr (law.refl (p.value r m)) k.right.right)
          (law.mul_zero (p.value r m)))) (law.add_zero r.zero)))

private theorem chain_add {p q : CoordinatePolynomial A I}
    (h : Chain (r := r) m x₀ x p) (k : Chain (r := r) m x₀ x q) :
    Chain (r := r) m x₀ x (.add p q) :=
  let vars := Variables.cons (p.value r x) (Variables.cons (p.value r x₀)
    (Variables.cons (q.value r x) (Variables.cons (q.value r x₀) (Variables.nil r))))
  law.trans (prove r law vars ((e0.add e2).sub (e1.add e3)) ((e0.sub e1).add (e2.sub e3)) rfl)
    (law.add_congr h k)

private theorem affine_add {p q : CoordinatePolynomial A I}
    (h : Affine (r := r) m x₀ x p) (k : Affine (r := r) m x₀ x q) :
    Affine (r := r) m x₀ x (.add p q) :=
  And.intro
    (law.trans (law.add_add_add_comm (p.value r m) (q.value r m) (p.value r m) (q.value r m))
      (law.trans (law.add_congr h.left k.left)
        (law.add_add_add_comm (p.value r x₀) (p.value r x) (q.value r x₀) (q.value r x))))
    (chain_add law h.right k.right)

private theorem chain_constant_mul {p q : CoordinatePolynomial A I}
    (h : Constant (r := r) m x₀ x p) (k : Chain (r := r) m x₀ x q) :
    Chain (r := r) m x₀ x (.mul p q) :=
  let c := p.value r x₀
  let b := q.value r x
  let b₀ := q.value r x₀
  let vars := Variables.cons c (Variables.cons b (Variables.cons b₀ (Variables.nil r)))
  have right := law.trans (law.add_congr
      (law.trans (law.mul_congr h.right.right (law.refl (q.value r m)))
        (law.zero_mul (q.value r m)))
      (law.mul_congr h.right.left (law.symm k))) (law.zero_add (r.mul c (r.sub b b₀)))
  law.trans (law.sub_congr (law.mul_congr h.left (law.refl b)) (law.refl (r.mul c b₀)))
    (law.trans (prove r law vars ((e0.mul e1).sub (e0.mul e2)) (e0.mul (e1.sub e2)) rfl)
      (law.symm right))

private theorem mul_comm_value (p q : CoordinatePolynomial A I) (y : I → A) :
    r.eqv (value r (.mul p q) y) (value r (.mul q p) y) :=
  law.mul_comm (p.value r y) (q.value r y)

private theorem derivative_mul_comm (p q : CoordinatePolynomial A I) (y d : I → A) :
    r.eqv (derivative r (.mul p q) y d) (derivative r (.mul q p) y d) :=
  let u := p.derivative r y d
  let v := q.derivative r y d
  let a := p.value r y
  let b := q.value r y
  law.trans (law.add_comm (r.mul u b) (r.mul a v))
    (law.add_congr (law.mul_comm a v) (law.mul_comm u b))

private theorem chain_mul_comm {p q : CoordinatePolynomial A I}
    (h : Chain (r := r) m x₀ x (.mul p q)) : Chain (r := r) m x₀ x (.mul q p) :=
  law.trans (law.sub_congr (mul_comm_value law q p x) (mul_comm_value law q p x₀))
    (law.trans h (derivative_mul_comm law p q m (fun i => r.sub (x i) (x₀ i))))

private theorem affine_constant_mul {p q : CoordinatePolynomial A I}
    (h : Constant (r := r) m x₀ x p) (k : Affine (r := r) m x₀ x q) :
    Affine (r := r) m x₀ x (.mul p q) :=
  let c := p.value r x₀
  let b := q.value r m
  have double := law.mul_congr h.right.left (law.refl b)
  And.intro
    (law.trans (law.add_congr double double)
      (law.trans (law.symm (law.mul_add c b b))
        (law.trans (law.mul_congr (law.refl c) k.left)
          (law.trans (law.mul_add c (q.value r x₀) (q.value r x))
            (law.add_congr (law.refl (r.mul c (q.value r x₀)))
              (law.mul_congr (law.symm h.left) (law.refl (q.value r x))))))))
    (chain_constant_mul law h k.right)

private theorem affine_mul_comm {p q : CoordinatePolynomial A I}
    (h : Affine (r := r) m x₀ x (.mul p q)) : Affine (r := r) m x₀ x (.mul q p) :=
  let swap (y : I → A) := mul_comm_value law p q y
  And.intro (law.trans (law.add_congr (law.symm (swap m)) (law.symm (swap m)))
      (law.trans h.left (law.add_congr (swap x₀) (swap x))))
    (chain_mul_comm law h.right)

/-- The product of two factors that take the mean of their end values at the midpoint. -/
private theorem chain_affine_mul {p q : CoordinatePolynomial A I}
    (h : Affine (r := r) m x₀ x p) (k : Affine (r := r) m x₀ x q) :
    Chain (r := r) m x₀ x (.mul p q) :=
  let a₀ := p.value r x₀
  let α := p.value r m
  let b₀ := q.value r x₀
  let β := q.value r m
  have far {u v w : A} (e : r.eqv (r.add u u) (r.add v w)) : r.eqv w (r.sub (r.add u u) v) :=
    let vars := Variables.cons v (Variables.cons w (Variables.nil r))
    law.trans (prove r law vars e1 ((e0.add e1).sub e0) rfl)
      (law.sub_congr (law.symm e) (law.refl v))
  have ha := far h.left
  have hb := far k.left
  let vars := Variables.cons α (Variables.cons a₀ (Variables.cons β (Variables.cons b₀
    (Variables.nil r))))
  let a' := (e0.add e0).sub e1
  let b' := (e2.add e2).sub e3
  law.trans (law.sub_congr (law.mul_congr ha hb) (law.refl (r.mul a₀ b₀)))
    (law.trans (prove r law vars ((a'.mul b').sub (e1.mul e3))
        (((a'.sub e1).mul e2).add (e0.mul (b'.sub e3))) rfl)
      (law.symm (law.add_congr
        (law.mul_congr (law.trans (law.symm h.right) (law.sub_congr ha (law.refl a₀)))
          (law.refl β))
        (law.mul_congr (law.refl α)
          (law.trans (law.symm k.right) (law.sub_congr hb (law.refl b₀)))))))

omit law in
private theorem split_one {a b : Nat} (h : Nat.le (a.add b) one) :
    Or (And (Nat.le a Nat.zero) (Nat.le b one)) (And (Nat.le a one) (Nat.le b Nat.zero)) :=
  (Nat.rec (motive := fun a => Nat.le (a.add b) one →
      Or (And (Nat.le a Nat.zero) (Nat.le b one)) (And (Nat.le a one) (Nat.le b Nat.zero)))
    (fun h => Or.inl (And.intro (Nat.le_refl Nat.zero) (Nat.le_of_add_left_le h)))
    (fun k _ h =>
      have less : Nat.le (k.add b) Nat.zero := Nat.le_of_succ_le_succ
        (Eq.subst (motive := fun n => Nat.le n one) (Nat.succ_add k b) h)
      Or.inr (And.intro (Nat.succ_le_succ (Nat.le_of_add_right_le less))
        (Nat.le_of_add_left_le less))) a) h

omit law in
private theorem split_two {a b : Nat} (h : Nat.le (a.add b) two) :
    Or (And (Nat.le a Nat.zero) (Nat.le b two))
      (Or (And (Nat.le a one) (Nat.le b one)) (And (Nat.le a two) (Nat.le b Nat.zero))) :=
  (Nat.rec (motive := fun a => Nat.le (a.add b) two →
      Or (And (Nat.le a Nat.zero) (Nat.le b two))
        (Or (And (Nat.le a one) (Nat.le b one)) (And (Nat.le a two) (Nat.le b Nat.zero))))
    (fun h => Or.inl (And.intro (Nat.le_refl Nat.zero) (Nat.le_of_add_left_le h)))
    (fun k _ h =>
      have less : Nat.le (k.add b) one := Nat.le_of_succ_le_succ
        (Eq.subst (motive := fun n => Nat.le n two) (Nat.succ_add k b) h)
      (split_one less).elim
        (fun c => Or.inr (Or.inl (And.intro (Nat.succ_le_succ c.left) c.right)))
        (fun c => Or.inr (Or.inr (And.intro (Nat.succ_le_succ c.left) c.right)))) a) h

private def Graded (m x₀ x : I → A) (p : CoordinatePolynomial A I) : Prop :=
  And (Nat.le p.degree Nat.zero → Constant (r := r) m x₀ x p)
    (And (Nat.le p.degree one → Affine (r := r) m x₀ x p)
      (Nat.le p.degree two → Chain (r := r) m x₀ x p))

private theorem graded (h : IsMidpoint r m x₀ x) (p : CoordinatePolynomial A I) :
    Graded (r := r) m x₀ x p :=
  CoordinatePolynomial.rec (motive := Graded (r := r) m x₀ x)
    (fun c =>
      have flat : Constant (r := r) m x₀ x (.const c) :=
        And.intro (law.refl c) (And.intro (law.refl c) (law.refl r.zero))
      have aff := affine_of_constant law flat
      And.intro (fun _ => flat) (And.intro (fun _ => aff) (fun _ => aff.right)))
    (fun i =>
      have aff : Affine (r := r) m x₀ x (.coordinate i) :=
        And.intro (h i) (law.refl (r.sub (x i) (x₀ i)))
      And.intro (fun e => False.elim (Nat.not_succ_le_zero Nat.zero e))
        (And.intro (fun _ => aff) (fun _ => aff.right)))
    (fun p q hp hq =>
      let left {n : Nat} (e : Nat.le (Nat.max p.degree q.degree) n) : Nat.le p.degree n :=
        Nat.le_trans (Nat.le_max_left p.degree q.degree) e
      let right {n : Nat} (e : Nat.le (Nat.max p.degree q.degree) n) : Nat.le q.degree n :=
        Nat.le_trans (Nat.le_max_right p.degree q.degree) e
      And.intro (fun e => constant_add law (hp.left (left e)) (hq.left (right e)))
        (And.intro
          (fun e => affine_add law (hp.right.left (left e)) (hq.right.left (right e)))
          (fun e => chain_add law (hp.right.right (left e)) (hq.right.right (right e)))))
    (fun _ _ hp hq =>
      And.intro
        (fun e => constant_mul law (hp.left (Nat.le_of_add_right_le e))
          (hq.left (Nat.le_of_add_left_le e)))
        (And.intro
          (fun e => (split_one e).elim
            (fun c => affine_constant_mul law (hp.left c.left) (hq.right.left c.right))
            (fun c => affine_mul_comm law
              (affine_constant_mul law (hq.left c.right) (hp.right.left c.left))))
          (fun e => (split_two e).elim
            (fun c => chain_constant_mul law (hp.left c.left) (hq.right.right c.right))
            (fun c => c.elim
              (fun c => chain_affine_mul law (hp.right.left c.left) (hq.right.left c.right))
              (fun c => chain_mul_comm law
                (chain_constant_mul law (hq.left c.right) (hp.right.right c.left)))))))
    p

/-- For a polynomial `F` of degree at most two in any number of coordinates over any commutative
ring, and any `m` with `m + m = x₀ + x`, one has `F(x) - F(x₀) = DF_m(x - x₀)`. -/
theorem midpoint_chain_rule (p : CoordinatePolynomial A I)
    (degree : Nat.le p.degree Nat.zero.succ.succ)
    (h : IsMidpoint r m x₀ x) :
    r.eqv (r.sub (p.value r x) (p.value r x₀))
      (p.derivative r m (fun i => r.sub (x i) (x₀ i))) :=
  (graded law h p).right.right degree

/-- The cube of one coordinate. -/
def cube (i : I) : CoordinatePolynomial A I :=
  .mul (.mul (.coordinate i) (.coordinate i)) (.coordinate i)

/-- For the cube of a coordinate, four times the defect of the midpoint chain rule is the cube of
the step in that coordinate. -/
theorem four_mul_cube_defect (i : I) (h : IsMidpoint r m x₀ x) :
    let F : CoordinatePolynomial A I := cube i
    let d := fun i => r.sub (x i) (x₀ i)
    r.eqv (r.mul (r.mul r.two r.two)
        (r.sub (r.sub (F.value r x) (F.value r x₀)) (F.derivative r m d)))
      (r.mul (r.mul (d i) (d i)) (d i)) :=
  let vars := Variables.cons (m i) (Variables.cons (x₀ i) (Variables.nil r))
  let far := (e0.add e0).sub e1
  let step := far.sub e1
  let four := (Expr.one.add .one).mul (Expr.one.add .one)
  let power (u : Expr) := (u.mul u).mul u
  let vars' := Variables.cons (x₀ i) (Variables.cons (x i) (Variables.nil r))
  have hx : r.eqv (x i) (r.sub (r.add (m i) (m i)) (x₀ i)) :=
    law.trans (prove r law vars' e1 ((e0.add e1).sub e0) rfl)
      (law.sub_congr (law.symm (h i)) (law.refl (x₀ i)))
  have hd := law.sub_congr hx (law.refl (x₀ i))
  have cubes {u v : A} (k : r.eqv u v) : r.eqv (r.mul (r.mul u u) u) (r.mul (r.mul v v) v) :=
    law.mul_congr (law.mul_congr k k) k
  have mid := law.refl (m i)
  law.trans
    (law.mul_congr (law.refl (r.mul r.two r.two))
      (law.sub_congr (law.sub_congr (cubes hx) (law.refl _))
        (law.add_congr
          (law.mul_congr (law.add_congr (law.mul_congr hd mid) (law.mul_congr mid hd)) mid)
          (law.mul_congr (law.refl (r.mul (m i) (m i))) hd))))
    (law.trans
      (prove r law vars
        (four.mul (((power far).sub (power e1)).sub
          ((((step.mul e0).add (e0.mul step)).mul e0).add ((e0.mul e0).mul step))))
        (power step) rfl)
      (law.symm (cubes hd)))

/-- When `h` is one half, the defect of the midpoint chain rule for the cube of a coordinate is
exactly one quarter of the cube of the step in that coordinate. -/
theorem cube_defect {half : A} (hHalf : r.eqv (r.add half half) r.one) (i : I)
    (h : IsMidpoint r m x₀ x) :
    let F : CoordinatePolynomial A I := cube i
    let d := fun i => r.sub (x i) (x₀ i)
    r.eqv (r.sub (r.sub (F.value r x) (F.value r x₀)) (F.derivative r m d))
      (r.mul (r.mul half half) (r.mul (r.mul (d i) (d i)) (d i))) :=
  let F : CoordinatePolynomial A I := cube i
  let d := fun i => r.sub (x i) (x₀ i)
  let defect := r.sub (r.sub (F.value r x) (F.value r x₀)) (F.derivative r m d)
  let vars := Variables.cons half (Variables.cons defect (Variables.nil r))
  let s := e0.add e0
  let t := Expr.one.add .one
  law.trans (law.symm (law.one_mul defect))
    (law.trans (law.mul_congr (law.symm (law.trans (law.mul_congr hHalf hHalf)
        (law.mul_one r.one))) (law.refl defect))
      (law.trans (prove r law vars ((s.mul s).mul e1)
          ((e0.mul e0).mul ((t.mul t).mul e1)) rfl)
        (law.mul_congr (law.refl (r.mul half half)) (four_mul_cube_defect law i h))))

omit law

open FiniteRatio (Equivalent)

private theorem four_ne_zero :
    Not (Equivalent (rationalRing.mul rationalRing.two rationalRing.two) FiniteRatio.zero) :=
  have two : FiniteRatio.Lt FiniteRatio.zero rationalRing.two :=
    FiniteRatio.lt_of_lt_of_le FiniteRatio.zero_lt_one
      (FiniteRatio.le_of_lt (FiniteRatio.lt_add_of_pos FiniteRatio.zero_lt_one FiniteRatio.one))
  FiniteRatio.ne_zero_of_pos (FiniteRatio.mul_pos two two)

/-- Over the finite ratios the midpoint chain rule for the cube of a coordinate holds only for a
step that leaves that coordinate unchanged, so the degree bound two cannot be raised. -/
theorem cube_chain_iff (i : I) {m x₀ x : I → FiniteRatio}
    (h : IsMidpoint rationalRing m x₀ x) :
    let F : CoordinatePolynomial FiniteRatio I := cube i
    Iff (Equivalent ((F.value rationalRing x).sub (F.value rationalRing x₀))
        (F.derivative rationalRing m (fun i => (x i).sub (x₀ i))))
      (Equivalent (x i) (x₀ i)) :=
  let law := rationalRingLaws
  let F : CoordinatePolynomial FiniteRatio I := cube i
  let d := (x i).sub (x₀ i)
  let D := F.derivative rationalRing m (fun i => (x i).sub (x₀ i))
  let change := (F.value rationalRing x).sub (F.value rationalRing x₀)
  let four := rationalRing.mul rationalRing.two rationalRing.two
  have defect : Equivalent (four.mul (change.sub D)) ((d.mul d).mul d) :=
    four_mul_cube_defect law i h
  have cancel {a b : FiniteRatio} (z : Equivalent (a.sub b) FiniteRatio.zero) :
      Equivalent a b :=
    law.trans (law.symm (FiniteRatio.sub_add_cancel a b))
      (law.trans (law.add_congr z (law.refl b)) (law.zero_add b))
  Iff.intro
    (fun e =>
      have zero : Equivalent (change.sub D) FiniteRatio.zero :=
        law.trans (law.sub_congr e (law.refl D)) (law.add_neg D)
      have product := law.trans (law.symm defect)
        (law.trans (law.mul_congr (law.refl four) zero) (law.mul_zero four))
      cancel ((FiniteRatio.mul_eq_zero_iff.mp product).elim
        (fun s => (FiniteRatio.mul_eq_zero_iff.mp s).elim (fun t => t) (fun t => t))
        (fun t => t)))
    (fun e =>
      have step : Equivalent d FiniteRatio.zero :=
        law.trans (law.sub_congr e (law.refl (x₀ i))) (law.add_neg (x₀ i))
      have scaled : Equivalent (four.mul (change.sub D)) FiniteRatio.zero :=
        law.trans defect (law.trans (law.mul_congr (law.refl (d.mul d)) step)
          (law.mul_zero (d.mul d)))
      cancel ((FiniteRatio.mul_eq_zero_iff.mp scaled).elim
        (fun z => False.elim (four_ne_zero z)) (fun z => z)))

end CoordinatePolynomial
end Omega.Calculus
