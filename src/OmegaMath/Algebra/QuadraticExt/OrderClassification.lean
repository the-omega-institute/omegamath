/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.QuadraticExt.IntegralTrace

/-!
Omega original.

Elements of finite order in a quadratic algebra over a commutative ring without additive torsion in
which the integers are integrally closed. The possible orders are 1, 2, 3, 4 and 6, and they are
read from the norm and the trace.
-/

noncomputable section

@[expose] public section

namespace Omega.QuadPoly

open Polynomial

section Growth

variable {B : Type} {relB : B → B → Prop} {s : CommRingOps B relB} (law : s.Laws)
include law

private theorem nat_add (m n : Nat) :
    s.eqv (s.natCast (m.add n)) (s.add (s.natCast m) (s.natCast n)) :=
  law.intCast_add (Int.ofNat m) (Int.ofNat n)

private theorem nat_mul (m n : Nat) :
    s.eqv (s.natCast (m.mul n)) (s.mul (s.natCast m) (s.natCast n)) :=
  law.intCast_mul (Int.ofNat m) (Int.ofNat n)

/-- If `z² = tz - 1` for an integer `t` of value at least two, every positive power of `z` is
`uz - v` with natural numbers `v < u`. -/
private theorem growth {z : B} {j : Nat}
    (h : s.eqv (s.mul z z) (s.sub (s.mul (s.natCast j.succ.succ) z) s.one)) (k : Nat) :
    Exists fun v : Nat => Exists fun d : Nat => s.eqv (s.powNat z k.succ)
      (s.sub (s.mul (s.natCast (v.add d).succ) z) (s.natCast v)) :=
  Nat.rec (motive := fun k => Exists fun v : Nat => Exists fun d : Nat =>
      s.eqv (s.powNat z k.succ) (s.sub (s.mul (s.natCast (v.add d).succ) z) (s.natCast v)))
    (Exists.intro Nat.zero (Exists.intro Nat.zero
      (prove s law (.cons z (.nil s)) (e0.mul .one)
        (((Expr.zero.add .one).mul e0).sub .zero) rfl)))
    (fun k ih => ih.elim fun v ih => ih.elim fun d hk =>
      let u := (v.add d).succ
      let d' := d.add (j.mul u)
      let U := s.natCast u
      let V := s.natCast v
      let D := s.natCast d
      let J := s.natCast j
      let vars : Variables B := .cons z (.cons J (.cons U (.cons V (.cons D
        (.cons (s.powNat z k.succ) (.nil s))))))
      let t := (e1.add .one).add .one
      let mid := (e2.mul ((t.mul e0).sub .one)).sub (e3.mul e0)
      have hu : s.eqv U (s.add (s.add V D) s.one) :=
        law.add_congr (nat_add law v d) (law.refl s.one)
      have hd : s.eqv (s.natCast (u.add d').succ)
          (s.add (s.add U (s.add D (s.mul J U))) s.one) :=
        law.add_congr (law.trans (nat_add law u d') (law.add_congr (law.refl U)
          (law.trans (nat_add law d (j.mul u))
            (law.add_congr (law.refl D) (nat_mul law j u))))) (law.refl s.one)
      Exists.intro u (Exists.intro d'
        (law.trans (proveOf₂ law vars (e0.mul e5) mid e0 e5 ((e2.mul e0).sub e3) e2
            (e0.mul e0) ((t.mul e0).sub .one) hk h rfl)
          (law.trans (proveOf law vars mid
              ((((e2.add (e4.add (e1.mul e2))).add .one).mul e0).sub e2) e0 e2
              ((e3.add e4).add .one) hu rfl)
            (law.sub_congr (law.mul_congr (law.symm hd) (law.refl z)) (law.refl U)))))) k

end Growth

variable {A : Type} {rel : A → A → Prop} {b c : A} {r : CommRingOps A rel}

section Powers

variable (law : r.Laws)
include law

/-- Every element is a root of its characteristic polynomial `X² - tX + n`. -/
private theorem square_eq {z : QuadPoly A b c} {t n : A} (ht : r.eqv (trace r z) t)
    (hn : r.eqv (norm r z) n) :
    Equivalent r (mul r z z) (sub r (scale r t z) (ofScalar r n)) :=
  let vars : Variables A :=
    .cons b (.cons c (.cons z.scalar (.cons z.linear (.cons t (.cons n (.nil r))))))
  let tr := (e2.add e2).add (e0.mul e3)
  let nr := (e2.square.add (e0.mul (e2.mul e3))).sub (e1.mul e3.square)
  And.intro
    (proveOf₂ law vars ((e2.mul e2).add (e1.mul (e3.mul e3))) ((e4.mul e2).sub e5)
      e2 tr e4 (Expr.neg .one) nr e5 ht hn rfl)
    (proveOf law vars (((e2.mul e3).add (e3.mul e2)).add (e0.mul (e3.mul e3)))
      ((e4.mul e3).sub .zero) e3 tr e4 ht rfl)

private theorem scale_zero (z : QuadPoly A b c) : Equivalent r (scale r r.zero z) (zero r) :=
  And.intro (law.zero_mul z.scalar) (law.zero_mul z.linear)

private theorem scale_one (z : QuadPoly A b c) : Equivalent r (scale r r.one z) z :=
  And.intro (law.one_mul z.scalar) (law.one_mul z.linear)

private theorem scale_neg_one (z : QuadPoly A b c) :
    Equivalent r (scale r (r.neg r.one) z) (neg r z) :=
  have flip (x : A) : r.eqv (r.mul (r.neg r.one) x) (r.neg x) :=
    law.trans (law.neg_mul r.one x) (law.neg_congr (law.one_mul x))
  And.intro (flip z.scalar) (flip z.linear)

private theorem scalar_neg_one :
    Equivalent r (ofScalar (b := b) (c := c) r (r.neg r.one)) (neg r (one r)) :=
  And.intro (law.refl (r.neg r.one)) (law.symm law.neg_zero)

/-- The integer `n` as a quadratic element is the scalar `n`. -/
private theorem natCast_scalar (n : Nat) :
    Equivalent r ((ring (b := b) (c := c) r).natCast n) (ofScalar r (r.natCast n)) :=
  Nat.rec (motive := fun n =>
      Equivalent r ((ring (b := b) (c := c) r).natCast n) (ofScalar r (r.natCast n)))
    (refl law (zero r))
    (fun _ ih => And.intro (law.add_congr ih.left (law.refl r.one))
      (law.trans (law.add_congr ih.right (law.refl r.zero)) (law.add_zero r.zero))) n

private theorem scale_eq_mul (a : A) (z : QuadPoly A b c) :
    Equivalent r (scale r a z) (mul r (ofScalar r a) z) :=
  let vars : Variables A :=
    .cons b (.cons c (.cons a (.cons z.scalar (.cons z.linear (.nil r)))))
  And.intro
    (prove r law vars (e2.mul e3) ((e2.mul e3).add (e1.mul (Expr.zero.mul e4))) rfl)
    (prove r law vars (e2.mul e4)
      (((e2.mul e4).add (Expr.zero.mul e3)).add (e0.mul (Expr.zero.mul e4))) rfl)

/-- A norm-one element whose trace is an integer at least two is one as soon as a positive power
is one. -/
private theorem one_of_large_trace (free : r.TorsionFree) {z : QuadPoly A b c} {j k : Nat}
    (ht : r.eqv (trace r z) (r.natCast j.succ.succ)) (hn : r.eqv (norm r z) r.one)
    (h : Equivalent r (pow r z k.succ) (one r)) : Equivalent r z (one r) :=
  let L := ringLaws (b := b) (c := c) law
  let S := ring (b := b) (c := c) r
  let J := r.natCast j
  have relation : Equivalent r (mul r z z) (sub r (mul r (S.natCast j.succ.succ) z) (one r)) :=
    trans law (square_eq law ht hn)
      (L.sub_congr (trans law (scale_eq_mul law (r.natCast j.succ.succ) z)
        (mul_congr law (symm law (natCast_scalar law j.succ.succ)) (refl law z)))
        (refl law (one r)))
  have positive (n : Nat) {x : A} (e : r.eqv (r.mul (r.natCast n.succ) x) r.zero) :
      r.eqv x r.zero := free (Int.ofNat n.succ) x (Int.ofNat_succ_ne_zero n) e
  have hy : r.eqv z.linear r.zero :=
    (growth L relation k).elim fun v g => g.elim fun d g =>
      let U := r.natCast (v.add d).succ
      have expanded : Equivalent r (one r) (sub r (scale r U z) (ofScalar r (r.natCast v))) :=
        trans law (symm law h) (trans law g
          (L.sub_congr (trans law (mul_congr law (natCast_scalar law (v.add d).succ) (refl law z))
            (symm law (scale_eq_mul law U z))) (natCast_scalar law v)))
      positive (v.add d) (law.trans (prove r law (.cons U (.cons z.linear (.nil r)))
        (e0.mul e1) ((e0.mul e1).sub .zero) rfl) (law.symm expanded.right))
  let vars : Variables A := .cons b (.cons c (.cons z.scalar (.cons z.linear (.cons J (.nil r)))))
  let t := (e4.add .one).add .one
  have double : r.eqv (r.add z.scalar z.scalar) (r.natCast j.succ.succ) :=
    proveOf₂ law vars (e2.add e2) t .one ((e2.add e2).add (e0.mul e3)) t e0.neg e3 .zero ht hy rfl
  have squared : r.eqv (r.mul z.scalar z.scalar) r.one :=
    proveOf₂ law vars (e2.mul e2) .one .one
      ((e2.square.add (e0.mul (e2.mul e3))).sub (e1.mul e3.square)) .one
      ((e1.mul e3).sub (e0.mul e2)) e3 .zero hn hy rfl
  let four := (t.add .one).add .one
  have hj : r.eqv J r.zero := positive j.succ.succ.succ
    (proveOf₂ law vars (four.mul e4) .zero (t.add (e2.add e2)).neg (e2.add e2) t
      Expr.two.square (e2.mul e2) .one double squared rfl)
  have hx : r.eqv (r.sub z.scalar r.one) r.zero := positive Nat.one
    (proveOf₂ law vars (((Expr.zero.add .one).add .one).mul (e2.sub .one)) .zero .one
      (e2.add e2) t .one e4 .zero double hj rfl)
  And.intro (law.sub_eq_zero_iff.mp hx) hy

private theorem pow_square (z : QuadPoly A b c) (n : Nat) :
    Equivalent r (pow r (mul r z z) n) (mul r (pow r z n) (pow r z n)) :=
  let L := ringLaws (b := b) (c := c) law
  Nat.rec (motive := fun n =>
      Equivalent r (pow r (mul r z z) n) (mul r (pow r z n) (pow r z n)))
    (symm law (mul_one law (one r)))
    (fun n ih => trans law (mul_congr law (refl law (mul r z z)) ih)
      (prove (ring r) L (.cons z (.cons (pow r z n) (.nil (ring r))))
        ((e0.mul e0).mul (e1.mul e1)) ((e0.mul e1).mul (e0.mul e1)) rfl)) n

private theorem square_pow_eq_one {z : QuadPoly A b c} {k : Nat}
    (h : Equivalent r (pow r z k) (one r)) : Equivalent r (pow r (mul r z z) k) (one r) :=
  trans law (pow_square law z k) (trans law (mul_congr law h h) (mul_one law (one r)))

/-- The trace of a negative is the negative of the trace. -/
theorem trace_neg (z : QuadPoly A b c) :
    r.eqv (trace r (neg r z)) (r.neg (trace r z)) :=
  prove r law (.cons b (.cons z.scalar (.cons z.linear (.nil r))))
    ((e1.neg.add e1.neg).add (e0.mul e2.neg)) ((e1.add e1).add (e0.mul e2)).neg rfl

/-- An element and its negative have the same norm. -/
theorem norm_neg (z : QuadPoly A b c) : r.eqv (norm r (neg r z)) (norm r z) :=
  prove r law (.cons b (.cons c (.cons z.scalar (.cons z.linear (.nil r)))))
    ((e2.neg.square.add (e0.mul (e2.neg.mul e3.neg))).sub (e1.mul e3.neg.square))
    ((e2.square.add (e0.mul (e2.mul e3))).sub (e1.mul e3.square)) rfl

/-- A norm-one element of finite order with integral trace is `1`, `-1`, or has trace `-1`, `0`
or `1`. -/
private theorem cases_of_norm_one (free : r.TorsionFree) {z : QuadPoly A b c} {t : Int} {k : Nat}
    (ht : r.eqv (trace r z) (r.intCast t)) (hn : r.eqv (norm r z) r.one)
    (h : Equivalent r (pow r z k.succ) (one r)) :
    Or (Equivalent r z (one r)) (Or (Equivalent r z (neg r (one r)))
      (Or (r.eqv (trace r z) (r.neg r.one))
        (Or (r.eqv (trace r z) r.zero) (r.eqv (trace r z) r.one)))) :=
  let L := ringLaws (b := b) (c := c) law
  Int.rec (motive := fun t => r.eqv (trace r z) (r.intCast t) →
      Or (Equivalent r z (one r)) (Or (Equivalent r z (neg r (one r)))
        (Or (r.eqv (trace r z) (r.neg r.one))
          (Or (r.eqv (trace r z) r.zero) (r.eqv (trace r z) r.one)))))
    (fun n => Nat.rec (fun e => Or.inr (Or.inr (Or.inr (Or.inl e))))
      (fun n _ => Nat.rec
        (fun e => Or.inr (Or.inr (Or.inr (Or.inr (law.trans e law.intCast_one)))))
        (fun _ _ e => Or.inl (one_of_large_trace law free e hn h)) n) n)
    (fun n => Nat.rec
      (fun e => Or.inr (Or.inr (Or.inl (law.trans e (law.neg_congr law.intCast_one)))))
      (fun j _ e =>
        let w := neg r z
        have hw : Equivalent r (pow r w (k.succ.add k.succ)) (one r) :=
          trans law (pow_add law w k.succ k.succ)
            (trans law (symm law (pow_square law w k.succ))
              (trans law ((ringLaws law).powNat_congr
                  (trans law (L.neg_mul z w) (trans law (neg_congr law (L.mul_neg z z))
                    (L.neg_neg (mul r z z)))) k.succ)
                (square_pow_eq_one law h)))
        have hw1 := one_of_large_trace law free (z := w) (j := j) (k := k.succ.add k)
          (law.trans (trace_neg law z) (law.trans (law.neg_congr e)
            (law.neg_neg (r.natCast j.succ.succ))))
          (law.trans (norm_neg law z) hn) hw
        Or.inr (Or.inl (trans law (symm law (L.neg_neg z)) (neg_congr law hw1)))) n) t ht

/-- An element of norm `-1` with integral trace that has finite order has trace zero, unless it
is one. -/
private theorem cases_of_norm_neg_one (free : r.TorsionFree) {z : QuadPoly A b c} {t : Int}
    {k : Nat} (ht : r.eqv (trace r z) (r.intCast t)) (hn : r.eqv (norm r z) (r.neg r.one))
    (h : Equivalent r (pow r z k.succ) (one r)) :
    Or (Equivalent r z (one r)) (r.eqv (trace r z) r.zero) :=
  let w := mul r z z
  let T := trace r z
  let N := norm r z
  let m := t.natAbs.mul t.natAbs
  have square : r.eqv (r.natCast m) (r.mul T T) :=
    law.trans (Eq.subst (motive := fun t' => r.eqv (r.intCast (Int.ofNat m)) (r.intCast t'))
        Int.natAbs_mul_self (law.refl _))
      (law.trans (law.intCast_mul t t) (law.symm (law.mul_congr ht ht)))
  have traces : r.eqv (trace r w) (r.natCast m.succ.succ) :=
    law.trans (trace_congr law (square_eq law (law.refl T) (law.refl N)))
      (law.trans
        (prove r law (.cons b (.cons z.scalar (.cons z.linear (.cons T (.cons N (.nil r))))))
          ((((e3.mul e1).sub e4).add ((e3.mul e1).sub e4)).add (e0.mul ((e3.mul e2).sub .zero)))
          ((e3.mul ((e1.add e1).add (e0.mul e2))).sub (Expr.two.mul e4)) rfl)
        (law.trans (law.sub_congr (law.symm square) (law.mul_congr (law.refl r.two) hn))
          (prove r law (.cons (r.natCast m) (.nil r)) (e0.sub (Expr.two.mul (Expr.neg .one)))
            ((e0.add .one).add .one) rfl)))
  have norms : r.eqv (norm r w) r.one :=
    law.trans (norm_mul law z z) (law.trans (law.mul_congr hn hn)
      (prove r law (.nil r) ((Expr.neg .one).mul (Expr.neg .one)) .one rfl))
  have hw := one_of_large_trace law free (z := w) traces norms (square_pow_eq_one law h)
  have expanded := trans law (symm law (square_eq law ht hn)) hw
  let I := r.intCast t
  let vars : Variables A := .cons I (.cons z.scalar (.cons z.linear (.nil r)))
  have hx : r.eqv (r.mul I z.scalar) r.zero :=
    proveOf law vars (e0.mul e1) .zero .one ((e0.mul e1).sub (Expr.neg .one)) .one
      expanded.left rfl
  have hy : r.eqv (r.mul I z.linear) r.zero :=
    proveOf law vars (e0.mul e2) .zero .one ((e0.mul e2).sub .zero) .zero expanded.right rfl
  (Int.eq_zero_or_ne_zero t).elim
    (fun e => Or.inr (Eq.subst (motive := fun t => r.eqv T (r.intCast t)) e ht))
    (fun e =>
      have x0 := free t z.scalar e hx
      have y0 := free t z.linear e hy
      have collapse : r.eqv r.one r.zero :=
        law.trans (law.symm (law.neg_neg r.one)) (law.trans (law.neg_congr
          (law.trans (law.symm hn) (law.trans (norm_congr law (w := zero r) (And.intro x0 y0))
            (prove r law (.cons b (.cons c (.nil r)))
              ((Expr.zero.square.add (e0.mul (Expr.zero.mul .zero))).sub (e1.mul Expr.zero.square))
              .zero rfl)))) law.neg_zero)
      Or.inl (And.intro (law.trans x0 (law.symm collapse)) y0))

end Powers

section Orders

variable (law : r.Laws) (closed : r.IntegersClosed)
include law closed

private theorem two_ne_zero : Not (r.eqv r.two r.zero) := fun h =>
  Int.ofNat_succ_ne_zero Nat.one
    (closed.eq_zero (law.trans (law.add_congr law.intCast_one (law.refl r.one)) h))

private theorem three_ne_zero : Not (r.eqv (r.add r.two r.one) r.zero) := fun h =>
  Int.ofNat_succ_ne_zero Nat.one.succ
    (closed.eq_zero (law.trans (law.add_congr
      (law.add_congr law.intCast_one (law.refl r.one)) (law.refl r.one)) h))

omit closed in
private theorem trace_of_one {z : QuadPoly A b c} (h : Equivalent r z (one r)) :
    r.eqv (trace r z) r.two := law.trans (trace_congr law h) (trace_one law)

omit closed in
private theorem trace_of_neg_one {z : QuadPoly A b c}
    (h : Equivalent r z (neg r (one r))) : r.eqv (trace r z) (r.neg r.two) :=
  law.trans (trace_congr law h) (law.trans (trace_neg law (one r))
    (law.neg_congr (trace_one law)))

omit law closed in
private theorem bound_one {z : QuadPoly A b c} :
    ∀ m, Nat.lt Nat.zero m → Equivalent r (pow r z m) (one r) → Nat.le 1 m := fun _ hm _ => hm

omit closed in
private theorem order_of_one {z : QuadPoly A b c} (h : Equivalent r z (one r)) :
    (ring r).HasOrder z 1 :=
  And.intro (Nat.succ_pos Nat.zero) (And.intro (trans law (mul_one law z) h) bound_one)

private theorem order_of_neg_one {z : QuadPoly A b c} (h : Equivalent r z (neg r (one r))) :
    (ring r).HasOrder z 2 :=
  let L := ringLaws (b := b) (c := c) law
  And.intro (Nat.succ_pos Nat.one) (And.intro
    (proveOf L (.cons z (.nil (ring r))) (e0.mul (e0.mul .one)) .one (e0.sub .one) e0
      (Expr.neg .one) h rfl)
    (CommRingOps.order_bound_succ (r := ring r) bound_one (fun e =>
      two_ne_zero law closed (proveOf₂ law (.cons z.scalar (.nil r)) .two .zero (Expr.neg .one)
        e0 .one .one e0 (Expr.neg .one) (trans law (symm law (mul_one law z)) e).left
        h.left rfl))))

private theorem order_two {z : QuadPoly A b c} (hn : r.eqv (norm r z) (r.neg r.one))
    (ht : r.eqv (trace r z) r.zero) : (ring r).HasOrder z 2 :=
  let L := ringLaws (b := b) (c := c) law
  have square : Equivalent r (mul r z z) (one r) :=
    trans law (square_eq law ht hn) (trans law
      (L.sub_congr (scale_zero law z) (scalar_neg_one law))
      (prove (ring r) L (.nil (ring r)) (Expr.zero.sub (Expr.neg .one)) .one rfl))
  And.intro (Nat.succ_pos Nat.one) (And.intro
    (trans law (mul_congr law (refl law z) (mul_one law z)) square)
    (CommRingOps.order_bound_succ (r := ring r) bound_one (fun e =>
      two_ne_zero law closed (law.trans (law.symm (trace_of_one law
        (trans law (symm law (mul_one law z)) e))) ht))))

private theorem order_three {z : QuadPoly A b c} (hn : r.eqv (norm r z) r.one)
    (ht : r.eqv (trace r z) (r.neg r.one)) : (ring r).HasOrder z 3 :=
  let L := ringLaws (b := b) (c := c) law
  let vars : Variables (QuadPoly A b c) := .cons z (.nil (ring r))
  have square : Equivalent r (mul r z z) (sub r (neg r z) (one r)) :=
    trans law (square_eq law ht hn) (L.sub_congr (scale_neg_one law z) (refl law (one r)))
  have not_one : Not (Equivalent r z (one r)) := fun e =>
    three_ne_zero law closed (proveOf law (.nil r) (Expr.two.add .one) .zero .one .two
      (Expr.neg .one) (law.trans (law.symm (trace_of_one law e)) ht) rfl)
  have cube : Equivalent r (pow r z 3) (one r) :=
    proveOf L vars (e0.mul (e0.mul (e0.mul .one))) .one (e0.sub .one) (e0.mul e0)
      (e0.neg.sub .one) square rfl
  And.intro (Nat.succ_pos _) (And.intro cube
    (CommRingOps.order_bound_succ (r := ring r)
      (CommRingOps.order_bound_succ (r := ring r) bound_one
        (fun e => not_one (trans law (symm law (mul_one law z)) e)))
      (fun e => not_one (proveOf₂ L vars e0 .one .one (e0.mul (e0.mul (e0.mul .one))) .one
        e0.neg (e0.mul (e0.mul .one)) .one cube e rfl))))

private theorem order_four {z : QuadPoly A b c} (hn : r.eqv (norm r z) r.one)
    (ht : r.eqv (trace r z) r.zero) : (ring r).HasOrder z 4 :=
  let L := ringLaws (b := b) (c := c) law
  let vars : Variables (QuadPoly A b c) := .cons z (.nil (ring r))
  let p₂ := e0.mul (e0.mul .one)
  let p₃ := e0.mul p₂
  have square : Equivalent r (mul r z z) (neg r (one r)) :=
    trans law (square_eq law ht hn) (trans law
      (L.sub_congr (scale_zero law z) (refl law (one r)))
      (prove (ring r) L (.nil (ring r)) (Expr.zero.sub .one) (Expr.neg .one) rfl))
  have not_one : Not (Equivalent r z (one r)) := fun e =>
    two_ne_zero law closed (law.trans (law.symm (trace_of_one law e)) ht)
  have fourth : Equivalent r (pow r z 4) (one r) :=
    proveOf L vars (e0.mul p₃) .one ((e0.mul e0).sub .one) (e0.mul e0) (Expr.neg .one) square rfl
  And.intro (Nat.succ_pos _) (And.intro fourth
    (CommRingOps.order_bound_succ (r := ring r)
      (CommRingOps.order_bound_succ (r := ring r)
        (CommRingOps.order_bound_succ (r := ring r) bound_one
          (fun e => not_one (trans law (symm law (mul_one law z)) e)))
        (fun e =>
          have flip : Equivalent r (add r (one r) (one r)) (zero (b := b) (c := c) r) :=
            proveOf₂ L vars (Expr.one.add .one) .zero .one (e0.mul e0) (Expr.neg .one)
              (Expr.neg .one) p₂ .one square e rfl
          two_ne_zero law closed flip.left))
      (fun e => not_one (proveOf₂ L vars e0 .one .one (e0.mul p₃) .one e0.neg p₃ .one
        fourth e rfl))))

private theorem order_six {z : QuadPoly A b c} (hn : r.eqv (norm r z) r.one)
    (ht : r.eqv (trace r z) r.one) : (ring r).HasOrder z 6 :=
  let L := ringLaws (b := b) (c := c) law
  let vars : Variables (QuadPoly A b c) := .cons z (.nil (ring r))
  let p₂ := e0.mul (e0.mul .one)
  let p₃ := e0.mul p₂
  let p₄ := e0.mul p₃
  let p₅ := e0.mul p₄
  let m := Expr.neg .one
  have square : Equivalent r (mul r z z) (sub r z (one r)) :=
    trans law (square_eq law ht hn) (L.sub_congr (scale_one law z) (refl law (one r)))
  have cube : Equivalent r (pow r z 3) (neg r (one r)) :=
    proveOf L vars p₃ m (e0.add .one) (e0.mul e0) (e0.sub .one) square rfl
  have sixth : Equivalent r (pow r z 6) (one r) :=
    proveOf L vars (e0.mul p₅) .one (p₃.sub .one) p₃ m cube rfl
  have not_one : Not (Equivalent r z (one r)) := fun e =>
    two_ne_zero law closed (proveOf₂ law (.cons (trace r z) (.nil r)) .two .zero
      Expr.two e0 .one Expr.two.neg e0 .two ht (trace_of_one law e) rfl)
  have not_neg_one : Not (Equivalent r z (neg r (one r))) := fun e =>
    three_ne_zero law closed (proveOf₂ law (.cons (trace r z) (.nil r)) (Expr.two.add .one) .zero
      m e0 .one .one e0 Expr.two.neg ht (trace_of_neg_one law e) rfl)
  And.intro (Nat.succ_pos _) (And.intro sixth
    (CommRingOps.order_bound_succ (r := ring r)
      (CommRingOps.order_bound_succ (r := ring r)
        (CommRingOps.order_bound_succ (r := ring r)
          (CommRingOps.order_bound_succ (r := ring r)
            (CommRingOps.order_bound_succ (r := ring r) bound_one
              (fun e => not_one (trans law (symm law (mul_one law z)) e)))
            (fun e => not_neg_one
              (proveOf₂ L vars e0 m .one p₃ m e0.neg p₂ .one cube e rfl)))
          (fun e =>
            have flip : Equivalent r (add r (one r) (one r)) (zero (b := b) (c := c) r) :=
              proveOf₂ L vars (Expr.one.add .one) .zero .one p₃ m m p₃ .one cube e rfl
            two_ne_zero law closed flip.left))
        (fun e => not_neg_one
          (proveOf₂ L vars e0 m e0 p₃ m m p₄ .one cube e rfl)))
      (fun e => not_one
        (proveOf₂ L vars e0 .one .one (e0.mul p₅) .one e0.neg p₅ .one sixth e rfl))))

/-- When the ring has no additive torsion and the integers are integrally closed in it, the
elements of finite order of the quadratic algebra are `1`, `-1`, the elements of norm `-1` and
trace `0`, and the elements of norm `1` and trace `-1`, `0` or `1`. -/
theorem isOfFinOrder_iff (free : r.TorsionFree) (z : QuadPoly A b c) :
    Iff ((ring r).IsOfFinOrder z)
      (Or (Equivalent r z (one r)) (Or (Equivalent r z (neg r (one r)))
        (Or (And (r.eqv (norm r z) (r.neg r.one)) (r.eqv (trace r z) r.zero))
          (And (r.eqv (norm r z) r.one) (Or (r.eqv (trace r z) (r.neg r.one))
            (Or (r.eqv (trace r z) r.zero) (r.eqv (trace r z) r.one))))))) :=
  Iff.intro
    (fun h => h.elim fun n => Nat.rec
      (motive := fun n => And (Nat.lt Nat.zero n) (Equivalent r (pow r z n) (one r)) → _)
      (fun h => False.elim (Nat.not_succ_le_zero Nat.zero h.left))
      (fun _ _ h =>
        have integral := integral_trace_of_pow_eq_one law closed h.right
        integral.left.elim fun _ ht => integral.right.elim
          (fun hn => (cases_of_norm_one law free ht hn h.right).elim Or.inl
            (fun g => g.elim (fun e => Or.inr (Or.inl e))
              (fun e => Or.inr (Or.inr (Or.inr (And.intro hn e))))))
          (fun hn => (cases_of_norm_neg_one law free ht hn h.right).elim Or.inl
            (fun e => Or.inr (Or.inr (Or.inl (And.intro hn e)))))) n)
    (Or.rec (fun h => (order_of_one law h).isOfFinOrder)
      (Or.rec (fun h => (order_of_neg_one law closed h).isOfFinOrder)
        (Or.rec (fun h => (order_two law closed h.left h.right).isOfFinOrder)
          (fun h => h.right.elim (fun e => (order_three law closed h.left e).isOfFinOrder)
            (Or.rec (fun e => (order_four law closed h.left e).isOfFinOrder)
              (fun e => (order_six law closed h.left e).isOfFinOrder))))))

omit law closed in
private theorem different {m n : Nat} {p : Prop} (e : Eq m n) (t : Eq (Nat.beq m n) .false) : p :=
  False.elim (Bool.ne_false_of_eq_true
    (Eq.subst (motive := fun n => Eq (Nat.beq m n) .true) e (Nat.beq_refl m)) t)

private theorem order_cases (free : r.TorsionFree) {z : QuadPoly A b c}
    (h : (ring r).IsOfFinOrder z) {p : Prop}
    (h₁ : (ring r).HasOrder z 1 → p)
    (h₂ : (ring r).HasOrder z 2 → Or (Equivalent r z (neg r (one r)))
      (And (r.eqv (norm r z) (r.neg r.one)) (r.eqv (trace r z) r.zero)) → p)
    (h₃ : (ring r).HasOrder z 3 →
      And (r.eqv (norm r z) r.one) (r.eqv (trace r z) (r.neg r.one)) → p)
    (h₄ : (ring r).HasOrder z 4 → And (r.eqv (norm r z) r.one) (r.eqv (trace r z) r.zero) → p)
    (h₆ : (ring r).HasOrder z 6 → And (r.eqv (norm r z) r.one) (r.eqv (trace r z) r.one) → p) :
    p :=
  ((isOfFinOrder_iff law closed free z).mp h).elim (fun e => h₁ (order_of_one law e))
    (Or.rec (fun e => h₂ (order_of_neg_one law closed e) (Or.inl e))
      (Or.rec (fun e => h₂ (order_two law closed e.left e.right) (Or.inr e))
        (fun e => e.right.elim
          (fun t => h₃ (order_three law closed e.left t) (And.intro e.left t))
          (Or.rec (fun t => h₄ (order_four law closed e.left t) (And.intro e.left t))
            (fun t => h₆ (order_six law closed e.left t) (And.intro e.left t))))))

/-- The orders in a quadratic algebra over a ring without additive torsion in which the integers
are integrally closed. Order 2 means `-1` or norm `-1` and trace `0`; orders 3, 4 and 6 mean norm
`1` and trace `-1`, `0` and `1`. Every element of finite order has order 1, 2, 3, 4 or 6. When
zero is decidable in the ring, it is also decidable whether an element has finite order. -/
theorem orderOf_classification (free : r.TorsionFree) (z : QuadPoly A b c) :
    And (Iff ((ring r).HasOrder z 2) (Or (Equivalent r z (neg r (one r)))
        (And (r.eqv (norm r z) (r.neg r.one)) (r.eqv (trace r z) r.zero))))
    (And (Iff ((ring r).HasOrder z 3)
        (And (r.eqv (norm r z) r.one) (r.eqv (trace r z) (r.neg r.one))))
    (And (Iff ((ring r).HasOrder z 4)
        (And (r.eqv (norm r z) r.one) (r.eqv (trace r z) r.zero)))
    (And (Iff ((ring r).HasOrder z 6)
        (And (r.eqv (norm r z) r.one) (r.eqv (trace r z) r.one)))
    (And ((ring r).IsOfFinOrder z →
        Or ((ring r).HasOrder z 1) (Or ((ring r).HasOrder z 2) (Or ((ring r).HasOrder z 3)
          (Or ((ring r).HasOrder z 4) ((ring r).HasOrder z 6)))))
      (r.DecidableZero → Or (Not ((ring r).IsOfFinOrder z)) ((ring r).IsOfFinOrder z)))))) :=
  And.intro
    (Iff.intro
      (fun h => order_cases law closed free h.isOfFinOrder (fun g => different (h.unique g) rfl)
        (fun _ e => e) (fun g _ => different (h.unique g) rfl)
        (fun g _ => different (h.unique g) rfl) (fun g _ => different (h.unique g) rfl))
      (Or.rec (fun e => order_of_neg_one law closed e)
        (fun e => order_two law closed e.left e.right)))
    (And.intro
      (Iff.intro
        (fun h => order_cases law closed free h.isOfFinOrder
          (fun g => different (h.unique g) rfl) (fun g _ => different (h.unique g) rfl)
          (fun _ e => e) (fun g _ => different (h.unique g) rfl)
          (fun g _ => different (h.unique g) rfl))
        (fun e => order_three law closed e.left e.right))
      (And.intro
        (Iff.intro
          (fun h => order_cases law closed free h.isOfFinOrder
            (fun g => different (h.unique g) rfl) (fun g _ => different (h.unique g) rfl)
            (fun g _ => different (h.unique g) rfl) (fun _ e => e)
            (fun g _ => different (h.unique g) rfl))
          (fun e => order_four law closed e.left e.right))
        (And.intro
          (Iff.intro
            (fun h => order_cases law closed free h.isOfFinOrder
              (fun g => different (h.unique g) rfl) (fun g _ => different (h.unique g) rfl)
              (fun g _ => different (h.unique g) rfl) (fun g _ => different (h.unique g) rfl)
              (fun _ e => e))
            (fun e => order_six law closed e.left e.right))
          (And.intro
            (fun h => order_cases law closed free h Or.inl (fun g _ => Or.inr (Or.inl g))
              (fun g _ => Or.inr (Or.inr (Or.inl g)))
              (fun g _ => Or.inr (Or.inr (Or.inr (Or.inl g))))
              (fun g _ => Or.inr (Or.inr (Or.inr (Or.inr g)))))
            (fun dec =>
              let same (x y : A) := dec.eqv_or_not law x y
              have both {p q : Prop} (hp : Or p (Not p)) (hq : Or q (Not q)) :
                  Or (And p q) (Not (And p q)) :=
                hp.elim (fun x => hq.elim (fun y => Or.inl (And.intro x y))
                  (fun y => Or.inr (fun e => y e.right))) (fun x => Or.inr (fun e => x e.left))
              have either {p q : Prop} (hp : Or p (Not p)) (hq : Or q (Not q)) :
                  Or (Or p q) (Not (Or p q)) :=
                hp.elim (fun x => Or.inl (Or.inl x)) (fun x => hq.elim (fun y => Or.inl (Or.inr y))
                  (fun y => Or.inr (fun e => e.elim x y)))
              let criterion := isOfFinOrder_iff law closed free z
              let element (w : QuadPoly A b c) := both (same z.scalar w.scalar)
                (same z.linear w.linear)
              (either (element (one r)) (either (element (neg r (one r)))
                (either (both (same (norm r z) (r.neg r.one)) (same (trace r z) r.zero))
                  (both (same (norm r z) r.one) (either (same (trace r z) (r.neg r.one))
                    (either (same (trace r z) r.zero) (same (trace r z) r.one))))))).elim
                (fun h => Or.inr (criterion.mpr h))
                (fun h => Or.inl (fun g => h (criterion.mp g))))))))

end Orders

end Omega.QuadPoly
