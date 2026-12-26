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

private theorem trace_neg (z : QuadPoly A b c) :
    r.eqv (trace r (neg r z)) (r.neg (trace r z)) :=
  prove r law (.cons b (.cons z.scalar (.cons z.linear (.nil r))))
    ((e1.neg.add e1.neg).add (e0.mul e2.neg)) ((e1.add e1).add (e0.mul e2)).neg rfl

private theorem norm_neg (z : QuadPoly A b c) : r.eqv (norm r (neg r z)) (norm r z) :=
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

end Powers

end Omega.QuadPoly
