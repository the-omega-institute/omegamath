/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.IntegersClosed

/-!
Omega original.

Trace and norm of a power of a quadratic element. The trace of `z^(k+1)` is a monic polynomial of
degree `k + 1` in the trace of `z` whose coefficients are integers when the norm of `z` is an
integer. An element some power of which is one therefore has integral trace and norm `1` or `-1`.
-/

noncomputable section

@[expose] public section

namespace Omega.QuadPoly

open Polynomial

variable {A : Type} {rel : A → A → Prop} {b c : A} {r : CommRingOps A rel}

private def prepend (a₀ : Int) (a : Nat → Int) (i : Nat) : Int :=
  Nat.rec (motive := fun _ => Int) a₀ (fun j _ => a j) i

private def term (r : CommRingOps A rel) (x : A) (a : Nat → Int) (i : Nat) : A :=
  r.mul (r.intCast (a i)) (r.powNat x i)

/-- `Low x d v` says that `v` is the value at `x` of an integer polynomial of degree below `d`. -/
private def Low (r : CommRingOps A rel) (x : A) (d : Nat) : A → Prop :=
  Nat.rec (motive := fun _ => A → Prop) (fun v => r.eqv v r.zero)
    (fun _ low v => Exists fun a : Int => Exists fun w => And (low w)
      (r.eqv v (r.add (r.intCast a) (r.mul x w)))) d

variable (law : r.Laws)
include law

private theorem low_congr {x v w : A} (h : r.eqv v w) (d : Nat) : Low r x d v → Low r x d w :=
  Nat.rec (motive := fun d => Low r x d v → Low r x d w)
    (fun e => law.trans (law.symm h) e)
    (fun _ _ e => e.elim fun a e => e.elim fun u e =>
      Exists.intro a (Exists.intro u (And.intro e.left (law.trans (law.symm h) e.right)))) d

private theorem low_lift {x : A} (d : Nat) : ∀ {v : A}, Low r x d v → Low r x d.succ v :=
  Nat.rec (motive := fun d => ∀ {v : A}, Low r x d v → Low r x d.succ v)
    (fun h => Exists.intro Int.zero (Exists.intro r.zero (And.intro (law.refl r.zero)
      (law.trans h (law.symm (law.trans (law.add_congr (law.refl r.zero) (law.mul_zero x))
        (law.add_zero r.zero)))))))
    (fun _ ih _ h => h.elim fun a h => h.elim fun w h =>
      Exists.intro a (Exists.intro w (And.intro (ih h.left) h.right))) d

private theorem low_zero (x : A) (d : Nat) : Low r x d r.zero :=
  Nat.rec (motive := fun d => Low r x d r.zero) (law.refl r.zero)
    (fun d ih => low_lift law d ih) d

private theorem low_int (x : A) (a : Int) (d : Nat) : Low r x d.succ (r.intCast a) :=
  Exists.intro a (Exists.intro r.zero (And.intro (low_zero law x d)
    (law.symm (law.trans (law.add_congr (law.refl (r.intCast a)) (law.mul_zero x))
      (law.add_zero (r.intCast a))))))

private theorem low_shift {x v : A} {d : Nat} (h : Low r x d v) : Low r x d.succ (r.mul x v) :=
  Exists.intro Int.zero (Exists.intro v (And.intro h (law.symm (law.zero_add (r.mul x v)))))

private theorem low_pow (x : A) (d : Nat) : Low r x d.succ (r.powNat x d) :=
  Nat.rec (motive := fun d => Low r x d.succ (r.powNat x d))
    (low_congr law law.intCast_one Nat.zero.succ (low_int law x Int.one Nat.zero))
    (fun _ ih => low_shift law ih) d

private theorem low_add {x : A} (d : Nat) :
    ∀ {v w : A}, Low r x d v → Low r x d w → Low r x d (r.add v w) :=
  Nat.rec (motive := fun d =>
      ∀ {v w : A}, Low r x d v → Low r x d w → Low r x d (r.add v w))
    (fun h g => law.trans (law.add_congr h g) (law.add_zero r.zero))
    (fun _ ih _ _ h g => h.elim fun a h => h.elim fun v h => g.elim fun a' g => g.elim fun w g =>
      Exists.intro (a.add a') (Exists.intro (r.add v w) (And.intro (ih h.left g.left)
        (law.trans (law.add_congr h.right g.right)
          (law.trans (law.add_add_add_comm (r.intCast a) (r.mul x v) (r.intCast a') (r.mul x w))
            (law.add_congr (law.symm (law.intCast_add a a')) (law.symm (law.mul_add x v w)))))))) d

private theorem low_scale {x : A} (n : Int) (d : Nat) :
    ∀ {v : A}, Low r x d v → Low r x d (r.mul (r.intCast n) v) :=
  Nat.rec (motive := fun d => ∀ {v : A}, Low r x d v → Low r x d (r.mul (r.intCast n) v))
    (fun h => law.trans (law.mul_congr (law.refl (r.intCast n)) h) (law.mul_zero (r.intCast n)))
    (fun _ ih _ h => h.elim fun a h => h.elim fun v h =>
      let N := r.intCast n
      Exists.intro (n.mul a) (Exists.intro (r.mul N v) (And.intro (ih h.left)
        (law.trans (law.mul_congr (law.refl N) h.right)
          (law.trans (prove r law (.cons N (.cons (r.intCast a) (.cons x (.cons v (.nil r)))))
              (e0.mul (e1.add (e2.mul e3))) ((e0.mul e1).add (e2.mul (e0.mul e3))) rfl)
            (law.add_congr (law.symm (law.intCast_mul n a)) (law.refl _))))))) d

private theorem low_sum {x : A} (d : Nat) : ∀ {v : A}, Low r x d v →
    Exists fun a : Nat → Int => r.eqv v
      (sumRange r.zero r.add (fun i => r.mul (r.intCast (a i)) (r.powNat x i)) d) :=
  Nat.rec (motive := fun d => ∀ {v : A}, Low r x d v → Exists fun a : Nat → Int => r.eqv v
      (sumRange r.zero r.add (fun i => r.mul (r.intCast (a i)) (r.powNat x i)) d))
    (fun h => Exists.intro (fun _ => Int.zero) h)
    (fun d ih _ h => h.elim fun a₀ h => h.elim fun w h => (ih h.left).elim fun a ha =>
      let a' := prepend a₀ a
      have tail : r.eqv (r.mul x w) (sumRange r.zero r.add (fun i => term r x a' i.succ) d) :=
        law.trans (law.mul_comm x w) (law.trans (law.mul_congr ha (law.refl x))
          (law.trans (law.symm (RangeRing.sum_mul_right r law (term r x a) x d))
            (RangeRing.sum_congr r law (fun i => r.mul (term r x a i) x) (fun i => term r x a' i.succ)
              (fun i => prove r law
                (.cons (r.intCast (a i)) (.cons (r.powNat x i) (.cons x (.nil r))))
                ((e0.mul e1).mul e2) (e0.mul (e2.mul e1)) rfl) d)))
      Exists.intro a' (law.trans h.right (law.trans
        (law.add_congr (law.symm (law.mul_one (r.intCast a₀))) tail)
        (law.symm (RangeRing.sum_succ_head r law (term r x a') d))))) d

private theorem int_of_monic (closed : r.IntegersClosed) {x v : A} {d : Nat} (hv : Low r x d v)
    (h : r.eqv (r.add (r.powNat x d) v) r.zero) : Exists fun n => r.eqv x (r.intCast n) :=
  (low_sum law d hv).elim fun a ha => closed.root a d x
    (law.trans (law.add_congr (law.refl (r.powNat x d)) (law.symm ha)) h)

private theorem trace_step (z w : QuadPoly A b c) :
    r.eqv (trace r (mul r z (mul r z w)))
      (r.sub (r.mul (trace r z) (trace r (mul r z w))) (r.mul (norm r z) (trace r w))) :=
  let sE (x y u v : Expr) : Expr := (x.mul u).add (e1.mul (y.mul v))
  let lE (x y u v : Expr) : Expr := ((x.mul v).add (y.mul u)).add (e0.mul (y.mul v))
  let tE (x y : Expr) : Expr := (x.add x).add (e0.mul y)
  let u := sE e2 e3 e4 e5
  let v := lE e2 e3 e4 e5
  prove r law (.cons b (.cons c (.cons z.scalar (.cons z.linear (.cons w.scalar
      (.cons w.linear (.nil r)))))))
    (tE (sE e2 e3 u v) (lE e2 e3 u v))
    (((tE e2 e3).mul (tE u v)).sub
      (((e2.square.add (e0.mul (e2.mul e3))).sub (e1.mul e3.square)).mul (tE e4 e5))) rfl

private theorem trace_congr {z w : QuadPoly A b c} (h : Equivalent r z w) :
    r.eqv (trace r z) (trace r w) :=
  law.add_congr (law.add_congr h.left h.left) (law.mul_congr (law.refl b) h.right)

private theorem trace_one : r.eqv (trace r (one (b := b) (c := c) r)) r.two :=
  law.trans (law.add_congr (law.refl r.two) (law.mul_zero b)) (law.add_zero r.two)

private theorem int_two : r.eqv (r.intCast Int.two) r.two :=
  law.add_congr law.intCast_one (law.refl r.one)

private theorem trace_pow {z : QuadPoly A b c} {n : Int}
    (hn : r.eqv (norm r z) (r.intCast n)) (k : Nat) :
    And (Low r (trace r z) k.succ (trace r (pow r z k)))
      (Exists fun v => And (Low r (trace r z) k.succ v)
        (r.eqv (trace r (pow r z k.succ)) (r.add (r.powNat (trace r z) k.succ) v))) :=
  let T := trace r z
  Nat.rec (motive := fun k => And (Low r T k.succ (trace r (pow r z k)))
      (Exists fun v => And (Low r T k.succ v)
        (r.eqv (trace r (pow r z k.succ)) (r.add (r.powNat T k.succ) v))))
    (And.intro
      (low_congr law (law.trans (int_two law) (law.symm (trace_one law))) _
        (low_int law T Int.two Nat.zero))
      (Exists.intro r.zero (And.intro (low_zero law T Nat.zero.succ)
        (law.trans (trace_congr law (mul_one law z))
          (law.symm (law.trans (law.add_zero _) (law.mul_one T)))))))
    (fun k ih => ih.right.elim fun v hv =>
      let w := pow r z k
      let P := r.powNat T k.succ
      And.intro
        (low_congr law (law.symm hv.right) _
          (low_add law k.succ.succ (low_pow law T k.succ) (low_lift law k.succ hv.left)))
        (Exists.intro (r.add (r.mul T v) (r.mul (r.intCast n.neg) (trace r w)))
          (And.intro
            (low_add law k.succ.succ (low_shift law hv.left)
              (low_lift law k.succ (low_scale law n.neg k.succ ih.left)))
            (law.trans (trace_step law z w)
              (law.trans (law.sub_congr (law.mul_congr (law.refl T) hv.right)
                  (law.mul_congr hn (law.refl (trace r w))))
                (law.trans (prove r law (.cons T (.cons P (.cons v (.cons (r.intCast n)
                    (.cons (trace r w) (.nil r))))))
                    ((e0.mul (e1.add e2)).sub (e3.mul e4))
                    ((e0.mul e1).add ((e0.mul e2).add (e3.neg.mul e4))) rfl)
                  (law.add_congr (law.refl (r.mul T P)) (law.add_congr (law.refl (r.mul T v))
                    (law.mul_congr (law.symm (law.intCast_neg n)) (law.refl (trace r w))))))))))) k

private theorem intCast_pow (n : Int) (k : Nat) :
    r.eqv (r.intCast (intRing.powNat n k)) (r.powNat (r.intCast n) k) :=
  Nat.rec (motive := fun k => r.eqv (r.intCast (intRing.powNat n k)) (r.powNat (r.intCast n) k))
    law.intCast_one
    (fun k ih => law.trans (law.intCast_mul n (intRing.powNat n k))
      (law.mul_congr (law.refl (r.intCast n)) ih)) k

private theorem powNat_congr {x y : A} (h : r.eqv x y) (k : Nat) :
    r.eqv (r.powNat x k) (r.powNat y k) :=
  Nat.rec (motive := fun k => r.eqv (r.powNat x k) (r.powNat y k)) (law.refl r.one)
    (fun _ ih => law.mul_congr h ih) k

omit law in
private theorem int_unit {n m : Int} (h : Eq (n.mul m) Int.one) :
    Or (Eq n Int.one) (Eq n Int.one.neg) :=
  have abs : Eq n.natAbs Nat.one := Arithmetic.dvd_one (Exists.intro m.natAbs
    ((congrArg Int.natAbs h).symm.trans (Int.natAbs_mul n m)))
  (Int.natAbs_eq n).elim
    (fun e => Or.inl (e.trans (congrArg Int.ofNat abs)))
    (fun e => Or.inr (e.trans (congrArg (fun t : Nat => (Int.ofNat t).neg) abs)))

/-- When the integers are integrally closed in the coefficient ring, an element with a positive
power equal to one has an integer as trace, and its norm is `1` or `-1`. -/
theorem integral_trace_of_pow_eq_one (closed : r.IntegersClosed) {z : QuadPoly A b c} {k : Nat}
    (h : Equivalent r (pow r z k.succ) (one r)) :
    And (Exists fun t => r.eqv (trace r z) (r.intCast t))
      (Or (r.eqv (norm r z) r.one) (r.eqv (norm r z) (r.neg r.one))) :=
  let N := norm r z
  have power : r.eqv (r.powNat N k.succ) r.one :=
    law.trans (law.symm (norm_pow law z k.succ)) (law.trans (norm_congr law h) (norm_one law))
  have minus : r.eqv (r.intCast Int.one.neg) (r.neg r.one) :=
    law.trans (law.intCast_neg Int.one) (law.neg_congr law.intCast_one)
  (int_of_monic law closed (low_int law N Int.one.neg k)
    (law.trans (law.add_congr power minus) (law.add_neg r.one))).elim fun n hn =>
  have unit : Eq (n.mul (intRing.powNat n k)) Int.one :=
    closed.injective law (law.trans (intCast_pow law n k.succ)
      (law.trans (powNat_congr law (law.symm hn) k.succ)
        (law.trans power (law.symm law.intCast_one))))
  have ht : Exists fun t => r.eqv (trace r z) (r.intCast t) :=
    (trace_pow law hn k).right.elim fun v hv =>
      int_of_monic law closed
        (low_add law k.succ hv.left (low_int law (trace r z) Int.two.neg k))
        (law.trans (law.symm (law.add_assoc _ v (r.intCast Int.two.neg)))
          (law.trans (law.add_congr
              (law.trans (law.symm hv.right) (law.trans (trace_congr law h) (trace_one law)))
              (law.trans (law.intCast_neg Int.two) (law.neg_congr (int_two law))))
            (law.add_neg r.two)))
  And.intro ht ((int_unit unit).elim
    (fun e => Or.inl (law.trans hn
      (Eq.subst (motive := fun t => r.eqv (r.intCast t) r.one) e.symm law.intCast_one)))
    (fun e => Or.inr (law.trans hn
      (Eq.subst (motive := fun t => r.eqv (r.intCast t) (r.neg r.one)) e.symm minus))))

end Omega.QuadPoly
