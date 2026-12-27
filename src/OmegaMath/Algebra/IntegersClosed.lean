/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.BigOperators.RangeRing
public import OmegaMath.Algebra.Field.Basic
public import OmegaMath.Algebra.IntCast
public import OmegaMath.Algebra.QuadraticExt.Operations
public import OmegaMath.Algebra.QuadraticExt.Polynomial.Combination
public import OmegaMath.Arithmetic.Euclidean.GCD

/-!
Omega original.

Commutative rings in which the integers are integrally closed: distinct integers stay distinct, and
every root of a monic integer polynomial is an integer. The finite ratios are an example.
-/

noncomputable section

@[expose] public section

namespace Omega

open Polynomial

namespace CommRingOps

variable {A : Type} {rel : A → A → Prop} (r : CommRingOps A rel)

/-- The value at `x` of the monic polynomial `x^d + a (d-1) x^(d-1) + ... + a 0` with integer
coefficients. -/
def monicValue (a : Nat → Int) (d : Nat) (x : A) : A :=
  r.add (r.powNat x d)
    (sumRange r.zero r.add (fun i => r.mul (r.intCast (a i)) (r.powNat x i)) d)

/-- The integers are integrally closed in the ring: only the integer zero becomes zero, and every
root of a monic polynomial with integer coefficients is an integer. -/
structure IntegersClosed : Prop where
  eq_zero : ∀ {n : Int}, r.eqv (r.intCast n) r.zero → Eq n Int.zero
  root : ∀ (a : Nat → Int) (d : Nat) (x : A), r.eqv (r.monicValue a d x) r.zero →
    Exists fun n => r.eqv x (r.intCast n)

/-- A nonzero integer multiple of `x` is zero only when `x` is zero. -/
def TorsionFree : Prop :=
  ∀ (n : Int) (x : A), Not (Eq n Int.zero) → r.eqv (r.mul (r.intCast n) x) r.zero →
    r.eqv x r.zero

variable {r}

/-- Integers with related images are equal when the integers are integrally closed. -/
theorem IntegersClosed.injective (closed : r.IntegersClosed) (law : r.Laws) {m n : Int}
    (h : r.eqv (r.intCast m) (r.intCast n)) : Eq m n :=
  Int.sub_eq_zero.mp (closed.eq_zero (law.trans (law.intCast_sub m n) (law.sub_eq_zero_iff.mpr h)))

/-- Two is nonzero when only the integer zero becomes zero. -/
theorem IntegersClosed.two_ne_zero (closed : r.IntegersClosed) (law : r.Laws) :
    Not (r.eqv r.two r.zero) := fun h =>
  Int.ofNat_succ_ne_zero Nat.one
    (closed.eq_zero (law.trans (law.add_congr law.intCast_one (law.refl r.one)) h))

/-- Three is nonzero when only the integer zero becomes zero. -/
theorem IntegersClosed.three_ne_zero (closed : r.IntegersClosed) (law : r.Laws) :
    Not (r.eqv (r.add r.two r.one) r.zero) := fun h =>
  Int.ofNat_succ_ne_zero Nat.one.succ
    (closed.eq_zero (law.trans (law.add_congr
      (law.add_congr law.intCast_one (law.refl r.one)) (law.refl r.one)) h))

end CommRingOps

/-- A field in which only the integer zero becomes zero has no additive torsion. -/
theorem FieldOps.Laws.torsionFree {A : Type} {rel : A → A → Prop} {f : FieldOps A rel}
    (law : f.Laws) (closed : f.ring.IntegersClosed) : f.ring.TorsionFree :=
  fun _ _ hn h => law.eq_zero_of_mul (fun e => hn (closed.eq_zero e)) h

namespace FiniteRatio

private abbrev R : rationalRing.Laws := rationalRingLaws

/-- The image of an integer in the finite ratios is that integer over one. -/
theorem intCast_equivalent_ofInt (n : Int) : Equivalent (rationalRing.intCast n) (ofInt n) :=
  have nat (n : Nat) : Equivalent (rationalRing.natCast n) (ofInt (Int.ofNat n)) :=
    Nat.rec (motive := fun n => Equivalent (rationalRing.natCast n) (ofInt (Int.ofNat n)))
      (equivalent_refl _)
      (fun n ih => equivalent_trans (add_congr ih (equivalent_refl one))
        (Eq.subst (motive := fun t : Int => Equivalent ((ofInt (Int.ofNat n)).add one) (ofInt t))
          (Eq.map₂ Int.add (Int.mul_one (Int.ofNat n)) (Int.mul_one Int.one))
          (equivalent_refl _))) n
  Int.rec (motive := fun n => Equivalent (rationalRing.intCast n) (ofInt n)) nat
    (fun n => neg_congr (nat n.succ)) n

private theorem ofInt_injective {m n : Int} (h : Equivalent (ofInt m) (ofInt n)) : Eq m n :=
  (Int.mul_one m).symm.trans (Eq.trans h (Int.mul_one n))

/-- Integers that become equivalent ratios are equal. -/
theorem intCast_injective {m n : Int}
    (h : Equivalent (rationalRing.intCast m) (rationalRing.intCast n)) : Eq m n :=
  ofInt_injective (equivalent_trans (equivalent_symm (intCast_equivalent_ofInt m))
    (equivalent_trans h (intCast_equivalent_ofInt n)))

private theorem mul_denominator (x : FiniteRatio) :
    Equivalent (x.mul (rationalRing.intCast (IntRatio.denominator x.denPred)))
      (rationalRing.intCast x.num) :=
  let q := IntRatio.denominator x.denPred
  have cross : Equivalent (x.mul (ofInt q)) (ofInt x.num) :=
    (Int.mul_one (x.num.mul q)).trans (congrArg x.num.mul
      ((Int.mul_one q).symm.trans (IntRatio.denominator_mul x.denPred Nat.zero).symm))
  equivalent_trans (mul_congr (equivalent_refl x) (intCast_equivalent_ofInt q))
    (equivalent_trans cross (equivalent_symm (intCast_equivalent_ofInt x.num)))

private theorem ofNat_ne_zero {g : Nat} (h : Not (Eq g Nat.zero)) :
    Not (Eq (Int.ofNat g) Int.zero) := fun e => h (Int.ofNat_inj.mp e)

private theorem lowest_terms (p : Int) (q : Nat) (hq : Not (Eq q Nat.zero)) :
    Exists fun g : Nat => Exists fun p' : Int => Exists fun q' : Nat => Exists fun u : Int =>
      Exists fun v : Int => And (Not (Eq g Nat.zero)) (And (Eq p ((Int.ofNat g).mul p'))
        (And (Eq q (g.mul q')) (Eq ((p'.mul u).add ((Int.ofNat q').mul v)) Int.one))) :=
  let a := p.natAbs
  let g := Arithmetic.gcd a q
  let G := Int.ofNat g
  (Arithmetic.gcd_dvd_left a q).elim fun a' ha =>
  (Arithmetic.gcd_dvd_right a q).elim fun q' hq' =>
  (Arithmetic.bezout_identity a q).elim fun x hx => hx.elim fun y hy =>
    have hg : Not (Eq g Nat.zero) := fun e =>
      hq (hq'.trans ((congrArg (fun t : Nat => t.mul q') e).trans (Nat.zero_mul q')))
    let A := Int.ofNat a'
    let Q := Int.ofNat q'
    have unit : Eq ((A.mul x).add (Q.mul y)) Int.one :=
      Int.eq_of_mul_eq_mul_left (ofNat_ne_zero hg)
        ((prove intRing intRingLaws
            (.cons G (.cons A (.cons Q (.cons x (.cons y (.nil intRing))))))
            (e0.mul ((e1.mul e3).add (e2.mul e4)))
            (((e0.mul e1).mul e3).add ((e0.mul e2).mul e4)) rfl).trans
          ((Eq.map₂ Int.add (congrArg (fun t : Nat => (Int.ofNat t).mul x) ha.symm)
            (congrArg (fun t : Nat => (Int.ofNat t).mul y) hq'.symm)).trans
              (hy.trans (Int.mul_one G).symm)))
    have pack (p' u : Int) (hp : Eq p (G.mul p'))
        (hu : Eq ((p'.mul u).add (Q.mul y)) Int.one) := Exists.intro g (Exists.intro p'
      (Exists.intro q' (Exists.intro u (Exists.intro y
        (And.intro hg (And.intro hp (And.intro hq' hu)))))))
    (Int.natAbs_eq p).elim
      (fun e => pack A x (e.trans (congrArg Int.ofNat ha)) unit)
      (fun e => pack A.neg x.neg
        (e.trans ((congrArg (fun t : Nat => (Int.ofNat t).neg) ha).trans (Int.mul_neg G A).symm))
        ((congrArg (fun t : Int => t.add (Q.mul y)) (Int.neg_mul_neg A x)).trans unit))

private theorem dvd_one_of_dvd_pow {p q u v : Int}
    (unit : Eq ((p.mul u).add (q.mul v)) Int.one) (d : Nat) :
    (Exists fun w : Int => Eq (intRing.powNat p d) (q.mul w)) →
      Exists fun w : Int => Eq Int.one (q.mul w) :=
  Nat.rec (motive := fun d => (Exists fun w : Int => Eq (intRing.powNat p d) (q.mul w)) →
      Exists fun w : Int => Eq Int.one (q.mul w))
    (fun h => h)
    (fun d ih h => h.elim fun w hw =>
      let k := intRing.powNat p d
      ih (Exists.intro ((u.mul w).add (v.mul k))
        (proveOf₂ (r := intRing) intRingLaws
          (.cons p (.cons q (.cons u (.cons v (.cons w (.cons k (.nil intRing)))))))
          e5 (e1.mul ((e2.mul e4).add (e3.mul e5))) e5.neg
          ((e0.mul e2).add (e1.mul e3)) .one e2 (e0.mul e5) (e1.mul e4) unit hw rfl))) d

private theorem intCast_pow (n : Int) (d : Nat) :
    Equivalent (rationalRing.intCast (intRing.powNat n d))
      (rationalRing.powNat (rationalRing.intCast n) d) :=
  Nat.rec (motive := fun d => Equivalent (rationalRing.intCast (intRing.powNat n d))
      (rationalRing.powNat (rationalRing.intCast n) d))
    (R.intCast_one)
    (fun d ih => equivalent_trans (R.intCast_mul n (intRing.powNat n d))
      (mul_congr (equivalent_refl (rationalRing.intCast n)) ih)) d

private theorem pow_mul_pow {x : FiniteRatio} {p q : Int}
    (h : Equivalent (x.mul (rationalRing.intCast q)) (rationalRing.intCast p)) (d : Nat) :
    Equivalent ((rationalRing.powNat x d).mul (rationalRing.powNat (rationalRing.intCast q) d))
      (rationalRing.powNat (rationalRing.intCast p) d) :=
  Nat.rec (motive := fun d => Equivalent
      ((rationalRing.powNat x d).mul (rationalRing.powNat (rationalRing.intCast q) d))
      (rationalRing.powNat (rationalRing.intCast p) d))
    (R.mul_one one)
    (fun d ih => equivalent_trans
      (mul_mul_mul_comm x (rationalRing.powNat x d) (rationalRing.intCast q)
        (rationalRing.powNat (rationalRing.intCast q) d)) (mul_congr h ih)) d

private theorem sum_mul_pow {x : FiniteRatio} {p q : Int}
    (h : Equivalent (x.mul (rationalRing.intCast q)) (rationalRing.intCast p)) (a : Nat → Int)
    (d : Nat) :
    Exists fun m : Int => Equivalent
      ((sumRange rationalRing.zero rationalRing.add
        (fun i => rationalRing.mul (rationalRing.intCast (a i)) (rationalRing.powNat x i)) d).mul
          (rationalRing.powNat (rationalRing.intCast q) d))
      (rationalRing.intCast (q.mul m)) :=
  let S := fun d => sumRange rationalRing.zero rationalRing.add
    (fun i => rationalRing.mul (rationalRing.intCast (a i)) (rationalRing.powNat x i)) d
  let Q := rationalRing.intCast q
  Nat.rec (motive := fun d => Exists fun m : Int =>
      Equivalent ((S d).mul (rationalRing.powNat Q d)) (rationalRing.intCast (q.mul m)))
    (Exists.intro Int.zero (equivalent_trans (zero_mul _)
      (Eq.subst (motive := fun t => Equivalent zero (rationalRing.intCast t))
        (Int.mul_zero q).symm (equivalent_refl zero))))
    (fun d ih => ih.elim fun m hm =>
      let k := intRing.powNat p d
      let X := rationalRing.powNat x d
      let T := rationalRing.powNat Q d
      let M := rationalRing.intCast (q.mul m)
      let C := rationalRing.intCast (a d)
      have top := pow_mul_pow h d
      have cast := equivalent_trans (R.intCast_mul q ((q.mul m).add ((a d).mul k)))
        (mul_congr (equivalent_refl Q) (equivalent_trans (R.intCast_add (q.mul m) ((a d).mul k))
          (add_congr (equivalent_refl M) (equivalent_trans (R.intCast_mul (a d) k)
            (mul_congr (equivalent_refl C) (intCast_pow p d))))))
      Exists.intro ((q.mul m).add ((a d).mul k))
        (equivalent_trans
          (proveOf₂ R
            (.cons (S d) (.cons C (.cons X (.cons Q (.cons T (.cons M
              (.cons (rationalRing.powNat (rationalRing.intCast p) d) (.nil rationalRing))))))))
            ((e0.add (e1.mul e2)).mul (e3.mul e4)) (e3.mul (e5.add (e1.mul e6)))
            e3 (e0.mul e4) e5 (e3.mul e1) (e2.mul e4) e6 hm top rfl)
          (equivalent_symm cast))) d

/-- The integers are integrally closed in the finite ratios: a ratio that is a root of a monic
integer polynomial is an integer. -/
theorem integersClosed : rationalRing.IntegersClosed where
  eq_zero := fun h => intCast_injective h
  root := fun a d x hx =>
    (lowest_terms x.num x.denPred.succ (Nat.succ_ne_zero x.denPred)).elim fun g h =>
    h.elim fun p h => h.elim fun q h => h.elim fun _ h => h.elim fun _ h =>
      let G := rationalRing.intCast (Int.ofNat g)
      let Q := rationalRing.intCast (Int.ofNat q)
      let P := rationalRing.intCast p
      have hG : Not (Equivalent G zero) := fun e =>
        ofNat_ne_zero h.left (intCast_injective e)
      have fraction : Equivalent (x.mul (rationalRing.intCast (Int.ofNat (g.mul q))))
          (rationalRing.intCast ((Int.ofNat g).mul p)) :=
        Eq.subst (motive := fun t => Equivalent (x.mul (rationalRing.intCast (Int.ofNat t)))
            (rationalRing.intCast ((Int.ofNat g).mul p))) h.right.right.left
          (Eq.subst (motive := fun t => Equivalent (x.mul (rationalRing.intCast
              (Int.ofNat x.denPred.succ))) (rationalRing.intCast t)) h.right.left
            (mul_denominator x))
      have reduced : Equivalent (x.mul Q) P :=
        mul_left_cancel hG (equivalent_trans
          (equivalent_trans (prove rationalRing R (.cons x (.cons G (.cons Q (.nil rationalRing))))
              (e1.mul (e0.mul e2)) (e0.mul (e1.mul e2)) rfl)
            (mul_congr (equivalent_refl x)
              (equivalent_symm (R.intCast_mul (Int.ofNat g) (Int.ofNat q)))))
          (equivalent_trans fraction (R.intCast_mul (Int.ofNat g) p)))
      (sum_mul_pow reduced a d).elim fun m hm =>
        let X := rationalRing.powNat x d
        let T := rationalRing.powNat Q d
        let S := sumRange rationalRing.zero rationalRing.add
          (fun i => rationalRing.mul (rationalRing.intCast (a i)) (rationalRing.powNat x i)) d
        let N := (Int.ofNat q).mul m
        have cleared : Equivalent (rationalRing.powNat P d) (rationalRing.intCast N).neg :=
          proveOf₂ R (.cons X (.cons S (.cons T (.cons (rationalRing.powNat P d)
              (.cons (rationalRing.intCast N) (.nil rationalRing))))))
            e3 e4.neg (Expr.neg .one)
            ((e0.mul e2).add (e1.mul e2)) (e3.add e4) .one
            ((e0.add e1).mul e2) .zero
            (add_congr (pow_mul_pow reduced d) hm)
            (equivalent_trans (mul_congr hx (equivalent_refl T)) (zero_mul T)) rfl
        have divides : Eq (intRing.powNat p d) ((Int.ofNat q).mul m.neg) :=
          (intCast_injective (equivalent_trans (intCast_pow p d) (equivalent_trans cleared
            (equivalent_symm (R.intCast_neg N))))).trans (Int.mul_neg (Int.ofNat q) m).symm
        (dvd_one_of_dvd_pow h.right.right.right d (Exists.intro m.neg divides)).elim fun w hw =>
          have hq : Eq q Nat.one := Arithmetic.dvd_one (Exists.intro w.natAbs
            ((congrArg Int.natAbs hw).trans (Int.natAbs_mul (Int.ofNat q) w)))
          Exists.intro p (equivalent_trans (equivalent_symm (equivalent_trans
            (Eq.subst (motive := fun t : Nat =>
                Equivalent (x.mul Q) (x.mul (rationalRing.intCast (Int.ofNat t)))) hq
              (equivalent_refl (x.mul Q)))
            (equivalent_trans (mul_congr (equivalent_refl x) R.intCast_one) (R.mul_one x))))
            reduced)

end FiniteRatio
end Omega
