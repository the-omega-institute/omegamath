/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Field.Basic
public import OmegaMath.Algebra.Ring.Comaximal
public import OmegaMath.Algebra.Semiring.Polynomial.Degree
public import OmegaMath.Algebra.Semiring.Polynomial.Ring

/-!
Omega original.

Division with remainder for polynomials over a field with a Boolean test for zero, by recursion
along the coefficient list of the dividend. Quotient and remainder are unique, and the polynomials
have no zero divisors.
-/

noncomputable section

@[expose] public section

namespace Omega

open Polynomial (Expr Variables prove proveOf proveOf₂ e0 e1 e2 e3 e4 e5 e6 e7)

namespace CoeffList

variable {A : Type u} {relation : A → A → Prop} {R : CommSemiringOps A relation} (law : R.Laws)
include law

/-- The constant polynomial zero is the empty list. -/
theorem C_zero : Same R (C R.zero) List.nil :=
  fun k => Nat.rec (motive := fun k => R.eqv (coeff R (C R.zero) k) R.zero) (law.refl R.zero)
    (fun _ _ => law.refl R.zero) k

/-- A multiple of a polynomial is the product with a constant polynomial. -/
theorem smul_eqv (c : A) (p : List A) : Same R (smul R c p) (mul R (C c) p) :=
  fun k => law.symm (law.trans (coeff_add law (smul R c p) (List.cons R.zero List.nil) k)
    (law.add_of_right_zero _ (C_zero law k)))

/-- The polynomial with constant coefficient `a` and the other coefficients `p` is
`a + X p`. -/
theorem cons_eqv (a : A) (p : List A) :
    Same R (List.cons a p) (add R (C a) (mul R (X R) p)) :=
  have shifted : Same R (List.cons R.zero p) (mul R (X R) p) := fun k =>
    law.symm (law.trans
      (coeff_add law (smul R R.zero p) (List.cons R.zero (mul R (C R.one) p)) k)
      (law.trans (law.add_of_left_zero
          (law.trans (coeff_smul law R.zero p k) (law.zero_mul (coeff R p k))) _)
        (Nat.rec (motive := fun k => R.eqv
            (coeff R (List.cons R.zero (mul R (C R.one) p)) k) (coeff R (List.cons R.zero p) k))
          (law.refl R.zero) (fun k _ => (polyLaws law).one_mul p k) k)))
  fun k => law.trans
    (Nat.rec (motive := fun k => R.eqv (coeff R (List.cons a p) k)
        (R.add (coeff R (C a) k) (coeff R (List.cons R.zero p) k)))
      (law.symm (law.add_zero a)) (fun k _ => law.symm (law.zero_add (coeff R p k))) k)
    (law.trans_symm (law.add_left (coeff R (C a) k) (shifted k))
      (coeff_add law (C a) (mul R (X R) p) k))

/-- The size of a sum is at most any common bound of the sizes of the terms. -/
theorem size_add_le (t : R.ZeroTest) {p q : List A} {n : Nat} (hp : Nat.le (size t p) n)
    (hq : Nat.le (size t q) n) : Nat.le (size t (add R p q)) n :=
  size_le t (fun k hk => law.trans (coeff_add law p q k)
    (law.add_eq_zero ((size_le_iff law t).mp hp k hk) ((size_le_iff law t).mp hq k hk)))

end CoeffList

namespace FieldOps

variable {A : Type} {relation : A → A → Prop}

/-- The operations of a field without negatives and inverses. -/
abbrev semiring (f : FieldOps A relation) : CommSemiringOps A relation :=
  f.ring.toCommSemiringOps

/-- The ring of polynomials over a field. -/
abbrev poly (f : FieldOps A relation) : CommRingOps (List A) (CoeffList.Same f.semiring) :=
  CoeffList.polyRing f.ring

variable {f : FieldOps A relation}

/-- A field satisfies the laws of a commutative semiring. -/
theorem Laws.semiring (law : f.Laws) : f.semiring.Laws := law.ring.toCommSemiringLaws

/-- The polynomials over a field form a commutative ring. -/
theorem Laws.poly (law : f.Laws) : f.poly.Laws := CoeffList.polyRingLaws law.ring

/-- A field with a Boolean test for zero has no zero divisors. -/
theorem Laws.noZeroDivisors (law : f.Laws) (t : f.semiring.ZeroTest) :
    f.semiring.NoZeroDivisors :=
  fun h => (law.mul_eq_zero_iff t.zero_or_not).mp h

end FieldOps

namespace FieldPolynomial

open CoeffList (Same coeff add mul smul neg C X trim size lead)

variable {A : Type} {relation : A → A → Prop} (f : FieldOps A relation)
variable (t : f.semiring.ZeroTest)

/-- A quotient and a remainder. -/
structure Division (A : Type) where
  quotient : List A
  remainder : List A

/-- One step of the division by a list `b` of `n + 1` coefficients, whose last one has the inverse
`i`: from the division of `p` to that of `a + X p`. -/
def divStep (b : List A) (i : A) (n : Nat) (a : A) (s : Division A) : Division A :=
  let c := t.reduce (f.ring.mul (coeff f.semiring (List.cons a s.remainder) n) i)
  ⟨List.cons c s.quotient,
    trim t (add f.semiring (List.cons a s.remainder) (smul f.semiring (f.ring.neg c) b))⟩

/-- Division with remainder by the list `b`, one step for every coefficient of `a`. -/
def divMod (a b : List A) : Division A :=
  List.rec (motive := fun _ => Division A) ⟨List.nil, List.nil⟩
    (fun x _ s => divStep f t (trim t b) (f.inv (lead t b)) (Nat.pred (size t b)) x s) a

private def vars (a b c d e g h i : List A) : Variables (List A) :=
  .cons a (.cons b (.cons c (.cons d (.cons e (.cons g (.cons h (.cons i (.nil f.poly))))))))

variable {f} (law : f.Laws)
include law

/-- The dividend is the divisor times the quotient plus the remainder. This holds for every
divisor. -/
theorem divMod_eqv (a b : List A) :
    f.poly.eqv a (f.poly.add (f.poly.mul b (divMod f t a b).quotient) (divMod f t a b).remainder) :=
  let l := law.poly
  let s := law.semiring
  List.rec (motive := fun a => f.poly.eqv a
      (f.poly.add (f.poly.mul b (divMod f t a b).quotient) (divMod f t a b).remainder))
    (l.symm (l.trans (l.add_comm (f.poly.mul b List.nil) List.nil) (l.mul_comm b List.nil)))
    (fun x p ih =>
      let q := (divMod f t p b).quotient
      let r := (divMod f t p b).remainder
      let c := t.reduce (f.ring.mul (coeff f.semiring (List.cons x r) (Nat.pred (size t b)))
        (f.inv (lead t b)))
      have left : f.poly.eqv (List.cons x p)
          (f.poly.add (C x) (f.poly.mul (X f.semiring) (f.poly.add (f.poly.mul b q) r))) :=
        l.trans (CoeffList.cons_eqv s x p)
          (l.add_congr (l.refl (C x)) (l.mul_congr (l.refl (X f.semiring)) ih))
      have quotient : f.poly.eqv (List.cons c q) (f.poly.add (C c) (f.poly.mul (X f.semiring) q)) :=
        CoeffList.cons_eqv s c q
      have product : f.poly.eqv (smul f.semiring (f.ring.neg c) (trim t b))
          (f.poly.mul (f.poly.neg (C c)) b) :=
        l.trans (CoeffList.smul_eqv s (f.ring.neg c) (trim t b))
          (l.mul_congr (l.refl (f.poly.neg (C c))) (CoeffList.same_trim s t b))
      have remainder : f.poly.eqv
          (trim t (add f.semiring (List.cons x r) (smul f.semiring (f.ring.neg c) (trim t b))))
          (f.poly.add (f.poly.add (C x) (f.poly.mul (X f.semiring) r))
            (f.poly.mul (f.poly.neg (C c)) b)) :=
        l.trans (CoeffList.same_trim s t _) (l.add_congr (CoeffList.cons_eqv s x r) product)
      l.trans left (l.trans
        (prove f.poly l (vars f b q r (C c) (C x) (X f.semiring) b b)
          (e4.add (e5.mul ((e0.mul e1).add e2)))
          ((e0.mul (e3.add (e5.mul e1))).add ((e4.add (e5.mul e2)).add (e3.neg.mul e0))) rfl)
        (l.symm (l.add_congr (l.mul_congr (l.refl b) quotient) remainder)))) a

/-- The list of the remainder has fewer entries than the size of a nonzero divisor. -/
theorem length_remainder_lt (a : List A) {b : List A}
    (hb : Not (Same f.semiring b List.nil)) :
    Nat.lt (List.length (divMod f t a b).remainder) (size t b) :=
  let s := law.semiring
  let n := Nat.pred (size t b)
  have whole : Eq (size t b) n.succ := CoeffList.size_eq_succ_pred s t hb
  have bound : Nat.le (List.length (divMod f t a b).remainder) n :=
    List.rec (motive := fun a => Nat.le (List.length (divMod f t a b).remainder) n)
      (Nat.zero_le n)
      (fun x p ih =>
        let r := List.cons x (divMod f t p b).remainder
        let c := f.ring.mul (coeff f.semiring r n) (f.inv (lead t b))
        have top : f.semiring.eqv (f.semiring.mul (f.ring.neg (t.reduce c))
            (coeff f.semiring (trim t b) n)) (f.ring.neg (coeff f.semiring r n)) :=
          law.ring.trans (law.ring.neg_mul (t.reduce c) (lead t b))
            (law.ring.neg_congr (law.ring.trans
              (law.ring.mul_congr (t.reduce_eqv c) (law.ring.refl (lead t b)))
              (law.ring.trans (law.ring.mul_assoc (coeff f.semiring r n) (f.inv (lead t b))
                  (lead t b))
                (law.ring.trans
                  (law.ring.mul_congr (law.ring.refl (coeff f.semiring r n))
                    (law.ring.trans (law.ring.mul_comm (f.inv (lead t b)) (lead t b))
                      (law.mul_inv (CoeffList.lead_ne_zero s t hb))))
                  (law.ring.mul_one (coeff f.semiring r n))))))
        CoeffList.size_le t (fun k hk =>
          s.trans (CoeffList.coeff_add s r (smul f.semiring (f.ring.neg (t.reduce c)) (trim t b)) k)
            (s.trans (s.add_left (coeff f.semiring r k)
                (CoeffList.coeff_smul s (f.ring.neg (t.reduce c)) (trim t b) k))
              (Nat.le.rec (n := n) (motive := fun k _ => f.semiring.eqv
                  (f.semiring.add (coeff f.semiring r k) (f.semiring.mul
                    (f.ring.neg (t.reduce c)) (coeff f.semiring (trim t b) k))) f.semiring.zero)
                (law.ring.trans (law.ring.add_congr (law.ring.refl (coeff f.semiring r n)) top)
                  (law.ring.add_neg (coeff f.semiring r n)))
                (fun {m} hm _ => s.add_eq_zero
                  (CoeffList.coeff_eq_zero_of_length_le s (divMod f t p b).remainder m
                    (Nat.le_trans ih hm))
                  (s.mul_of_right_zero _ (CoeffList.coeff_eq_zero_of_length_le s (trim t b) m.succ
                    (Eq.subst (motive := fun i => Nat.le i m.succ) whole.symm
                      (Nat.succ_le_succ hm))))) hk)))) a
  Eq.subst (motive := Nat.lt (List.length (divMod f t a b).remainder)) whole.symm
    (Nat.succ_le_succ bound)

/-- The remainder is smaller than a nonzero divisor. -/
theorem size_remainder_lt (a : List A) {b : List A} (hb : Not (Same f.semiring b List.nil)) :
    Nat.lt (size t (divMod f t a b).remainder) (size t b) :=
  Nat.le_trans (Nat.succ_le_succ (CoeffList.size_le_length law.semiring t _))
    (length_remainder_lt t law a hb)

include t in
/-- The polynomials over a field with a Boolean test for zero have no zero divisors. -/
theorem noZeroDivisors {p q : List A} (h : f.poly.eqv (f.poly.mul p q) List.nil) :
    Or (f.poly.eqv p List.nil) (f.poly.eqv q List.nil) :=
  let s := law.semiring
  (CoeffList.zero_or_size_pos s t p).elim Or.inl (fun hp =>
    (CoeffList.zero_or_size_pos s t q).elim Or.inr (fun hq =>
      have size := CoeffList.size_mul s t (law.noZeroDivisors t)
        (CoeffList.size_eq_succ_pred s t (CoeffList.ne_zero_of_size_pos s t hp))
        (CoeffList.size_eq_succ_pred s t (CoeffList.ne_zero_of_size_pos s t hq))
      False.elim (Nat.succ_ne_zero _
        (size.symm.trans ((CoeffList.size_eq_zero_iff s t).mpr h)))))

/-- The size of a factor of a nonzero product is at most the size of the product. -/
theorem size_le_size_mul {p q : List A} (h : Not (f.poly.eqv (f.poly.mul p q) List.nil)) :
    Nat.le (size t p) (size t (f.poly.mul p q)) :=
  let s := law.semiring
  let l := law.poly
  have hp : Not (Same f.semiring p List.nil) := fun z => h
    (l.trans (l.mul_congr z (l.refl q)) (l.refl List.nil))
  have hq : Not (Same f.semiring q List.nil) := fun z => h
    (l.trans (l.mul_congr (l.refl p) z) (l.trans (l.mul_comm p List.nil) (l.refl List.nil)))
  have ep := CoeffList.size_eq_succ_pred s t hp
  have total := CoeffList.size_mul s t (law.noZeroDivisors t) ep
    (CoeffList.size_eq_succ_pred s t hq)
  Eq.subst (motive := fun n => Nat.le n (size t (f.poly.mul p q))) ep.symm
    (Eq.subst (motive := Nat.le (Nat.pred (size t p)).succ) total.symm
      (Nat.succ_le_succ (Nat.le_add_right _ _)))

/-- The size of a difference is at most any common bound of the sizes of the terms. -/
theorem size_sub_le {p q : List A} {n : Nat} (hp : Nat.le (size t p) n)
    (hq : Nat.le (size t q) n) : Nat.le (size t (f.poly.sub p q)) n :=
  let s := law.semiring
  CoeffList.size_add_le s t hp (CoeffList.size_le t (fun k hk =>
    law.ring.trans (CoeffList.coeff_neg law.ring q k)
      (law.ring.trans (law.ring.neg_congr ((CoeffList.size_le_iff s t).mp hq k hk))
        law.ring.neg_zero)))

include t in
/-- A product with a nonzero left factor is zero only if its right factor is zero. -/
theorem eq_zero_of_mul {b x : List A} (hb : Not (f.poly.eqv b List.nil))
    (h : f.poly.eqv (f.poly.mul b x) List.nil) : f.poly.eqv x List.nil :=
  (noZeroDivisors t law h).elim (fun z => False.elim (hb z)) (fun z => z)

include t in
/-- The product of two nonzero polynomials is not zero. -/
theorem mul_ne_zero {p q : List A} (hp : Not (f.poly.eqv p List.nil))
    (hq : Not (f.poly.eqv q List.nil)) : Not (f.poly.eqv (f.poly.mul p q) List.nil) :=
  fun h => hq (eq_zero_of_mul t law hp h)

/-- A difference is zero only between equal polynomials. -/
theorem eqv_of_sub_eq_zero {p q : List A} (h : f.poly.eqv (f.poly.sub p q) List.nil) :
    f.poly.eqv p q :=
  law.poly.sub_eq_zero_iff.mp (law.poly.trans h
    (law.poly.symm (CoeffList.C_zero law.semiring)))

include t in
/-- A nonzero factor can be cancelled. -/
theorem mul_left_cancel {b x y : List A} (hb : Not (f.poly.eqv b List.nil))
    (h : f.poly.eqv (f.poly.mul b x) (f.poly.mul b y)) : f.poly.eqv x y :=
  let l := law.poly
  eqv_of_sub_eq_zero law (eq_zero_of_mul t law hb
    (l.trans (proveOf l (vars f b x y b b b b b) (e0.mul (e1.sub e2)) .zero .one
        (e0.mul e1) (e0.mul e2) h rfl) (CoeffList.C_zero law.semiring)))

/-- Quotient and remainder are determined by the division identity and by the size of the remainder
being below that of the divisor. -/
theorem division_unique {b q r q' r' : List A}
    (h : f.poly.eqv (f.poly.add (f.poly.mul b q) r) (f.poly.add (f.poly.mul b q') r'))
    (hr : Nat.lt (size t r) (size t b)) (hr' : Nat.lt (size t r') (size t b)) :
    And (f.poly.eqv q q') (f.poly.eqv r r') :=
  let s := law.semiring
  let l := law.poly
  let d := f.poly.sub q q'
  have hb : Not (f.poly.eqv b List.nil) := CoeffList.ne_zero_of_size_pos s t
    (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le (size t r))) hr)
  have whole := CoeffList.size_eq_succ_pred s t hb
  have below {n : Nat} (h : Nat.lt n (size t b)) : Nat.le n (Nat.pred (size t b)) :=
    Nat.le_of_succ_le_succ (Eq.subst (motive := Nat.le n.succ) whole h)
  have product : f.poly.eqv (f.poly.mul b d) (f.poly.sub r' r) :=
    proveOf l (vars f b q r q' r' b b b) (e0.mul (e1.sub e3)) (e4.sub e2) .one
      ((e0.mul e1).add e2) ((e0.mul e3).add e4) h rfl
  have small : Nat.lt (size t (f.poly.mul b d)) (size t b) :=
    Eq.subst (motive := Nat.lt (size t (f.poly.mul b d))) whole.symm
      (Nat.succ_le_succ (Eq.subst (motive := fun n => Nat.le n (Nat.pred (size t b)))
        (CoeffList.size_congr s t product).symm (size_sub_le t law (below hr') (below hr))))
  have zero : f.poly.eqv (f.poly.mul b d) List.nil :=
    (CoeffList.zero_or_size_pos s t (f.poly.mul b d)).elim (fun z => z)
      (fun pos => False.elim (Nat.lt_irrefl _ (Nat.le_trans small
        (size_le_size_mul t law (CoeffList.ne_zero_of_size_pos s t pos)))))
  have same : f.poly.eqv q q' := eqv_of_sub_eq_zero law (eq_zero_of_mul t law hb zero)
  And.intro same (l.add_left_cancel
    (l.trans h (l.add_congr (l.mul_congr (l.refl b) (l.symm same)) (l.refl r'))))

/-- Every quotient and remainder with the division identity and a remainder smaller than the divisor
are the computed ones. -/
theorem divMod_unique {a b q r : List A} (h : f.poly.eqv a (f.poly.add (f.poly.mul b q) r))
    (hr : Nat.lt (size t r) (size t b)) :
    And (f.poly.eqv q (divMod f t a b).quotient) (f.poly.eqv r (divMod f t a b).remainder) :=
  division_unique t law (law.poly.trans (law.poly.symm h) (divMod_eqv t law a b)) hr
    (size_remainder_lt t law a (CoeffList.ne_zero_of_size_pos law.semiring t
      (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le (size t r))) hr)))

/-- A nonzero polynomial divides another exactly when the computed remainder is zero. -/
theorem divides_iff_remainder {a b : List A} (hb : Not (f.poly.eqv b List.nil)) :
    Iff (f.poly.Divides b a) (f.poly.eqv (divMod f t a b).remainder List.nil) :=
  let l := law.poly
  Iff.intro
    (fun h => h.elim (fun c hc => l.symm (divMod_unique t law (q := c) (r := List.nil)
      (l.trans hc (l.trans (l.refl (f.poly.mul b c))
        (l.add_comm List.nil (f.poly.mul b c))))
      (CoeffList.size_pos law.semiring t hb)).right))
    (fun h => ⟨(divMod f t a b).quotient, l.trans (divMod_eqv t law a b)
      (l.trans (l.add_congr (l.refl _) h) (l.add_comm _ List.nil))⟩)

/-- If a polynomial divides another, the computed quotient is the other factor. This holds for every
divisor, also for zero. -/
theorem eqv_mul_quotient {a b : List A} (h : f.poly.Divides b a) :
    f.poly.eqv a (f.poly.mul b (divMod f t a b).quotient) :=
  let l := law.poly
  (CoeffList.zero_or_size_pos law.semiring t b).elim
    (fun z => h.elim (fun c hc => l.trans hc
      (l.trans (l.mul_congr z (l.refl c))
        (l.trans (l.refl List.nil) (l.symm (l.mul_congr z (l.refl _)))))))
    (fun pos =>
      have hb := CoeffList.ne_zero_of_size_pos law.semiring t pos
      l.trans (divMod_eqv t law a b)
        (l.trans (l.add_congr (l.refl _) ((divides_iff_remainder t law hb).mp h))
          (l.add_comm _ List.nil)))

include t in
/-- It is decided whether a polynomial divides another. -/
theorem divides_or_not (b a : List A) : Or (f.poly.Divides b a) (Not (f.poly.Divides b a)) :=
  let l := law.poly
  have decide (p : List A) : Or (f.poly.eqv p List.nil) (Not (f.poly.eqv p List.nil)) :=
    (CoeffList.zero_or_size_pos law.semiring t p).elim Or.inl
      (fun h => Or.inr (CoeffList.ne_zero_of_size_pos law.semiring t h))
  (decide b).elim
    (fun z => (decide a).elim
      (fun h => Or.inl ⟨List.nil, l.trans h (l.symm (l.mul_comm b List.nil))⟩)
      (fun h => Or.inr (fun d => h (d.elim (fun c hc =>
        l.trans hc (l.mul_congr z (l.refl c)))))))
    (fun hb => (decide (divMod f t a b).remainder).elim
      (fun h => Or.inl ((divides_iff_remainder t law hb).mpr h))
      (fun h => Or.inr (fun d => h ((divides_iff_remainder t law hb).mp d))))

/-- A divisor of a nonzero polynomial is at most as large. -/
theorem size_le_of_divides {a b : List A} (h : f.poly.Divides a b)
    (hb : Not (f.poly.eqv b List.nil)) : Nat.le (size t a) (size t b) :=
  h.elim (fun _ hc => Eq.subst (motive := Nat.le (size t a))
    (CoeffList.size_congr law.semiring t hc).symm
    (size_le_size_mul t law (fun z => hb (law.poly.trans hc z))))

end FieldPolynomial

end Omega
