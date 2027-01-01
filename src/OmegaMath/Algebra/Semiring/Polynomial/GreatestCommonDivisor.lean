/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Semiring.Polynomial.Division

/-!
Omega original.

The extended Euclidean algorithm for polynomials over a field with a Boolean test for zero. It
returns the monic greatest common divisor `g` of `a` and `b`, polynomials `u` and `v` with
`u a + v b = g`, and the quotients of `a` and `b` by `g`. A constant greatest common divisor is the
same as the existence of a combination `u a + v b = 1`.
-/

noncomputable section

@[expose] public section

namespace Omega.FieldPolynomial

open Polynomial (Expr Variables prove proveOf proveOf₂ e0 e1 e2 e3 e4 e5 e6 e7)
open CoeffList (Same coeff add mul smul neg C X trim size lead)

variable {A : Type} {relation : A → A → Prop} (f : FieldOps A relation)
variable (t : f.semiring.ZeroTest)

private def vars (a b c d e g h i : List A) : Variables (List A) :=
  .cons a (.cons b (.cons c (.cons d (.cons e (.cons g (.cons h (.cons i (.nil f.poly))))))))

/-! ### Constants and monic polynomials -/

/-- The multiple of a nonzero polynomial with highest coefficient one; zero for the zero
polynomial. -/
def monic (p : List A) : List A :=
  trim t (smul f.semiring (t.reduce (f.inv (lead t p))) p)

section Constants

variable {f} (law : f.Laws)
include law

/-- A polynomial of size at most one is the constant polynomial of its coefficient of degree
zero. -/
theorem eqv_C_of_size_le_one {p : List A} (h : Nat.le (size t p) Nat.zero.succ) :
    f.poly.eqv p (C (coeff f.semiring p Nat.zero)) :=
  fun k => Nat.rec (motive := fun k => f.semiring.eqv (coeff f.semiring p k)
      (coeff f.semiring (C (coeff f.semiring p Nat.zero)) k))
    (law.semiring.refl (coeff f.semiring p Nat.zero))
    (fun k _ => CoeffList.coeff_eq_zero_of_size_le law.semiring t
      (Nat.le_trans h (Nat.succ_le_succ (Nat.zero_le k)))) k

/-- The product of two constant polynomials is the constant polynomial of the product. -/
theorem C_mul (a b : A) : f.poly.eqv (f.poly.mul (C a) (C b)) (C (f.ring.mul a b)) :=
  law.poly.symm ((CoeffList.C_isHom law.semiring).map_mul a b)

/-- The constant polynomial of a nonzero element divides one. -/
theorem C_divides_one {c : A} (h : Not (f.ring.eqv c f.ring.zero)) :
    f.poly.Divides (C c) f.poly.one :=
  ⟨C (f.inv c), law.poly.symm (law.poly.trans (C_mul law c (f.inv c))
    ((CoeffList.C_isHom law.semiring).congr (law.mul_inv h)))⟩

/-- The polynomial one is not zero. -/
theorem one_ne_zero : Not (f.poly.eqv f.poly.one List.nil) :=
  fun h => law.one_ne_zero (h Nat.zero)

/-- The polynomial one has size one. -/
theorem size_one : Eq (size t f.poly.one) Nat.zero.succ :=
  CoeffList.size_eq_succ law.semiring t law.one_ne_zero
    (fun _ hk => Nat.le.rec (n := Nat.zero.succ)
      (motive := fun k _ => f.semiring.eqv (coeff f.semiring (C f.ring.one) k) f.semiring.zero)
      (law.semiring.refl _) (fun _ _ => law.semiring.refl _) hk)

/-- The divisors of one are exactly the polynomials of size one, that is, the nonzero
constants. -/
theorem divides_one_iff {p : List A} :
    Iff (f.poly.Divides p f.poly.one) (Eq (size t p) Nat.zero.succ) :=
  Iff.intro
    (fun h => Nat.le_antisymm
      (Eq.subst (motive := Nat.le (size t p)) (size_one t law)
        (size_le_of_divides t law h (one_ne_zero law)))
      (CoeffList.size_pos law.semiring t (fun z => h.elim (fun c hc => one_ne_zero law
        (law.poly.trans hc (law.poly.mul_congr z (law.poly.refl c)))))))
    (fun h => CommRingOps.Divides.congr law.poly
      (law.poly.symm (eqv_C_of_size_le_one t law
        (Eq.subst (motive := Nat.le (size t p)) h (Nat.le_refl (size t p)))))
      (law.poly.refl f.poly.one)
      (C_divides_one law (CoeffList.coeff_ne_zero_of_size law.semiring t h)))

/-- The monic multiple is the product with the inverse of the highest coefficient. -/
theorem monic_eqv (p : List A) :
    f.poly.eqv (monic f t p) (f.poly.mul (C (f.inv (lead t p))) p) :=
  let l := law.poly
  l.trans (CoeffList.same_trim law.semiring t _)
    (l.trans (CoeffList.smul_eqv law.semiring _ p)
      (l.mul_congr ((CoeffList.C_isHom law.semiring).congr (t.reduce_eqv (f.inv (lead t p))))
        (l.refl p)))

/-- Every polynomial is its monic multiple times its highest coefficient. -/
theorem eqv_monic_mul (p : List A) :
    f.poly.eqv p (f.poly.mul (monic f t p) (C (lead t p))) :=
  let l := law.poly
  (CoeffList.zero_or_size_pos law.semiring t p).elim
    (fun z =>
      have m : f.poly.eqv (monic f t p) List.nil :=
        l.trans (monic_eqv t law p) (l.trans (l.mul_comm _ p) (l.mul_congr z (l.refl _)))
      l.trans z (l.trans (l.refl List.nil) (l.symm (l.mul_congr m (l.refl (C (lead t p)))))))
    (fun pos =>
      have h := CoeffList.lead_ne_zero law.semiring t
        (CoeffList.ne_zero_of_size_pos law.semiring t pos)
      have unit : f.poly.eqv (f.poly.mul (C (f.inv (lead t p))) (C (lead t p))) f.poly.one :=
        l.trans (C_mul law _ _) ((CoeffList.C_isHom law.semiring).congr
          (law.ring.trans (law.ring.mul_comm _ _) (law.mul_inv h)))
      l.symm (l.trans (l.mul_congr (monic_eqv t law p) (l.refl (C (lead t p))))
        (l.trans (proveOf l (vars f (C (f.inv (lead t p))) p (C (lead t p)) p p p p p)
          ((e0.mul e1).mul e2) (e1.mul .one) e1 (e0.mul e2) .one unit rfl) (l.mul_one p))))

/-- The highest coefficient of a multiple by a constant. -/
theorem lead_C_mul {c : A} (h : Not (f.ring.eqv c f.ring.zero)) (p : List A) :
    f.ring.eqv (lead t (f.poly.mul (C c) p)) (f.ring.mul c (lead t p)) :=
  let s := law.semiring
  have at_degree (k : Nat) : f.ring.eqv (coeff f.semiring (f.poly.mul (C c) p) k)
      (f.ring.mul c (coeff f.semiring p k)) :=
    law.ring.trans (law.ring.symm (CoeffList.smul_eqv s c p k)) (CoeffList.coeff_smul s c p k)
  have same : Eq (size t (f.poly.mul (C c) p)) (size t p) := Nat.le_antisymm
    (CoeffList.size_le t (fun k hk => law.ring.trans (at_degree k)
      (s.mul_of_right_zero c (CoeffList.coeff_eq_zero_of_size_le s t hk))))
    (CoeffList.size_le t (fun k hk => law.eq_zero_of_mul h (law.ring.trans
      (law.ring.symm (at_degree k)) (CoeffList.coeff_eq_zero_of_size_le s t hk))))
  s.trans (CoeffList.lead_eqv s t _)
    (s.trans (Eq.subst (motive := fun n => f.ring.eqv
        (coeff f.semiring (f.poly.mul (C c) p) (Nat.pred n))
        (f.ring.mul c (coeff f.semiring p (Nat.pred (size t p))))) same.symm
        (at_degree (Nat.pred (size t p))))
      (s.mul_left c (s.symm (CoeffList.lead_eqv s t p))))

/-- The highest coefficient of a product is the product of the highest coefficients. -/
theorem lead_mul (p q : List A) :
    f.ring.eqv (lead t (f.poly.mul p q)) (f.ring.mul (lead t p) (lead t q)) :=
  let s := law.semiring
  have below (n : Nat) : Nat.le n (Nat.pred n).succ :=
    Nat.rec (motive := fun n => Nat.le n (Nat.pred n).succ) (Nat.zero_le _)
      (fun n _ => Nat.le_refl n.succ) n
  have above (p : List A) (k : Nat) (hk : Nat.lt (Nat.pred (size t p)) k) :
      f.ring.eqv (coeff f.semiring p k) f.ring.zero :=
    CoeffList.coeff_eq_zero_of_size_le s t (Nat.le_trans (below (size t p)) hk)
  (CoeffList.zero_or_size_pos s t p).elim
    (fun z => s.trans (CoeffList.lead_congr s t (law.poly.mul_congr z (law.poly.refl q)))
      (s.symm (s.mul_of_left_zero (CoeffList.lead_congr s t z) (lead t q))))
    (fun hp => (CoeffList.zero_or_size_pos s t q).elim
      (fun z => s.trans (CoeffList.lead_congr s t (law.poly.trans (law.poly.mul_comm p q)
          (law.poly.mul_congr z (law.poly.refl p))))
        (s.symm (s.mul_of_right_zero (lead t p) (CoeffList.lead_congr s t z))))
      (fun hq =>
        have whole := CoeffList.size_mul s t (law.noZeroDivisors t)
          (CoeffList.size_eq_succ_pred s t (CoeffList.ne_zero_of_size_pos s t hp))
          (CoeffList.size_eq_succ_pred s t (CoeffList.ne_zero_of_size_pos s t hq))
        s.trans (CoeffList.lead_eqv s t _)
          (Eq.subst (motive := fun n => f.ring.eqv
              (coeff f.semiring (f.poly.mul p q) (Nat.pred n)) (f.ring.mul (lead t p) (lead t q)))
            whole.symm
            (s.trans (CoeffList.coeff_mul_top s (above p) (above q))
              (s.symm (s.mul_congr (CoeffList.lead_eqv s t p) (CoeffList.lead_eqv s t q)))))))

/-- The highest coefficient of the polynomial one is one. -/
theorem lead_one : f.ring.eqv (lead t f.poly.one) f.ring.one :=
  law.ring.trans (CoeffList.lead_eqv law.semiring t f.poly.one)
    (law.semiring.of_eq (congrArg (fun n => coeff f.semiring f.poly.one (Nat.pred n))
      (size_one t law)))

/-- The monic multiple of a nonzero polynomial has the highest coefficient one. -/
theorem lead_monic {p : List A} (h : Not (f.poly.eqv p List.nil)) :
    f.ring.eqv (lead t (monic f t p)) f.ring.one :=
  have hl := CoeffList.lead_ne_zero law.semiring t h
  law.ring.trans (CoeffList.lead_congr law.semiring t (monic_eqv t law p))
    (law.ring.trans (lead_C_mul t law (law.inv_ne_zero hl) p)
      (law.ring.trans (law.ring.mul_comm _ _) (law.mul_inv hl)))

/-- Two polynomials with highest coefficient one that divide each other are equal. -/
theorem eqv_of_divides {p q : List A} (hp : f.ring.eqv (lead t p) f.ring.one)
    (hq : f.ring.eqv (lead t q) f.ring.one) (h : f.poly.Divides p q) (g : f.poly.Divides q p) :
    f.poly.eqv p q :=
  let l := law.poly
  have nonzero {p : List A} (hp : f.ring.eqv (lead t p) f.ring.one) :
      Not (f.poly.eqv p List.nil) := fun z => law.one_ne_zero
    (law.ring.trans (law.ring.symm hp) (CoeffList.lead_congr law.semiring t z))
  h.elim (fun c hc => g.elim (fun d hd =>
    have unit : f.poly.Divides c f.poly.one := ⟨d, mul_left_cancel t law (nonzero hp)
      (l.trans (l.mul_one p) (l.trans hd (l.trans (l.mul_congr hc (l.refl d))
        (l.mul_assoc p c d))))⟩
    have constant := eqv_C_of_size_le_one t law (Eq.subst (motive := Nat.le (size t c))
      ((divides_one_iff t law).mp unit) (Nat.le_refl (size t c)))
    let k := coeff f.semiring c Nat.zero
    have whole : f.poly.eqv q (f.poly.mul (C k) p) :=
      l.trans hc (l.trans (l.mul_congr (l.refl p) constant) (l.mul_comm p (C k)))
    have hk : Not (f.ring.eqv k f.ring.zero) := fun z => nonzero hq
      (l.trans whole (l.trans (l.mul_congr (l.trans ((CoeffList.C_isHom law.semiring).congr z)
        (CoeffList.C_zero law.semiring)) (l.refl p)) (l.refl List.nil)))
    have one : f.ring.eqv k f.ring.one :=
      law.ring.trans (law.ring.symm (law.ring.mul_one k))
        (law.ring.trans (law.ring.mul_congr (law.ring.refl k) (law.ring.symm hp))
          (law.ring.trans (law.ring.symm (lead_C_mul t law hk p))
            (law.ring.trans (law.ring.symm (CoeffList.lead_congr law.semiring t whole)) hq)))
    l.symm (l.trans whole (l.trans (l.mul_congr ((CoeffList.C_isHom law.semiring).congr one)
      (l.refl p)) (l.one_mul p)))))

end Constants

/-! ### The extended Euclidean algorithm -/

/-- A common divisor of two polynomials, the two factors that combine them to it, and the quotients
of the two polynomials by it. -/
structure ExtendedGcd (A : Type) where
  divisor : List A
  left : List A
  right : List A
  leftQuotient : List A
  rightQuotient : List A

/-- The result for the pair of `a` and zero. -/
def ExtendedGcd.last (a : List A) : ExtendedGcd A :=
  ⟨monic f t a, C (t.reduce (f.inv (lead t a))), List.nil, C (lead t a), List.nil⟩

/-- The result for the pair of `a` and `b`, from the division of `a` by `b` and the result for `b`
and the remainder. -/
def ExtendedGcd.step (d : Division A) (s : ExtendedGcd A) : ExtendedGcd A :=
  ⟨s.divisor, s.right, trim t (f.poly.sub s.left (f.poly.mul d.quotient s.right)),
    trim t (f.poly.add (f.poly.mul d.quotient s.leftQuotient) s.rightQuotient), s.leftQuotient⟩

/-- Euclid's algorithm with at most `fuel` divisions. -/
def euclid (fuel : Nat) (a b : List A) : ExtendedGcd A :=
  Nat.rec (motive := fun _ => List A → List A → ExtendedGcd A)
    (fun a _ => ExtendedGcd.last f t a)
    (fun _ rest a b => List.rec (motive := fun _ => ExtendedGcd A) (ExtendedGcd.last f t a)
      (fun _ _ _ =>
        let d := divMod f t a b
        ExtendedGcd.step f t d (rest b d.remainder)) (trim t b)) fuel a b

/-- The extended Euclidean algorithm. -/
def extendedGcd (a b : List A) : ExtendedGcd A := euclid f t (size t b) a b

/-- The greatest common divisor with highest coefficient one; zero if both polynomials are
zero. -/
def gcd (a b : List A) : List A := (extendedGcd f t a b).divisor

/-- The defining properties of the result of the extended Euclidean algorithm. -/
structure IsExtendedGcd (a b : List A) (s : ExtendedGcd A) : Prop where
  combination : f.poly.eqv (f.poly.add (f.poly.mul s.left a) (f.poly.mul s.right b)) s.divisor
  left_factor : f.poly.eqv a (f.poly.mul s.divisor s.leftQuotient)
  right_factor : f.poly.eqv b (f.poly.mul s.divisor s.rightQuotient)
  lead_eq_one : Not (f.poly.eqv s.divisor List.nil) →
    f.ring.eqv (lead t s.divisor) f.ring.one

variable {f} (law : f.Laws)
include law

private theorem last_spec (a : List A) {b : List A} (h : f.poly.eqv b List.nil) :
    IsExtendedGcd f t a b (ExtendedGcd.last f t a) :=
  let l := law.poly
  have unfold : f.poly.eqv (f.poly.mul (C (t.reduce (f.inv (lead t a)))) a) (monic f t a) :=
    l.symm (l.trans (CoeffList.same_trim law.semiring t _) (CoeffList.smul_eqv law.semiring _ a))
  ⟨l.trans (l.add_comm _ (f.poly.mul List.nil b)) (l.trans unfold (l.refl (monic f t a))),
    eqv_monic_mul t law a, l.trans h (l.symm (l.mul_comm (monic f t a) List.nil)),
    fun z => lead_monic t law (fun e => z (l.trans (l.symm unfold)
      (l.trans (l.mul_comm _ a) (l.mul_congr e (l.refl _)))))⟩

private theorem step_spec {a b : List A} {s : ExtendedGcd A}
    (h : IsExtendedGcd f t b (divMod f t a b).remainder s) :
    IsExtendedGcd f t a b (ExtendedGcd.step f t (divMod f t a b) s) :=
  let l := law.poly
  let q := (divMod f t a b).quotient
  let r := (divMod f t a b).remainder
  have whole := divMod_eqv t law a b
  have trimmed (p : List A) : f.poly.eqv (trim t p) p := CoeffList.same_trim law.semiring t p
  ⟨l.trans (l.add_congr (l.mul_congr (l.refl s.right) whole)
        (l.mul_congr (trimmed _) (l.refl b)))
      (l.trans (prove f.poly l (vars f b q r s.left s.right b b b)
        ((e4.mul ((e0.mul e1).add e2)).add ((e3.sub (e1.mul e4)).mul e0))
        ((e3.mul e0).add (e4.mul e2)) rfl) h.combination),
    l.trans (l.trans whole (l.add_congr (l.mul_congr h.left_factor (l.refl q)) h.right_factor))
      (l.trans (prove f.poly l (vars f s.divisor s.leftQuotient s.rightQuotient q b b b b)
        (((e0.mul e1).mul e3).add (e0.mul e2)) (e0.mul ((e3.mul e1).add e2)) rfl)
        (l.mul_congr (l.refl s.divisor) (l.symm (trimmed _)))),
    h.left_factor, h.lead_eq_one⟩

/-- The extended Euclidean algorithm is correct. -/
theorem extendedGcd_spec (a b : List A) : IsExtendedGcd f t a b (extendedGcd f t a b) :=
  let s := law.semiring
  have all (fuel : Nat) : ∀ a b, Nat.le (size t b) fuel → IsExtendedGcd f t a b
      (euclid f t fuel a b) :=
    Nat.rec (motive := fun fuel => ∀ a b, Nat.le (size t b) fuel →
        IsExtendedGcd f t a b (euclid f t fuel a b))
      (fun a b h => last_spec t law a ((CoeffList.size_eq_zero_iff s t).mp
        (Nat.le_antisymm h (Nat.zero_le (size t b)))))
      (fun fuel ih a b h => List.rec
        (motive := fun q => Eq (trim t b) q → IsExtendedGcd f t a b
          (List.rec (motive := fun _ => ExtendedGcd A) (ExtendedGcd.last f t a)
            (fun _ _ _ => ExtendedGcd.step f t (divMod f t a b)
              (euclid f t fuel b (divMod f t a b).remainder)) q))
        (fun e => last_spec t law a
          ((CoeffList.size_eq_zero_iff s t).mp (congrArg List.length e)))
        (fun _ q _ e => step_spec t law (ih b (divMod f t a b).remainder
          (Nat.le_of_succ_le_succ (Nat.le_trans
            (size_remainder_lt t law a (CoeffList.ne_zero_of_size_pos s t
              (Eq.subst (motive := Nat.lt Nat.zero) (congrArg List.length e).symm
                (Nat.succ_le_succ (Nat.zero_le (List.length q)))))) h)))) (trim t b) rfl) fuel
  all (size t b) a b (Nat.le_refl (size t b))

/-- The greatest common divisor is the combination of `a` and `b` with the computed factors. -/
theorem gcd_combination (a b : List A) :
    f.poly.eqv (f.poly.add (f.poly.mul (extendedGcd f t a b).left a)
      (f.poly.mul (extendedGcd f t a b).right b)) (gcd f t a b) :=
  (extendedGcd_spec t law a b).combination

/-- The greatest common divisor divides the first polynomial. -/
theorem gcd_divides_left (a b : List A) : f.poly.Divides (gcd f t a b) a :=
  ⟨_, (extendedGcd_spec t law a b).left_factor⟩

/-- The greatest common divisor divides the second polynomial. -/
theorem gcd_divides_right (a b : List A) : f.poly.Divides (gcd f t a b) b :=
  ⟨_, (extendedGcd_spec t law a b).right_factor⟩

/-- Every common divisor divides the greatest common divisor. -/
theorem divides_gcd {a b d : List A} (ha : f.poly.Divides d a) (hb : f.poly.Divides d b) :
    f.poly.Divides d (gcd f t a b) :=
  CommRingOps.Divides.congr law.poly (law.poly.refl d) (gcd_combination t law a b)
    (CommRingOps.Divides.add law.poly (CommRingOps.Divides.mul' law.poly _ ha)
      (CommRingOps.Divides.mul' law.poly _ hb))

/-- The common divisors of `a` and `b` are the divisors of their greatest common divisor. -/
theorem divides_gcd_iff {a b d : List A} : Iff (f.poly.Divides d (gcd f t a b))
    (And (f.poly.Divides d a) (f.poly.Divides d b)) :=
  Iff.intro
    (fun h => And.intro (CommRingOps.Divides.trans law.poly h (gcd_divides_left t law a b))
      (CommRingOps.Divides.trans law.poly h (gcd_divides_right t law a b)))
    (fun h => divides_gcd t law h.left h.right)

/-- The greatest common divisor is zero only if both polynomials are zero. -/
theorem gcd_eq_zero_iff {a b : List A} : Iff (f.poly.eqv (gcd f t a b) List.nil)
    (And (f.poly.eqv a List.nil) (f.poly.eqv b List.nil)) :=
  let l := law.poly
  have from_zero {c : List A} (z : f.poly.eqv (gcd f t a b) List.nil)
      (h : f.poly.Divides (gcd f t a b) c) : f.poly.eqv c List.nil :=
    h.elim (fun m hm => l.trans hm (l.mul_congr z (l.refl m)))
  Iff.intro
    (fun z => And.intro (from_zero z (gcd_divides_left t law a b))
      (from_zero z (gcd_divides_right t law a b)))
    (fun h => l.trans (l.symm (gcd_combination t law a b))
      (l.trans (l.add_congr (l.trans (l.mul_comm _ a) (l.mul_congr h.left (l.refl _)))
        (l.trans (l.mul_comm _ b) (l.mul_congr h.right (l.refl _)))) (l.refl List.nil)))

/-- The greatest common divisor of two polynomials that are not both zero has the highest
coefficient one. -/
theorem lead_gcd {a b : List A}
    (h : Not (And (f.poly.eqv a List.nil) (f.poly.eqv b List.nil))) :
    f.ring.eqv (lead t (gcd f t a b)) f.ring.one :=
  (extendedGcd_spec t law a b).lead_eq_one (fun z => h ((gcd_eq_zero_iff t law).mp z))

/-- A common divisor with highest coefficient one that every common divisor divides is the computed
one. -/
theorem gcd_unique {a b g : List A} (ha : f.poly.Divides g a) (hb : f.poly.Divides g b)
    (greatest : ∀ d, f.poly.Divides d a → f.poly.Divides d b → f.poly.Divides d g)
    (one : f.ring.eqv (lead t g) f.ring.one) : f.poly.eqv g (gcd f t a b) :=
  let l := law.poly
  have back := greatest _ (gcd_divides_left t law a b) (gcd_divides_right t law a b)
  have nonzero : Not (f.poly.eqv (gcd f t a b) List.nil) := fun z => law.one_ne_zero
    (law.ring.trans (law.ring.symm one) (CoeffList.lead_congr law.semiring t
      (back.elim (fun m hm => l.trans hm (l.mul_congr z (l.refl m))) :
        f.poly.eqv g List.nil)))
  eqv_of_divides t law one ((extendedGcd_spec t law a b).lead_eq_one nonzero)
    (divides_gcd t law ha hb) back

/-- If the greatest common divisor is constant, the computed factors combine `a` and `b` to
one. -/
theorem combination_eqv_one {a b : List A} (h : Eq (size t (gcd f t a b)) Nat.zero.succ) :
    f.poly.eqv (f.poly.add (f.poly.mul (extendedGcd f t a b).left a)
      (f.poly.mul (extendedGcd f t a b).right b)) f.poly.one :=
  let g := gcd f t a b
  have constant := eqv_C_of_size_le_one t law (Eq.subst (motive := Nat.le (size t g)) h
    (Nat.le_refl (size t g)))
  have one : f.ring.eqv (coeff f.semiring g Nat.zero) f.ring.one :=
    law.ring.trans (law.ring.symm (Eq.subst (motive := fun n => f.ring.eqv (lead t g)
        (coeff f.semiring g (Nat.pred n))) h (CoeffList.lead_eqv law.semiring t g)))
      ((extendedGcd_spec t law a b).lead_eq_one (CoeffList.ne_zero_of_size_pos law.semiring t
        (Eq.subst (motive := Nat.lt Nat.zero) h.symm (Nat.le_refl Nat.zero.succ))))
  law.poly.trans (gcd_combination t law a b)
    (law.poly.trans constant ((CoeffList.C_isHom law.semiring).congr one))

/-- Two polynomials combine to one exactly when their greatest common divisor is constant. -/
theorem comaximal_iff {a b : List A} :
    Iff (f.poly.Comaximal a b) (Eq (size t (gcd f t a b)) Nat.zero.succ) :=
  Iff.intro
    (fun h => (divides_one_iff t law).mp
      (CommRingOps.Comaximal.unit law.poly
        (CommRingOps.Comaximal.of_divides law.poly h (gcd_divides_left t law a b)
          (CommRingOps.Divides.refl law.poly b)) (gcd_divides_right t law a b)))
    (fun h => ⟨_, ⟨_, combination_eqv_one t law h⟩⟩)

end Omega.FieldPolynomial
