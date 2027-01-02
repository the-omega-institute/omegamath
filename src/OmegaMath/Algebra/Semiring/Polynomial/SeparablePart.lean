/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Semiring.Polynomial.Derivative
public import OmegaMath.Algebra.Semiring.Polynomial.GreatestCommonDivisor

/-!
Omega original.

A polynomial `q` over a field is separable when some combination `u q + v q'` with its derivative
is one. For every nonzero `p` the quotient `q` of `p` by the greatest common divisor `g` of `p` and
`p'` is separable, in every characteristic. In characteristic zero `p` divides the power of `q`
whose exponent is the size of `g`. The proofs use no irreducible factors.
-/

noncomputable section

@[expose] public section

namespace Omega.FieldPolynomial

open Polynomial (Expr Variables prove proveOf proveOf₂ e0 e1 e2 e3 e4 e5 e6 e7)
open CoeffList (Same coeff C trim size lead derivative)
open CommRingOps (Divides Comaximal)

variable {A : Type} {relation : A → A → Prop} (f : FieldOps A relation)
variable (t : f.semiring.ZeroTest)

private def vars (a b c d e g h i : List A) : Variables (List A) :=
  .cons a (.cons b (.cons c (.cons d (.cons e (.cons g (.cons h (.cons i (.nil f.poly))))))))

/-- Some combination of the polynomial and its derivative is one. -/
def Separable (q : List A) : Prop := f.poly.Comaximal q (derivative f.semiring q)

/-- The powers of a polynomial. -/
abbrev power (q : List A) (n : Nat) : List A := f.poly.toCommSemiringOps.pow q n

/-- The monic quotient of `p` by the greatest common divisor of `p` and its derivative. In
characteristic zero it has the same irreducible factors as `p`, each of them once. -/
def separablePart (p : List A) : List A :=
  monic f t (extendedGcd f t p (derivative f.semiring p)).leftQuotient

/-- The other factor of `p`, a constant multiple of the greatest common divisor of `p` and its
derivative. -/
def repeatedPart (p : List A) : List A :=
  let s := extendedGcd f t p (derivative f.semiring p)
  trim t (CoeffList.smul f.semiring (lead t s.leftQuotient) s.divisor)

/-- The size of the greatest common divisor of `p` and its derivative: one more than the degree of
the repeated part. -/
def separableExponent (p : List A) : Nat := size t (gcd f t p (derivative f.semiring p))

variable {f} (law : f.Laws)
include law

/-! ### Preparations -/

/-- The product rule in the ring of polynomials. -/
theorem derivative_mul (p q : List A) : f.poly.eqv (derivative f.semiring (f.poly.mul p q))
    (f.poly.add (f.poly.mul p (derivative f.semiring q))
      (f.poly.mul (derivative f.semiring p) q)) :=
  CoeffList.derivative_mul law.semiring p q

/-- A product is not zero only if both factors are not zero. -/
theorem factors_ne_zero {p q r : List A} (h : f.poly.eqv p (f.poly.mul q r))
    (hp : Not (f.poly.eqv p List.nil)) :
    And (Not (f.poly.eqv q List.nil)) (Not (f.poly.eqv r List.nil)) :=
  let l := law.poly
  And.intro
    (fun z => hp (l.trans h (l.trans (l.mul_congr z (l.refl r)) (l.refl List.nil))))
    (fun z => hp (l.trans h (l.trans (l.mul_comm q r)
      (l.trans (l.mul_congr z (l.refl q)) (l.refl List.nil)))))

include t in
/-- If a nonzero polynomial is the product of `e` and `c` and `e` is not constant, then `c` is
smaller. -/
theorem size_lt_of_factor {b e c : List A} (h : f.poly.eqv b (f.poly.mul e c))
    (hb : Not (f.poly.eqv b List.nil)) (he : Not (f.poly.Divides e f.poly.one)) :
    Nat.lt (size t c) (size t b) :=
  let s := law.semiring
  have parts := factors_ne_zero law h hb
  let m := Nat.pred (size t e)
  let n := Nat.pred (size t c)
  have em : Eq (size t e) m.succ := CoeffList.size_eq_succ_pred s t parts.left
  have en : Eq (size t c) n.succ := CoeffList.size_eq_succ_pred s t parts.right
  have total : Eq (size t b) (m.add n).succ := (CoeffList.size_congr s t h).trans
    (CoeffList.size_mul s t (law.noZeroDivisors t) em en)
  Nat.lt_of_not_ge (fun ge => he ((divides_one_iff t law).mpr (em.trans (congrArg Nat.succ
    (Nat.add_right_cancel ((Nat.le_antisymm (Nat.le_of_succ_le_succ
      (Eq.subst (motive := Nat.le (m.add n).succ) en
        (Eq.subst (motive := fun k => Nat.le k (size t c)) total ge)))
      (Nat.le_add_left n m)).trans (Nat.zero_add n).symm))))))

/-! ### The quotient by the greatest common divisor with the derivative -/

/-- If `e` divides `e' a`, then `(e ^ j h)' e` is a multiple `e ^ j k` with `k a` divisible
by `e`. -/
private theorem power_rule {e a : List A} (he : f.poly.Divides e
    (f.poly.mul (derivative f.semiring e) a)) (h : List A) (j : Nat) :
    Exists (fun k => And
      (f.poly.eqv (f.poly.mul (derivative f.semiring (f.poly.mul (power f e j) h)) e)
        (f.poly.mul (power f e j) k)) (f.poly.Divides e (f.poly.mul k a))) :=
  let l := law.poly
  let D := derivative f.semiring
  Nat.rec (motive := fun j => Exists (fun k => And
      (f.poly.eqv (f.poly.mul (D (f.poly.mul (power f e j) h)) e) (f.poly.mul (power f e j) k))
      (f.poly.Divides e (f.poly.mul k a))))
    ⟨f.poly.mul (D h) e, And.intro
      (l.trans (l.mul_congr (CoeffList.derivative_congr law.semiring (l.one_mul h)) (l.refl e))
        (l.symm (l.one_mul (f.poly.mul (D h) e))))
      (Divides.congr l (l.refl e) (prove f.poly l (vars f e (D h) a e e e e e)
        (e0.mul (e1.mul e2)) ((e1.mul e0).mul e2) rfl)
        (Divides.mul_right l e (f.poly.mul (D h) a)))⟩
    (fun j ih => ih.elim (fun k hk =>
      let p := power f e j
      let u := f.poly.mul p h
      ⟨f.poly.add k (f.poly.mul (D e) h), And.intro
        (l.trans (l.mul_congr (l.trans
            (CoeffList.derivative_congr law.semiring (l.mul_assoc e p h))
            (derivative_mul law e u)) (l.refl e))
          (proveOf l (vars f e p h k (D e) (D u) a a)
            (((e0.mul e5).add (e4.mul (e1.mul e2))).mul e0)
            ((e0.mul e1).mul (e3.add (e4.mul e2))) e0 (e5.mul e0) (e1.mul e3) hk.left rfl))
        (Divides.congr l (l.refl e) (prove f.poly l (vars f k a (D e) h e e e e)
          ((e0.mul e1).add ((e2.mul e1).mul e3)) ((e0.add (e2.mul e3)).mul e1) rfl)
          (Divides.add l hk.right (Divides.mul l he h)))⟩)) j

include t in
/-- Let `p = g q` and `p' = g w` with a combination of `q` and `w` equal to one, and let `p` be
nonzero. Then `q` is separable. -/
theorem separable_of_factors {p g q w : List A} (hp : Not (f.poly.eqv p List.nil))
    (h : f.poly.eqv p (f.poly.mul g q)) (hw : f.poly.eqv (derivative f.semiring p)
      (f.poly.mul g w)) (coprime : f.poly.Comaximal q w) : Separable f q :=
  let l := law.poly
  let D := derivative f.semiring
  let e := gcd f t q (D q)
  let z := f.poly.sub w (D q)
  have hg := (factors_ne_zero law h hp).left
  have rule : f.poly.eqv (f.poly.mul g z) (f.poly.mul (D g) q) :=
    proveOf l (vars f g q w (D q) (D g) g g g) (e0.mul (e2.sub e3)) (e4.mul e1) .one
      (e0.mul e2) ((e0.mul e3).add (e4.mul e1)) (l.trans (l.symm hw)
        (l.trans (CoeffList.derivative_congr law.semiring h) (derivative_mul law g q))) rfl
  have unit : f.poly.Divides e f.poly.one :=
    (divides_or_not t law e f.poly.one).elim (fun h => h) (fun he =>
      (gcd_divides_left t law q (D q)).elim (fun a ha =>
        have inner : f.poly.Divides e (f.poly.mul (D e) a) :=
          Divides.of_add l (Divides.congr l (l.refl e)
            (l.trans (CoeffList.derivative_congr law.semiring ha) (derivative_mul law e a))
            (gcd_divides_right t law q (D q))) (Divides.mul_right l e (D a))
        have apart : f.poly.Comaximal e z := Comaximal.add_right l
          (Comaximal.of_divides l coprime ⟨a, ha⟩ (Divides.refl l w))
          (Divides.neg l (gcd_divides_right t law q (D q)))
        have descent (n : Nat) : ∀ j k, Nat.le (size t k) n →
            f.poly.eqv g (f.poly.mul (power f e j) k) → False :=
          Nat.rec (motive := fun n => ∀ j k, Nat.le (size t k) n →
              f.poly.eqv g (f.poly.mul (power f e j) k) → False)
            (fun _ k small hk => (factors_ne_zero law hk hg).right
              ((CoeffList.size_eq_zero_iff law.semiring t).mp
                (Nat.le_antisymm small (Nat.zero_le (size t k)))))
            (fun _ ih j k small hk =>
              have parts := factors_ne_zero law hk hg
              (power_rule law inner k j).elim (fun m hm =>
                have same : f.poly.eqv (f.poly.mul k z) (f.poly.mul m a) :=
                  mul_left_cancel t law parts.left
                    (l.trans (l.symm (l.mul_assoc (power f e j) k z))
                      (l.trans (l.mul_congr (l.symm hk) (l.refl z)) (l.trans rule
                        (l.trans (l.mul_congr (CoeffList.derivative_congr law.semiring hk) ha)
                          (l.trans (l.symm (l.mul_assoc _ e a))
                            (l.trans (l.mul_congr hm.left (l.refl a))
                              (l.mul_assoc (power f e j) m a)))))))
                have divides : f.poly.Divides e k := Comaximal.divides l apart
                  (Divides.congr l (l.refl e) (l.trans (l.symm same) (l.mul_comm k z)) hm.right)
                divides.elim (fun c hc => ih j.succ c
                  (Nat.le_of_succ_le_succ
                    (Nat.le_trans (size_lt_of_factor t law hc parts.right he) small))
                  (l.trans hk (l.trans (l.mul_congr (l.refl (power f e j)) hc)
                    (prove f.poly l (vars f e (power f e j) c e e e e e)
                      (e1.mul (e0.mul e2)) ((e0.mul e1).mul e2) rfl)))))) n
        False.elim (descent (size t g) Nat.zero g (Nat.le_refl _) (l.symm (l.one_mul g)))))
  (comaximal_iff t law).mpr ((divides_one_iff t law).mp unit)

/-! ### Separable polynomials -/

namespace Separable

/-- Every divisor of a separable polynomial is separable. -/
theorem of_divides {q d : List A} (h : Separable f q) (hd : f.poly.Divides d q) :
    Separable f d :=
  let l := law.poly
  let D := derivative f.semiring
  hd.elim (fun a ha => h.elim (fun u h => h.elim (fun v h =>
    ⟨f.poly.add (f.poly.mul u a) (f.poly.mul v (D a)), f.poly.mul v a, l.trans
      (l.trans (prove f.poly l (vars f d a u v (D d) (D a) a a)
          ((((e2.mul e1).add (e3.mul e5)).mul e0).add ((e3.mul e1).mul e4))
          ((e2.mul (e0.mul e1)).add (e3.mul ((e0.mul e5).add (e4.mul e1)))) rfl)
        (l.symm (l.add_congr (l.mul_congr (l.refl u) ha) (l.mul_congr (l.refl v)
          (l.trans (CoeffList.derivative_congr law.semiring ha)
            (derivative_mul law d a)))))) h⟩)))

/-- Two polynomials whose product is separable combine to one. -/
theorem comaximal {q a b : List A} (h : Separable f q) (hq : f.poly.eqv q (f.poly.mul a b)) :
    f.poly.Comaximal a b :=
  let l := law.poly
  let D := derivative f.semiring
  h.elim (fun u h => h.elim (fun v h =>
    ⟨f.poly.mul v (D b), f.poly.add (f.poly.mul u a) (f.poly.mul v (D a)), l.trans
      (l.trans (prove f.poly l (vars f a b u v (D a) (D b) a a)
          (((e3.mul e5).mul e0).add (((e2.mul e0).add (e3.mul e4)).mul e1))
          ((e2.mul (e0.mul e1)).add (e3.mul ((e0.mul e5).add (e4.mul e1)))) rfl)
        (l.symm (l.add_congr (l.mul_congr (l.refl u) hq) (l.mul_congr (l.refl v)
          (l.trans (CoeffList.derivative_congr law.semiring hq) (derivative_mul law a b)))))) h⟩))

/-- The product of two separable polynomials that combine to one is separable. -/
theorem mul {a b : List A} (ha : Separable f a) (hb : Separable f b)
    (h : f.poly.Comaximal a b) : Separable f (f.poly.mul a b) :=
  let l := law.poly
  let D := derivative f.semiring
  let x := f.poly.add (f.poly.mul a (D b)) (f.poly.mul (D a) b)
  have left : f.poly.Comaximal a x := Comaximal.congr l (l.refl a) (l.add_comm _ _)
    (Comaximal.add_right l (Comaximal.mul l ha h) (Divides.mul_right l a (D b)))
  have right : f.poly.Comaximal b x := Comaximal.add_right l
    (Comaximal.mul l (Comaximal.symm l h) hb) (Divides.mul_left l (D a) b)
  Comaximal.congr l (l.refl (f.poly.mul a b)) (l.symm (derivative_mul law a b))
    (Comaximal.symm l (Comaximal.mul l (Comaximal.symm l left) (Comaximal.symm l right)))

/-- If the square of `d` divides a separable polynomial, then `d` is a nonzero constant: no factor
is repeated. -/
theorem divides_one_of_square {q d : List A} (h : Separable f q)
    (hd : f.poly.Divides (f.poly.mul d d) q) : f.poly.Divides d f.poly.one :=
  let l := law.poly
  hd.elim (fun c hc => Comaximal.unit l
    (comaximal law h (l.trans hc (l.mul_assoc d d c))) (Divides.mul_right l d c))

include t in
/-- A separable divisor of a power of `q` divides `q`. -/
theorem divides_of_divides_power {q d : List A} (h : Separable f d) {n : Nat}
    (hd : f.poly.Divides d (power f q n)) : f.poly.Divides d q :=
  let l := law.poly
  let e := gcd f t d q
  (gcd_divides_left t law d q).elim (fun a ha =>
    let x := gcd f t a q
    have apart : f.poly.Comaximal e a := comaximal law h ha
    have common : f.poly.Divides x e := divides_gcd t law
      (Divides.congr l (l.refl x) (l.symm ha)
        (Divides.mul' l e (gcd_divides_left t law a q))) (gcd_divides_right t law a q)
    have unit : f.poly.Divides x f.poly.one := Comaximal.unit l
      (Comaximal.of_divides l (Comaximal.symm l apart) (gcd_divides_left t law a q)
        (Divides.refl l e)) common
    have coprime : f.poly.Comaximal a q :=
      (comaximal_iff t law).mpr ((divides_one_iff t law).mp unit)
    have one : f.poly.Divides a f.poly.one := Comaximal.unit l (Comaximal.pow l coprime n)
      (Divides.trans l (Divides.congr l (l.refl a) (l.symm ha) (Divides.mul_left l e a)) hd)
    Divides.congr l (l.symm ha) (l.mul_one q) (Divides.congr l (l.mul_comm a e) (l.mul_comm _ q)
      (Divides.mul_mul l one (gcd_divides_right t law d q))))

end Separable

include t in
/-- A polynomial is separable exactly when its greatest common divisor with its derivative is
constant. -/
theorem separable_iff_gcd {q : List A} : Iff (Separable f q)
    (Eq (size t (gcd f t q (derivative f.semiring q))) Nat.zero.succ) := comaximal_iff t law

/-! ### Characteristic zero -/

include t in
/-- In characteristic zero a divisor of its own derivative is constant. -/
private theorem divides_one_of_derivative (free : f.semiring.TorsionFree) {h : List A}
    (hh : Not (f.poly.eqv h List.nil)) (hd : f.poly.Divides h (derivative f.semiring h)) :
    f.poly.Divides h f.poly.one :=
  let s := law.semiring
  have small : Nat.le (size t (derivative f.semiring h)) (Nat.pred (size t h)) :=
    CoeffList.size_derivative_le s t h
  have constant : Nat.le (size t h) Nat.zero.succ :=
    (CoeffList.derivative_eq_zero_iff s t free).mp
      ((CoeffList.zero_or_size_pos s t (derivative f.semiring h)).elim (fun z => z)
        (fun pos => False.elim (Nat.lt_irrefl (Nat.pred (size t h))
          (Eq.subst (motive := fun n => Nat.le n (Nat.pred (size t h)))
            (CoeffList.size_eq_succ_pred s t hh) (Nat.le_trans
              (size_le_of_divides t law hd (CoeffList.ne_zero_of_size_pos s t pos)) small)))))
  (divides_one_iff t law).mpr (Nat.le_antisymm constant (CoeffList.size_pos s t hh))

/-- In characteristic zero a polynomial of degree at most `n` that divides `h' q` divides
`q ^ n`. -/
private theorem divides_power_of_derivative (free : f.semiring.TorsionFree) (q : List A)
    (n : Nat) : ∀ h, Nat.le (size t h) n.succ → Not (f.poly.eqv h List.nil) →
      f.poly.Divides h (f.poly.mul (derivative f.semiring h) q) →
        f.poly.Divides h (power f q n) :=
  let l := law.poly
  let D := derivative f.semiring
  have unit {h : List A} (k : f.poly.Divides h f.poly.one) (p : List A) : f.poly.Divides h p :=
    Divides.trans l k (Divides.one l p)
  Nat.rec (motive := fun n => ∀ h, Nat.le (size t h) n.succ → Not (f.poly.eqv h List.nil) →
      f.poly.Divides h (f.poly.mul (D h) q) → f.poly.Divides h (power f q n))
    (fun _ small hh _ => unit ((divides_one_iff t law).mpr (Nat.le_antisymm small
      (CoeffList.size_pos law.semiring t hh))) _)
    (fun _ ih h small hh hd =>
      let e := gcd f t h q
      (divides_or_not t law e f.poly.one).elim
        (fun he => unit (divides_one_of_derivative t law free hh
          (Comaximal.divides l ((comaximal_iff t law).mpr ((divides_one_iff t law).mp he))
            (Divides.congr l (l.refl h) (l.mul_comm (D h) q) hd))) _)
        (fun he => (gcd_divides_left t law h q).elim (fun k hk =>
          (gcd_divides_right t law h q).elim (fun m hm => hd.elim (fun c hc =>
            have parts := factors_ne_zero law hk hh
            have cancelled : f.poly.eqv (f.poly.mul (D k) q)
                (f.poly.mul k (f.poly.sub c (f.poly.mul (D e) m))) :=
              mul_left_cancel t law parts.left (proveOf₂ l (vars f e k (D e) (D k) q m c e)
                (e0.mul (e3.mul e4)) (e0.mul (e1.mul (e6.sub (e2.mul e5)))) .one
                (((e0.mul e3).add (e2.mul e1)).mul e4) ((e0.mul e1).mul e6)
                (e2.mul e1).neg e4 (e0.mul e5)
                (l.trans (l.symm (l.mul_congr (l.trans
                    (CoeffList.derivative_congr law.semiring hk) (derivative_mul law e k))
                  (l.refl q))) (l.trans hc (l.mul_congr hk (l.refl c)))) hm rfl)
            Divides.congr l (l.symm hk) (l.refl _)
              (Divides.mul_mul l (gcd_divides_right t law h q)
                (ih k (Nat.le_of_succ_le_succ
                  (Nat.le_trans (size_lt_of_factor t law hk hh he) small)) parts.right
                  ⟨_, cancelled⟩))))))) n

/-- In characteristic zero, if `p = g q` is nonzero and `p' = g w`, then `p` divides the power of
`q` whose exponent is the size of `g`. -/
theorem divides_power_of_factors (free : f.semiring.TorsionFree) {p g q w : List A}
    (hp : Not (f.poly.eqv p List.nil)) (h : f.poly.eqv p (f.poly.mul g q))
    (hw : f.poly.eqv (derivative f.semiring p) (f.poly.mul g w)) :
    f.poly.Divides p (power f q (size t g)) :=
  let l := law.poly
  let D := derivative f.semiring
  have hg := (factors_ne_zero law h hp).left
  have degree := CoeffList.size_eq_succ_pred law.semiring t hg
  have rule : f.poly.eqv (f.poly.mul (D g) q) (f.poly.mul g (f.poly.sub w (D q))) :=
    proveOf l (vars f g q w (D q) (D g) g g g) (e4.mul e1) (e0.mul (e2.sub e3)) .one
      ((e0.mul e3).add (e4.mul e1)) (e0.mul e2) (l.symm (l.trans (l.symm hw)
        (l.trans (CoeffList.derivative_congr law.semiring h) (derivative_mul law g q)))) rfl
  have power : f.poly.Divides g (power f q (Nat.pred (size t g))) :=
    divides_power_of_derivative t law free q _ g (Eq.subst (motive := Nat.le (size t g)) degree
      (Nat.le_refl (size t g))) hg ⟨_, rule⟩
  Eq.subst (motive := fun n => f.poly.Divides p (FieldPolynomial.power f q n)) degree.symm
    (Divides.congr l (l.trans (l.mul_comm q g) (l.symm h)) (l.refl _)
      (Divides.mul_mul l (Divides.refl l q) power))

/-! ### The separable part -/

/-- Every polynomial is the product of its separable part and its repeated part. -/
theorem eqv_separablePart_mul (p : List A) :
    f.poly.eqv p (f.poly.mul (separablePart f t p) (repeatedPart f t p)) :=
  let l := law.poly
  let s := extendedGcd f t p (derivative f.semiring p)
  have repeated : f.poly.eqv (repeatedPart f t p)
      (f.poly.mul (C (lead t s.leftQuotient)) s.divisor) :=
    l.trans (CoeffList.same_trim law.semiring t _) (CoeffList.smul_eqv law.semiring _ _)
  l.trans (extendedGcd_spec t law p (derivative f.semiring p)).left_factor
    (l.trans (l.mul_congr (l.refl s.divisor) (eqv_monic_mul t law s.leftQuotient))
      (l.trans (prove f.poly l (vars f s.divisor (separablePart f t p) (C (lead t s.leftQuotient))
          p p p p p) (e0.mul (e1.mul e2)) (e1.mul (e2.mul e0)) rfl)
        (l.mul_congr (l.refl (separablePart f t p)) (l.symm repeated))))

/-- The separable part of a polynomial divides it. -/
theorem separablePart_divides (p : List A) : f.poly.Divides (separablePart f t p) p :=
  ⟨_, eqv_separablePart_mul t law p⟩

/-- The separable part of a nonzero polynomial has the highest coefficient one. -/
theorem lead_separablePart {p : List A} (hp : Not (f.poly.eqv p List.nil)) :
    f.ring.eqv (lead t (separablePart f t p)) f.ring.one :=
  lead_monic t law (factors_ne_zero law
    (extendedGcd_spec t law p (derivative f.semiring p)).left_factor hp).right

/-- The separable part of a nonzero polynomial is separable, in every characteristic. -/
theorem separable_separablePart {p : List A} (hp : Not (f.poly.eqv p List.nil)) :
    Separable f (separablePart f t p) :=
  let l := law.poly
  let s := extendedGcd f t p (derivative f.semiring p)
  have spec := extendedGcd_spec t law p (derivative f.semiring p)
  have hg := (factors_ne_zero law spec.left_factor hp).left
  have coprime : f.poly.Comaximal s.leftQuotient s.rightQuotient :=
    ⟨s.left, s.right, mul_left_cancel t law hg (l.trans
      (l.trans (prove f.poly l (vars f s.divisor s.leftQuotient s.rightQuotient s.left s.right
          p p p) (e0.mul ((e3.mul e1).add (e4.mul e2)))
          ((e3.mul (e0.mul e1)).add (e4.mul (e0.mul e2))) rfl)
        (l.add_congr (l.mul_congr (l.refl s.left) (l.symm spec.left_factor))
          (l.mul_congr (l.refl s.right) (l.symm spec.right_factor))))
      (l.trans spec.combination (l.symm (l.mul_one s.divisor))))⟩
  Separable.of_divides law
    (separable_of_factors t law hp spec.left_factor spec.right_factor coprime)
    ⟨_, eqv_monic_mul t law s.leftQuotient⟩

/-- In characteristic zero a nonzero polynomial divides a power of its separable part. The exponent
is the size of the greatest common divisor of the polynomial and its derivative. -/
theorem divides_power_separablePart (free : f.semiring.TorsionFree) {p : List A}
    (hp : Not (f.poly.eqv p List.nil)) :
    f.poly.Divides p (power f (separablePart f t p) (separableExponent f t p)) :=
  have spec := extendedGcd_spec t law p (derivative f.semiring p)
  Divides.trans law.poly
    (divides_power_of_factors t law free hp spec.left_factor spec.right_factor)
    (Divides.pow law.poly (b := separablePart f t p)
      ⟨_, law.poly.trans (monic_eqv t law _) (law.poly.mul_comm _ _)⟩ (separableExponent f t p))

/-- In characteristic zero the separable divisors of a nonzero polynomial are the divisors of its
separable part. -/
theorem divides_separablePart_iff (free : f.semiring.TorsionFree) {p : List A}
    (hp : Not (f.poly.eqv p List.nil)) {d : List A} :
    Iff (f.poly.Divides d (separablePart f t p)) (And (Separable f d) (f.poly.Divides d p)) :=
  Iff.intro
    (fun h => And.intro (Separable.of_divides law (separable_separablePart t law hp) h)
      (Divides.trans law.poly h (separablePart_divides t law p)))
    (fun h => Separable.divides_of_divides_power t law h.left
      (Divides.trans law.poly h.right (divides_power_separablePart t law free hp)))

/-- In characteristic zero a nonzero polynomial has exactly one separable divisor with highest
coefficient one of which it divides a power. -/
theorem separablePart_unique (free : f.semiring.TorsionFree) {p q : List A}
    (hp : Not (f.poly.eqv p List.nil)) (one : f.ring.eqv (lead t q) f.ring.one)
    (hq : Separable f q) (hd : f.poly.Divides q p) {n : Nat}
    (hn : f.poly.Divides p (power f q n)) : f.poly.eqv q (separablePart f t p) :=
  eqv_of_divides t law one (lead_separablePart t law hp)
    ((divides_separablePart_iff t law free hp).mpr (And.intro hq hd))
    (Separable.divides_of_divides_power t law (separable_separablePart t law hp)
      (Divides.trans law.poly (separablePart_divides t law p) hn))

include t in
/-- In characteristic zero a polynomial is separable exactly when only nonzero constants have a
square that divides it. Zero is not separable, and every square divides it. -/
theorem separable_iff_squares (free : f.semiring.TorsionFree) (q : List A) :
    Iff (Separable f q) (∀ d, f.poly.Divides (f.poly.mul d d) q →
      f.poly.Divides d f.poly.one) :=
  let l := law.poly
  let s := separablePart f t q
  let g := repeatedPart f t q
  have whole := eqv_separablePart_mul t law q
  Iff.intro (fun h _ hd => Separable.divides_one_of_square law h hd)
    (fun h => (CoeffList.zero_or_size_pos law.semiring t q).elim
      (fun z => False.elim ((h List.nil ⟨List.nil, z⟩).elim (fun _ hc => one_ne_zero law hc)))
      (fun pos =>
      have hq := CoeffList.ne_zero_of_size_pos law.semiring t pos
      have unit : f.poly.Divides (gcd f t g s) f.poly.one := h _
        (Divides.congr l (l.refl _) (l.trans (l.mul_comm g s) (l.symm whole))
          (Divides.mul_mul l (gcd_divides_left t law g s) (gcd_divides_right t law g s)))
      have coprime : f.poly.Comaximal g s :=
        (comaximal_iff t law).mpr ((divides_one_iff t law).mp unit)
      have one : f.poly.Divides g f.poly.one := Comaximal.unit l
        (Comaximal.pow l coprime (separableExponent f t q))
        (Divides.trans l (Divides.congr l (l.refl g) (l.symm whole) (Divides.mul_left l s g))
          (divides_power_separablePart t law free hq))
      Separable.of_divides law (separable_separablePart t law hq)
        (Divides.congr l (l.symm whole) (l.mul_one s)
          (Divides.mul_mul l (Divides.refl l s) one))))

end Omega.FieldPolynomial
