/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Semiring.Polynomial.SeparablePart

/-!
Omega original.

The separable decomposition of a polynomial over a field: a list `[q₁, q₂, ..., qₙ]` of monic
polynomials with separable product, of which the last one is not constant, such that the polynomial
is a constant times `q₁ q₂² ... qₙⁿ`. In characteristic zero the list is computed by greatest
common divisors, without a factorization. In every characteristic there is at most one such
list.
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

/-! ### Lists of polynomials -/

/-- The product of a list of polynomials. -/
def product (L : List (List A)) : List A :=
  List.rec (motive := fun _ => List A) f.poly.one (fun q _ rest => f.poly.mul q rest) L

/-- The product `q₁ ^ n * q₂ ^ (n + 1) * q₃ ^ (n + 2) * ...` for a list `[q₁, q₂, q₃, ...]`. -/
def powerProduct (L : List (List A)) (n : Nat) : List A :=
  List.rec (motive := fun _ => Nat → List A) (fun _ => f.poly.one)
    (fun q _ rest n => f.poly.mul (power f q n) (rest n.succ)) L n

/-- The entry of a list at the index `i`, counted from zero; the polynomial one beyond the end of
the list. -/
def entry (L : List (List A)) (i : Nat) : List A :=
  List.rec (motive := fun _ => Nat → List A) (fun _ => f.poly.one)
    (fun q _ rest i => Nat.rec (motive := fun _ => List A) q (fun i _ => rest i) i) L i

/-- The list is the separable decomposition of `p`: `p` is its highest coefficient times
`q₁ q₂² ... qₙⁿ`, the product of the entries is separable, every entry has the highest
coefficient one, and the last entry is not constant. -/
structure IsSeparableDecomposition (p : List A) (L : List (List A)) : Prop where
  eqv_powers : f.poly.eqv p (f.poly.mul (C (lead t p)) (powerProduct f L Nat.zero.succ))
  separable : Separable f (product f L)
  lead_eq_one : ∀ i, f.ring.eqv (lead t (entry f L i)) f.ring.one
  last : ∀ i, Eq (List.length L) i.succ → Not (f.poly.Divides (entry f L i) f.poly.one)

/-- The decomposition of `q s` for a separable `q`, provided that `s` divides a power of `q`. With
`r = gcd q s`, the first entry is `q / r`, and the others decompose `r (s / r)`. The list ends when
`q` is constant. -/
def splitParts (fuel : Nat) (q s : List A) : List (List A) :=
  Nat.rec (motive := fun _ => List A → List A → List (List A)) (fun _ _ => List.nil)
    (fun _ rest q s => Nat.rec (motive := fun _ => List (List A)) List.nil
      (fun _ _ =>
        let r := gcd f t q s
        List.cons (trim t (divMod f t q r).quotient)
          (rest r (trim t (divMod f t s r).quotient)))
      (Nat.pred (size t q))) fuel q s

/-- In characteristic zero the separable decomposition of a nonzero `p`: the entry at the index `i`
collects the factors of multiplicity `i + 1`. In characteristic `c > 0` the factors whose
multiplicity is divisible by `c` are missing from the separable part, and the list need not be a
decomposition: over the field with two elements it is `[X + 1]` for `X² (X + 1)`. -/
def separableParts (p : List A) : List (List A) :=
  splitParts f t (size t p) (separablePart f t p) (repeatedPart f t p)

variable {f} (law : f.Laws)
include law

/-- A power of a product is the product of the powers. -/
theorem power_mul (a b : List A) (n : Nat) : f.poly.eqv (power f (f.poly.mul a b) n)
    (f.poly.mul (power f a n) (power f b n)) :=
  let l := law.poly
  Nat.rec (motive := fun n => f.poly.eqv (power f (f.poly.mul a b) n)
      (f.poly.mul (power f a n) (power f b n))) (l.symm (l.mul_one f.poly.one))
    (fun n ih => l.trans (l.mul_congr (l.refl (f.poly.mul a b)) ih)
      (prove f.poly l (vars f a b (power f a n) (power f b n) a a a a)
        ((e0.mul e1).mul (e2.mul e3)) ((e0.mul e2).mul (e1.mul e3)) rfl)) n

/-- Every entry divides the product. -/
theorem entry_divides_product (L : List (List A)) (i : Nat) :
    f.poly.Divides (entry f L i) (product f L) :=
  let l := law.poly
  List.rec (motive := fun L => ∀ i, f.poly.Divides (entry f L i) (product f L))
    (fun _ => Divides.refl l f.poly.one)
    (fun q M ih i => Nat.rec (motive := fun i => f.poly.Divides (entry f (List.cons q M) i)
        (product f (List.cons q M))) (Divides.mul_right l q (product f M))
      (fun i _ => Divides.mul' l q (ih i)) i) L i

/-- The product of two entries at different indices divides the product. -/
theorem entry_mul_entry_divides (L : List (List A)) {i j : Nat} (h : Not (Eq i j)) :
    f.poly.Divides (f.poly.mul (entry f L i) (entry f L j)) (product f L) :=
  let l := law.poly
  List.rec (motive := fun L => ∀ i j, Not (Eq i j) →
      f.poly.Divides (f.poly.mul (entry f L i) (entry f L j)) (product f L))
    (fun _ _ _ => Divides.of_eqv l (l.mul_one f.poly.one))
    (fun q M ih i j => Nat.rec (motive := fun i => Not (Eq i j) →
        f.poly.Divides (f.poly.mul (entry f (List.cons q M) i) (entry f (List.cons q M) j))
          (product f (List.cons q M)))
      (Nat.rec (motive := fun j => Not (Eq Nat.zero j) →
          f.poly.Divides (f.poly.mul q (entry f (List.cons q M) j)) (product f (List.cons q M)))
        (fun h => False.elim (h rfl))
        (fun j _ _ => Divides.mul_mul l (Divides.refl l q) (entry_divides_product law M j)) j)
      (fun i _ => Nat.rec (motive := fun j => Not (Eq i.succ j) →
          f.poly.Divides (f.poly.mul (entry f M i) (entry f (List.cons q M) j))
            (product f (List.cons q M)))
        (fun _ => Divides.congr l (l.mul_comm q (entry f M i)) (l.refl _)
          (Divides.mul_mul l (Divides.refl l q) (entry_divides_product law M i)))
        (fun j _ h => Divides.mul' l q (ih i j (fun e => h (congrArg Nat.succ e)))) j) i) L i j h

/-- Raising all exponents by one multiplies by the product of the entries. -/
theorem powerProduct_succ (L : List (List A)) (n : Nat) :
    f.poly.eqv (powerProduct f L n.succ) (f.poly.mul (product f L) (powerProduct f L n)) :=
  let l := law.poly
  List.rec (motive := fun L => ∀ n : Nat, f.poly.eqv (powerProduct f L n.succ)
      (f.poly.mul (product f L) (powerProduct f L n)))
    (fun _ => l.symm (l.mul_one f.poly.one))
    (fun q M ih n =>
      l.trans (l.mul_congr (l.refl (power f q n.succ)) (ih n.succ)) (prove f.poly l
        (vars f q (power f q n) (product f M) (powerProduct f M n.succ) q q q q)
        ((e0.mul e1).mul (e2.mul e3)) ((e0.mul e2).mul (e1.mul e3)) rfl)) L n

/-- With the exponents `0, 1, 2, ...` the first entry does not count. -/
private theorem powerProduct_cons_zero (q : List A) (M : List (List A)) :
    f.poly.eqv (powerProduct f (List.cons q M) Nat.zero) (powerProduct f M Nat.zero.succ) :=
  law.poly.one_mul (powerProduct f M Nat.zero.succ)

/-- The product `q₁ q₂² ... qₙⁿ` divides the power of `q₁ q₂ ... qₙ` whose exponent is the length
of the list. -/
theorem powerProduct_divides_power (L : List (List A)) :
    f.poly.Divides (powerProduct f L Nat.zero.succ) (power f (product f L) (List.length L)) :=
  let l := law.poly
  List.rec (motive := fun L => f.poly.Divides (powerProduct f L Nat.zero.succ)
      (power f (product f L) (List.length L))) (Divides.refl l f.poly.one)
    (fun q M ih => Divides.congr l
      (l.symm (l.trans (powerProduct_succ law (List.cons q M) Nat.zero)
        (l.mul_congr (l.refl _) (powerProduct_cons_zero law q M)))) (l.refl _)
      (Divides.mul_mul l (Divides.refl l (product f (List.cons q M)))
        (Divides.trans l ih (Divides.pow l (Divides.mul_left l q (product f M)) _)))) L

/-- If all entries have the highest coefficient one, so have their power products. -/
theorem lead_powerProduct {L : List (List A)}
    (h : ∀ i, f.ring.eqv (lead t (entry f L i)) f.ring.one) (n : Nat) :
    f.ring.eqv (lead t (powerProduct f L n)) f.ring.one :=
  let s := law.semiring
  have mul {a b : List A} (ha : f.ring.eqv (lead t a) f.ring.one)
      (hb : f.ring.eqv (lead t b) f.ring.one) :
      f.ring.eqv (lead t (f.poly.mul a b)) f.ring.one :=
    s.trans (lead_mul t law a b) (s.trans (s.mul_congr ha hb) (s.mul_one f.ring.one))
  List.rec (motive := fun L => (∀ i, f.ring.eqv (lead t (entry f L i)) f.ring.one) →
      ∀ n, f.ring.eqv (lead t (powerProduct f L n)) f.ring.one) (fun _ _ => lead_one t law)
    (fun q _ ih h n => mul (Nat.rec
      (motive := fun n => f.ring.eqv (lead t (power f q n)) f.ring.one) (lead_one t law)
      (fun _ k => mul (h Nat.zero) k) n) (ih (fun i => h i.succ) n.succ)) L h n

/-- If all entries have the highest coefficient one, so has their product. -/
theorem lead_product {L : List (List A)}
    (h : ∀ i, f.ring.eqv (lead t (entry f L i)) f.ring.one) :
    f.ring.eqv (lead t (product f L)) f.ring.one :=
  let s := law.semiring
  List.rec (motive := fun L => (∀ i, f.ring.eqv (lead t (entry f L i)) f.ring.one) →
      f.ring.eqv (lead t (product f L)) f.ring.one) (fun _ => lead_one t law)
    (fun q M ih h => s.trans (lead_mul t law q (product f M))
      (s.trans (s.mul_congr (h Nat.zero) (ih (fun i => h i.succ))) (s.mul_one f.ring.one))) L h

/-! ### The computed list -/

/-- What `splitParts` achieves for `q` and `s`. -/
private def Splits (q s : List A) (L : List (List A)) : Prop :=
  And (f.poly.eqv (product f L) q)
    (And (Exists (fun c => f.poly.eqv s (f.poly.mul (C c) (powerProduct f L Nat.zero))))
      (And (∀ i, f.ring.eqv (lead t (entry f L i)) f.ring.one)
        (∀ i, Eq (List.length L) i.succ → Not (f.poly.Divides (entry f L i) f.poly.one))))

private theorem splits_nil {q s : List A} (lead_q : f.ring.eqv (lead t q) f.ring.one)
    {k : Nat} (hs : f.poly.Divides s (power f q k)) (hq : f.poly.Divides q f.poly.one) :
    Splits (f := f) t q s List.nil :=
  let l := law.poly
  have unit : f.poly.Divides s f.poly.one :=
    Comaximal.unit l (Comaximal.pow l (Comaximal.of_unit l s hq) k) hs
  And.intro (eqv_of_divides t law (lead_one t law) lead_q (Divides.one l q) hq)
    (And.intro ⟨_, l.trans (eqv_C_of_size_le_one t law (Eq.subst (motive := Nat.le (size t s))
        ((divides_one_iff t law).mp unit) (Nat.le_refl (size t s))))
        (l.symm (l.mul_one _))⟩
      (And.intro (fun _ => lead_one t law) (fun i e => False.elim (Nat.succ_ne_zero i e.symm))))

include t in
/-- The quotients by the greatest common divisor `r` of a separable `q` and a divisor `s` of a
power of `q`: `s / r` divides a power of `r`. -/
private theorem quotient_divides_power {q s r q' s' : List A} (sep : Separable f q)
    (hq : f.poly.eqv q (f.poly.mul r q')) (hs : f.poly.eqv s (f.poly.mul r s'))
    (greatest : ∀ d, f.poly.Divides d q → f.poly.Divides d s → f.poly.Divides d r)
    {k : Nat} (h : f.poly.Divides s (power f q k)) : f.poly.Divides s' (power f r k) :=
  let l := law.poly
  have apart : f.poly.Comaximal r q' := Separable.comaximal law sep hq
  let c := gcd f t q' s
  have unit : f.poly.Divides c f.poly.one := Comaximal.unit l
    (Comaximal.of_divides l (Comaximal.symm l apart) (gcd_divides_left t law q' s)
      (Divides.refl l r))
    (greatest c
      (Divides.trans l (gcd_divides_left t law q' s) ⟨r, l.trans hq (l.mul_comm r q')⟩)
      (gcd_divides_right t law q' s))
  have coprime : f.poly.Comaximal s' q' := Comaximal.of_divides l
    (Comaximal.symm l ((comaximal_iff t law).mpr ((divides_one_iff t law).mp unit)))
    ⟨r, l.trans hs (l.mul_comm r s')⟩ (Divides.refl l q')
  have powers : f.poly.eqv (power f q k) (f.poly.mul (power f q' k) (power f r k)) :=
    l.trans (law.poly.toCommSemiringLaws.pow_congr (l.trans hq (l.mul_comm r q')) k)
      (power_mul law q' r k)
  Comaximal.divides l (Comaximal.pow l coprime k) (Divides.congr l (l.refl s') powers
    (Divides.trans l ⟨r, l.trans hs (l.mul_comm r s')⟩ h))

private theorem splits_cons {q s r q' s' : List A} {L : List (List A)}
    (lead_q : f.ring.eqv (lead t q) f.ring.one) (lead_r : f.ring.eqv (lead t r) f.ring.one)
    (hq : f.poly.eqv q (f.poly.mul r q')) (hs : f.poly.eqv s (f.poly.mul r s'))
    (big : Not (f.poly.Divides q f.poly.one)) (h : Splits (f := f) t r s' L) :
    Splits (f := f) t q s (List.cons q' L) :=
  let l := law.poly
  let k := law.semiring
  have whole : f.poly.eqv (product f (List.cons q' L)) q :=
    l.trans (l.mul_congr (l.refl q') h.left) (l.trans (l.mul_comm q' r) (l.symm hq))
  And.intro whole (And.intro
    (h.right.left.elim (fun c hc => ⟨c, l.trans hs
      (l.trans (l.mul_congr (l.symm h.left) hc)
        (l.trans (prove f.poly l (vars f (product f L) (C c) (powerProduct f L Nat.zero) r r r r r)
            (e0.mul (e1.mul e2)) (e1.mul (e0.mul e2)) rfl)
          (l.mul_congr (l.refl (C c)) (l.symm (l.trans (powerProduct_cons_zero law q' L)
            (powerProduct_succ law L Nat.zero))))))⟩))
    (And.intro
      (fun i => Nat.rec (motive := fun i => f.ring.eqv
          (lead t (entry f (List.cons q' L) i)) f.ring.one)
        (k.trans (k.symm (k.one_mul (lead t q')))
          (k.trans (k.mul_congr (k.symm lead_r) (k.refl (lead t q')))
            (k.trans (k.symm (lead_mul t law r q'))
              (k.trans (k.symm (CoeffList.lead_congr k t hq)) lead_q))))
        (fun i _ => h.right.right.left i) i)
      (fun i => Nat.rec (motive := fun i => Eq (List.length L).succ i.succ →
          Not (f.poly.Divides (entry f (List.cons q' L) i) f.poly.one))
        (fun e unit =>
          have one : f.poly.eqv (product f L) f.poly.one :=
            List.rec (motive := fun L => Eq (List.length L) Nat.zero →
                f.poly.eqv (product f L) f.poly.one) (fun _ => l.refl f.poly.one)
              (fun _ M _ e => False.elim (Nat.succ_ne_zero (List.length M) e)) L (Nat.succ.inj e)
          big (Divides.congr l (l.trans (l.symm (l.mul_one q'))
            (l.trans (l.mul_congr (l.refl q') (l.symm one)) whole)) (l.refl f.poly.one) unit))
        (fun i _ e => h.right.right.right i (Nat.succ.inj e)) i)))

private theorem splitParts_spec (n : Nat) : ∀ q s, Separable f q →
    f.ring.eqv (lead t q) f.ring.one → Not (f.poly.eqv s List.nil) →
      (k : Nat) → f.poly.Divides s (power f q k) →
        Or (f.poly.Divides q f.poly.one) (Nat.le (size t s) n) →
          Splits (f := f) t q s (splitParts f t n q s) :=
  let l := law.poly
  Nat.rec (motive := fun n => ∀ q s, Separable f q →
      f.ring.eqv (lead t q) f.ring.one → Not (f.poly.eqv s List.nil) →
        (k : Nat) → f.poly.Divides s (power f q k) →
          Or (f.poly.Divides q f.poly.one) (Nat.le (size t s) n) →
            Splits (f := f) t q s (splitParts f t n q s))
    (fun _ s _ lead_q hs _ h small => splits_nil t law lead_q h (small.elim (fun u => u)
      (fun z => False.elim (hs ((CoeffList.size_eq_zero_iff law.semiring t).mp
        (Nat.le_antisymm z (Nat.zero_le (size t s))))))))
    (fun n ih q s sep lead_q hs k h small =>
      have hq : Not (f.poly.eqv q List.nil) := fun z => law.one_ne_zero
        (law.ring.trans (law.ring.symm lead_q) (CoeffList.lead_congr law.semiring t z))
      have size_q := CoeffList.size_eq_succ_pred law.semiring t hq
      let r := gcd f t q s
      let body (m : Nat) : List (List A) := Nat.rec (motive := fun _ => List (List A)) List.nil
        (fun _ _ => List.cons (trim t (divMod f t q r).quotient)
          (splitParts f t n r (trim t (divMod f t s r).quotient))) m
      have factor {a : List A} (h : f.poly.Divides r a) :
          f.poly.eqv a (f.poly.mul r (trim t (divMod f t a r).quotient)) :=
        l.trans (eqv_mul_quotient t law h) (l.mul_congr (l.refl r)
          (l.symm (CoeffList.same_trim law.semiring t _)))
      Nat.rec (motive := fun m => Eq (Nat.pred (size t q)) m → Splits (f := f) t q s (body m))
        (fun e => splits_nil t law lead_q h ((divides_one_iff t law).mpr
          (size_q.trans (congrArg Nat.succ e))))
        (fun m _ e =>
          have big : Not (f.poly.Divides q f.poly.one) := fun u => Nat.succ_ne_zero m
            (e.symm.trans (congrArg Nat.pred ((divides_one_iff t law).mp u)))
          have dq := factor (gcd_divides_left t law q s)
          have ds := factor (gcd_divides_right t law q s)
          have parts := factors_ne_zero law ds hs
          have lead_r : f.ring.eqv (lead t r) f.ring.one := lead_gcd t law (fun z => hs z.right)
          splits_cons t law lead_q lead_r dq ds big
            (ih r _ (Separable.of_divides law sep (gcd_divides_left t law q s)) lead_r parts.right
              k (quotient_divides_power t law sep dq ds (fun _ => divides_gcd t law) h)
              ((divides_or_not t law r f.poly.one).elim Or.inl (fun unit =>
                Or.inr (small.elim (fun u => False.elim (big u)) (fun le =>
                  Nat.le_of_succ_le_succ (Nat.le_trans
                    (size_lt_of_factor t law ds hs unit) le)))))))
        (Nat.pred (size t q)) rfl) n

/-- In characteristic zero the computed list is the separable decomposition of a nonzero
polynomial. -/
theorem isSeparableDecomposition_separableParts (free : f.semiring.TorsionFree) {p : List A}
    (hp : Not (f.poly.eqv p List.nil)) :
    IsSeparableDecomposition f t p (separableParts f t p) :=
  let l := law.poly
  let k := law.semiring
  let q := separablePart f t p
  let s := repeatedPart f t p
  let L := separableParts f t p
  have whole := eqv_separablePart_mul t law p
  have hs := (factors_ne_zero law whole hp).right
  have hd : f.poly.Divides s p := ⟨q, l.trans whole (l.mul_comm q s)⟩
  have spec := splitParts_spec t law (size t p) q s (separable_separablePart t law hp)
    (lead_separablePart t law hp) hs (separableExponent f t p)
    (Divides.trans l hd (divides_power_separablePart t law free hp))
    (Or.inr (size_le_of_divides t law hd hp))
  spec.right.left.elim (fun c hc =>
    have eqv : f.poly.eqv p (f.poly.mul (C c) (powerProduct f L Nat.zero.succ)) :=
      l.trans whole (l.trans (l.mul_congr (l.symm spec.left) hc)
        (l.trans (prove f.poly l (vars f (product f L) (C c) (powerProduct f L Nat.zero)
            p p p p p) (e0.mul (e1.mul e2)) (e1.mul (e0.mul e2)) rfl)
          (l.mul_congr (l.refl (C c)) (l.symm (powerProduct_succ law L Nat.zero)))))
    have hc : Not (f.ring.eqv c f.ring.zero) := fun z => hp
      (l.trans eqv (l.trans (l.mul_congr (l.trans ((CoeffList.C_isHom k).congr z)
        (CoeffList.C_zero k)) (l.refl _)) (l.refl List.nil)))
    have same : f.ring.eqv (lead t p) c :=
      k.trans (CoeffList.lead_congr k t eqv) (k.trans (lead_C_mul t law hc _)
        (k.trans (k.mul_congr (k.refl c) (lead_powerProduct t law spec.right.right.left _))
          (k.mul_one c)))
    { eqv_powers := l.trans eqv (l.mul_congr ((CoeffList.C_isHom k).congr (k.symm same))
        (l.refl _))
      separable := Comaximal.congr l (l.symm spec.left)
        (CoeffList.derivative_congr k (l.symm spec.left)) (separable_separablePart t law hp)
      lead_eq_one := spec.right.right.left
      last := spec.right.right.right })

/-! ### Uniqueness -/

include t in
/-- The product of the entries is determined by `q₁ q₂² ... qₙⁿ`. -/
private theorem product_eqv {L M : List (List A)} (sL : Separable f (product f L))
    (sM : Separable f (product f M)) (hL : ∀ i, f.ring.eqv (lead t (entry f L i)) f.ring.one)
    (hM : ∀ i, f.ring.eqv (lead t (entry f M i)) f.ring.one)
    (h : f.poly.eqv (powerProduct f L Nat.zero.succ) (powerProduct f M Nat.zero.succ)) :
    f.poly.eqv (product f L) (product f M) :=
  let l := law.poly
  have divides {L M : List (List A)} (sL : Separable f (product f L))
      (h : f.poly.eqv (powerProduct f L Nat.zero.succ) (powerProduct f M Nat.zero.succ)) :
      f.poly.Divides (product f L) (product f M) :=
    Separable.divides_of_divides_power t law sL (Divides.trans l
      (Divides.congr l (l.refl _) (l.trans (l.symm (powerProduct_succ law L Nat.zero)) h)
        (Divides.mul_right l (product f L) (powerProduct f L Nat.zero)))
      (powerProduct_divides_power law M))
  eqv_of_divides t law (lead_product t law hL) (lead_product t law hM) (divides sL h)
    (divides sM (l.symm h))

/-- Two lists with separable products, entries with highest coefficient one, last entries that are
not constant and equal products `q₁ q₂² ... qₙⁿ` have the same entries. -/
private theorem same_entries (L : List (List A)) : ∀ M : List (List A),
    Separable f (product f L) → Separable f (product f M) →
    (∀ i, f.ring.eqv (lead t (entry f L i)) f.ring.one) →
    (∀ i, f.ring.eqv (lead t (entry f M i)) f.ring.one) →
    (∀ i, Eq (List.length L) i.succ → Not (f.poly.Divides (entry f L i) f.poly.one)) →
    (∀ i, Eq (List.length M) i.succ → Not (f.poly.Divides (entry f M i) f.poly.one)) →
    f.poly.eqv (powerProduct f L Nat.zero.succ) (powerProduct f M Nat.zero.succ) →
      And (Eq (List.length L) (List.length M)) (∀ i, f.poly.eqv (entry f L i) (entry f M i)) :=
  let l := law.poly
  have empty (q : List A) (M : List (List A))
      (last : ∀ i, Eq (List.length M).succ i.succ →
        Not (f.poly.Divides (entry f (List.cons q M) i) f.poly.one))
      (h : f.poly.eqv (powerProduct f (List.cons q M) Nat.zero.succ) f.poly.one) : False :=
    last (List.length M) rfl (Divides.trans l (entry_divides_product law (List.cons q M) _)
      (Divides.congr l (l.refl _)
        (l.trans (l.symm (powerProduct_succ law (List.cons q M) Nat.zero)) h)
        (Divides.mul_right l _ (powerProduct f (List.cons q M) Nat.zero))))
  List.rec (motive := fun L => ∀ M : List (List A),
      Separable f (product f L) → Separable f (product f M) →
      (∀ i, f.ring.eqv (lead t (entry f L i)) f.ring.one) →
      (∀ i, f.ring.eqv (lead t (entry f M i)) f.ring.one) →
      (∀ i, Eq (List.length L) i.succ → Not (f.poly.Divides (entry f L i) f.poly.one)) →
      (∀ i, Eq (List.length M) i.succ → Not (f.poly.Divides (entry f M i) f.poly.one)) →
      f.poly.eqv (powerProduct f L Nat.zero.succ) (powerProduct f M Nat.zero.succ) →
        And (Eq (List.length L) (List.length M)) (∀ i, f.poly.eqv (entry f L i) (entry f M i)))
    (fun M _ _ _ _ _ => List.rec (motive := fun M =>
        (∀ i, Eq (List.length M) i.succ → Not (f.poly.Divides (entry f M i) f.poly.one)) →
        f.poly.eqv f.poly.one (powerProduct f M Nat.zero.succ) →
          And (Eq Nat.zero (List.length M)) (∀ i, f.poly.eqv f.poly.one (entry f M i)))
      (fun _ _ => And.intro rfl (fun _ => l.refl f.poly.one))
      (fun q M _ last h => False.elim (empty q M last (l.symm h))) M)
    (fun a L ih M sL sM hL hM lastL => List.rec (motive := fun M =>
        Separable f (product f M) → (∀ i, f.ring.eqv (lead t (entry f M i)) f.ring.one) →
        (∀ i, Eq (List.length M) i.succ → Not (f.poly.Divides (entry f M i) f.poly.one)) →
        f.poly.eqv (powerProduct f (List.cons a L) Nat.zero.succ)
            (powerProduct f M Nat.zero.succ) →
          And (Eq (List.length L).succ (List.length M))
            (∀ i, f.poly.eqv (entry f (List.cons a L) i) (entry f M i)))
      (fun _ _ _ h => False.elim (empty a L lastL h))
      (fun b M _ sM hM lastM h =>
        have nonzero {L : List (List A)}
            (hL : ∀ i, f.ring.eqv (lead t (entry f L i)) f.ring.one) :
            Not (f.poly.eqv (product f L) List.nil) := fun z => law.one_ne_zero
          (law.ring.trans (law.ring.symm (lead_product t law hL))
            (CoeffList.lead_congr law.semiring t z))
        have whole := product_eqv t law sL sM hL hM h
        have tails : f.poly.eqv (powerProduct f L Nat.zero.succ)
            (powerProduct f M Nat.zero.succ) :=
          l.trans (l.symm (powerProduct_cons_zero law a L)) (l.trans
            (mul_left_cancel t law (nonzero hL)
              (l.trans (l.symm (powerProduct_succ law (List.cons a L) Nat.zero))
                (l.trans h (l.trans (powerProduct_succ law (List.cons b M) Nat.zero)
                  (l.mul_congr (l.symm whole) (l.refl _))))))
            (powerProduct_cons_zero law b M))
        have sL' : Separable f (product f L) :=
          Separable.of_divides law sL (Divides.mul_left l a (product f L))
        have sM' : Separable f (product f M) :=
          Separable.of_divides law sM (Divides.mul_left l b (product f M))
        have hL' := fun i => hL (Nat.succ i)
        have hM' := fun i => hM (Nat.succ i)
        have rest := ih M sL' sM' hL' hM' (fun i e => lastL i.succ (congrArg Nat.succ e))
          (fun i e => lastM i.succ (congrArg Nat.succ e)) tails
        have same := product_eqv t law sL' sM' hL' hM' tails
        have first : f.poly.eqv a b := mul_left_cancel t law (nonzero hL')
          (l.trans (l.mul_comm (product f L) a) (l.trans whole
            (l.trans (l.mul_comm b (product f M)) (l.mul_congr (l.symm same) (l.refl b)))))
        And.intro (congrArg Nat.succ rest.left)
          (fun i => Nat.rec (motive := fun i => f.poly.eqv (entry f (List.cons a L) i)
            (entry f (List.cons b M) i)) first (fun i _ => rest.right i) i))
      M sM hM) L

namespace IsSeparableDecomposition

variable {t} {p : List A} {L : List (List A)}

/-- Every entry of a separable decomposition is separable. -/
theorem separable_entry (h : IsSeparableDecomposition f t p L) (i : Nat) :
    Separable f (entry f L i) :=
  Separable.of_divides law h.separable (entry_divides_product law L i)

/-- Two entries of a separable decomposition at different indices combine to one. -/
theorem comaximal (h : IsSeparableDecomposition f t p L) {i j : Nat} (ij : Not (Eq i j)) :
    f.poly.Comaximal (entry f L i) (entry f L j) :=
  (entry_mul_entry_divides law L ij).elim (fun c hc => Comaximal.of_divides law.poly
    (Separable.comaximal law h.separable (law.poly.trans hc (law.poly.mul_assoc _ _ c)))
    (Divides.refl law.poly _) (Divides.mul_right law.poly _ c))

/-- A polynomial divides the power of `q₁ q₂ ... qₙ` with the exponent `n`. -/
theorem divides_power (h : IsSeparableDecomposition f t p L)
    (hp : Not (f.poly.eqv p List.nil)) :
    f.poly.Divides p (power f (product f L) (List.length L)) :=
  let l := law.poly
  have unit := C_divides_one law (CoeffList.lead_ne_zero law.semiring t hp)
  Divides.congr l (l.symm h.eqv_powers) (l.one_mul _)
    (Divides.mul_mul l unit (powerProduct_divides_power law L))

/-- A nonzero polynomial has at most one separable decomposition, in every characteristic. -/
theorem unique {M : List (List A)} (h : IsSeparableDecomposition f t p L)
    (g : IsSeparableDecomposition f t p M) (hp : Not (f.poly.eqv p List.nil)) :
    And (Eq (List.length L) (List.length M)) (∀ i, f.poly.eqv (entry f L i) (entry f M i)) :=
  same_entries t law L M h.separable g.separable h.lead_eq_one g.lead_eq_one h.last g.last
    (mul_left_cancel t law (factors_ne_zero law h.eqv_powers hp).left
      (law.poly.trans (law.poly.symm h.eqv_powers) g.eqv_powers))

end IsSeparableDecomposition

/-- In characteristic zero the product of the computed list is the separable part. -/
theorem product_separableParts (free : f.semiring.TorsionFree) {p : List A}
    (hp : Not (f.poly.eqv p List.nil)) :
    f.poly.eqv (product f (separableParts f t p)) (separablePart f t p) :=
  let l := law.poly
  have h := isSeparableDecomposition_separableParts t law free hp
  separablePart_unique t law free hp (lead_product t law h.lead_eq_one) h.separable
    (Divides.congr l (l.refl _) (l.symm (l.trans h.eqv_powers (l.mul_congr (l.refl _)
      (powerProduct_succ law _ Nat.zero)))) (Divides.mul' l _ (Divides.mul_right l _ _)))
    (h.divides_power law hp)

end Omega.FieldPolynomial
