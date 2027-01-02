/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Semiring.Polynomial.SeparableDecomposition

/-!
Omega original.

Multiplicities by divided-power derivatives. If `q` is separable and `p = q ^ m h` with a
combination of `q` and `h` equal to one, then `q` divides the derivatives of `p` of all orders below
`m`, and some combination of `q` and the derivative of order `m` is one. In a separable
decomposition `[q₁, q₂, ..., qₙ]` of `p` this holds for every `q = qₘ`. Hence the multiplicities
read off the list are those given by the derivatives, and `n` is the least exponent of a power of
`q₁ q₂ ... qₙ` that `p` divides.
-/

noncomputable section

@[expose] public section

namespace Omega.FieldPolynomial

open Polynomial (Expr Variables prove proveOf proveOf₂ e0 e1 e2 e3 e4 e5 e6 e7)
open CoeffList (Same coeff C trim size lead derivative hasse)
open CommRingOps (Divides Comaximal)

variable {A : Type} {relation : A → A → Prop} (f : FieldOps A relation)
variable (t : f.semiring.ZeroTest)

private def vars (a b c d e g h i : List A) : Variables (List A) :=
  .cons a (.cons b (.cons c (.cons d (.cons e (.cons g (.cons h (.cons i (.nil f.poly))))))))

variable {f} (law : f.Laws)
include law

/-! ### Derivatives of a multiple of a power -/

/-- A common divisor of all products `a i * b j` with `i + j = n` divides their sum. -/
private theorem divides_jet_mul (q : List A) (b : Nat → List A) (n : Nat) :
    ∀ a : Nat → List A, (∀ i j, Eq (Nat.add i j) n →
      f.poly.Divides q (f.poly.mul (a i) (b j))) →
        f.poly.Divides q (SemiringJet.mul (CoeffList.poly f.semiring) a b n) :=
  Nat.rec (motive := fun n => ∀ a : Nat → List A, (∀ i j, Eq (Nat.add i j) n →
      f.poly.Divides q (f.poly.mul (a i) (b j))) →
        f.poly.Divides q (SemiringJet.mul (CoeffList.poly f.semiring) a b n))
    (fun _ h => h Nat.zero Nat.zero rfl)
    (fun n ih a h => Divides.add law.poly (h Nat.zero n.succ (Nat.zero_add n.succ))
      (ih (fun i => a i.succ) (fun i j e => h i.succ j
        ((Nat.succ_add i j).trans (congrArg Nat.succ e))))) n

/-- The derivatives of `q ^ m h` of orders below `m` are divisible by `q`, and the derivative of
order `m` differs from `q' ^ m h` by a multiple of `q`. -/
theorem divides_hasse_power_mul (q h : List A) (m : Nat) :
    And (∀ k, Nat.lt k m → f.poly.Divides q (hasse f.semiring k (f.poly.mul (power f q m) h)))
      (f.poly.Divides q (f.poly.sub (hasse f.semiring m (f.poly.mul (power f q m) h))
        (f.poly.mul (power f (derivative f.semiring q) m) h))) :=
  let l := law.poly
  let s := law.semiring
  let D := hasse f.semiring
  let u (m : Nat) : List A := f.poly.mul (power f q m) h
  let v (m : Nat) : List A := f.poly.mul (power f (derivative f.semiring q) m) h
  have rule (m k : Nat) : f.poly.eqv (D k (u m.succ))
      (SemiringJet.mul (CoeffList.poly f.semiring) (fun i => D i q) (fun i => D i (u m)) k) :=
    l.trans (CoeffList.hasse_congr s k (l.mul_assoc q (power f q m) h))
      (CoeffList.hasse_mul s k q (u m))
  have base (x : List A) : f.poly.Divides q (f.poly.mul (D Nat.zero q) x) :=
    Divides.congr l (l.refl q) (l.mul_congr (l.symm (CoeffList.hasse_zero s q)) (l.refl x))
      (Divides.mul_right l q x)
  Nat.rec (motive := fun m => And (∀ k, Nat.lt k m → f.poly.Divides q (D k (u m)))
      (f.poly.Divides q (f.poly.sub (D m (u m)) (v m))))
    (And.intro (fun k hk => False.elim (Nat.not_succ_le_zero k hk))
      (Divides.congr l (l.refl q) (l.symm (l.trans
        (l.add_congr (CoeffList.hasse_zero s (u Nat.zero)) (l.refl (f.poly.neg (v Nat.zero))))
        (l.add_neg (u Nat.zero)))) (Divides.zero l q)))
    (fun m ih => And.intro
      (fun k hk => Divides.congr l (l.refl q) (l.symm (rule m k))
        (divides_jet_mul law q (fun i => D i (u m)) k (fun i => D i q) (fun i j e =>
          Nat.rec (motive := fun i => Eq (Nat.add i j) k →
              f.poly.Divides q (f.poly.mul (D i q) (D j (u m)))) (fun _ => base (D j (u m)))
            (fun i _ e => Divides.mul' l (D i.succ q) (ih.left j (Nat.le_trans
              (Eq.subst (motive := Nat.le j.succ) ((Nat.succ_add i j).symm.trans e)
                (Nat.succ_le_succ (Nat.le_add_left j i))) (Nat.le_of_succ_le_succ hk)))) i e)))
      (have tail : f.poly.Divides q (f.poly.sub
          (SemiringJet.mul (CoeffList.poly f.semiring) (fun i => D i.succ q)
            (fun i => D i (u m)) m) (f.poly.mul (derivative f.semiring q) (D m (u m)))) :=
        Nat.rec (motive := fun n => Eq n m → f.poly.Divides q (f.poly.sub
            (SemiringJet.mul (CoeffList.poly f.semiring) (fun i => D i.succ q)
              (fun i => D i (u m)) n) (f.poly.mul (derivative f.semiring q) (D n (u m)))))
          (fun _ => Divides.congr l (l.refl q) (l.symm (l.add_neg _)) (Divides.zero l q))
          (fun n _ e => Divides.congr l (l.refl q)
            (prove f.poly l (vars f (f.poly.mul (derivative f.semiring q) (D n.succ (u m)))
                (SemiringJet.mul (CoeffList.poly f.semiring) (fun i => D i.succ.succ q)
                  (fun i => D i (u m)) n) q q q q q q) e1 ((e0.add e1).sub e0) rfl)
            (divides_jet_mul law q (fun i => D i (u m)) n (fun i => D i.succ.succ q)
              (fun i j e' => Divides.mul' l (D i.succ.succ q) (ih.left j
                (Eq.subst (motive := Nat.le j.succ) ((congrArg Nat.succ e').trans e)
                  (Nat.succ_le_succ (Nat.le_add_left j i))))))) m rfl
      Divides.congr l (l.refl q)
        (l.trans (prove f.poly l (vars f (f.poly.mul (D Nat.zero q) (D m.succ (u m)))
            (SemiringJet.mul (CoeffList.poly f.semiring) (fun i => D i.succ q)
              (fun i => D i (u m)) m) (derivative f.semiring q) (D m (u m))
            (power f (derivative f.semiring q) m) h q q)
          ((e0.add (e1.sub (e2.mul e3))).add (e2.mul (e3.sub (e4.mul e5))))
          ((e0.add e1).sub ((e2.mul e4).mul e5)) rfl)
          (l.add_congr (l.symm (rule m m.succ)) (l.refl (f.poly.neg (v m.succ)))))
        (Divides.add l (Divides.add l (base (D m.succ (u m))) tail)
          (Divides.mul' l (derivative f.semiring q) ih.right)))) m

/-- If `q` is separable and combines with `h` to one, it combines to one with the derivative of
order `m` of `q ^ m h`. -/
theorem comaximal_hasse_power_mul {q h : List A} (sep : Separable f q)
    (apart : f.poly.Comaximal q h) (m : Nat) :
    f.poly.Comaximal q (hasse f.semiring m (f.poly.mul (power f q m) h)) :=
  let l := law.poly
  let a := hasse f.semiring m (f.poly.mul (power f q m) h)
  let b := f.poly.mul (power f (derivative f.semiring q) m) h
  Comaximal.congr l (l.refl q) (prove f.poly l (vars f a b a a a a a a)
      (e1.add (e0.sub e1)) e0 rfl)
    (Comaximal.add_right l (Comaximal.mul l (Comaximal.pow l sep m) apart)
      (divides_hasse_power_mul law q h m).right)

/-! ### The entries of a separable decomposition -/

/-- In `q₁ ^ n q₂ ^ (n + 1) ...` the entry at the index `i` occurs with the exponent `n + i`; the
other factor combines to one with every polynomial that combines to one with each of the other
entries. -/
private theorem powerProduct_factor (L : List (List A)) : ∀ i n : Nat, Exists (fun h =>
    And (f.poly.eqv (powerProduct f L n) (f.poly.mul (power f (entry f L i) (n.add i)) h))
      (∀ d, (∀ j, Not (Eq i j) → f.poly.Comaximal d (entry f L j)) → f.poly.Comaximal d h)) :=
  let l := law.poly
  have one (d : List A) : f.poly.Comaximal d f.poly.one :=
    Comaximal.of_unit l d (Divides.refl l f.poly.one)
  have rest (M : List (List A)) : ∀ n d, (∀ j, f.poly.Comaximal d (entry f M j)) →
      f.poly.Comaximal d (powerProduct f M n) :=
    List.rec (motive := fun M => ∀ n d, (∀ j, f.poly.Comaximal d (entry f M j)) →
        f.poly.Comaximal d (powerProduct f M n)) (fun _ d _ => one d)
      (fun _ _ ih n d h => Comaximal.mul l (Comaximal.pow l (h Nat.zero) n)
        (ih n.succ d (fun j => h j.succ))) M
  have ones (n : Nat) : f.poly.eqv (power f f.poly.one n) f.poly.one :=
    Nat.rec (motive := fun n => f.poly.eqv (power f f.poly.one n) f.poly.one)
      (l.refl f.poly.one) (fun _ ih => l.trans (l.one_mul _) ih) n
  List.rec (motive := fun L => ∀ i n : Nat, Exists (fun h =>
      And (f.poly.eqv (powerProduct f L n) (f.poly.mul (power f (entry f L i) (n.add i)) h))
        (∀ d, (∀ j, Not (Eq i j) → f.poly.Comaximal d (entry f L j)) → f.poly.Comaximal d h)))
    (fun i n => ⟨f.poly.one, And.intro
      (l.symm (l.trans (l.mul_one _) (ones (n.add i)))) (fun d _ => one d)⟩)
    (fun q M ih i => Nat.rec (motive := fun i => ∀ n : Nat, Exists (fun h =>
        And (f.poly.eqv (powerProduct f (List.cons q M) n)
            (f.poly.mul (power f (entry f (List.cons q M) i) (n.add i)) h))
          (∀ d, (∀ j, Not (Eq i j) → f.poly.Comaximal d (entry f (List.cons q M) j)) →
            f.poly.Comaximal d h)))
      (fun n => ⟨powerProduct f M n.succ, And.intro (l.refl _)
        (fun d h => rest M n.succ d (fun j => h j.succ (fun e => Nat.succ_ne_zero j e.symm)))⟩)
      (fun i _ n => (ih i n.succ).elim (fun h k =>
        ⟨f.poly.mul (power f q n) h, And.intro
          (Eq.subst (motive := fun m => f.poly.eqv (powerProduct f (List.cons q M) n)
              (f.poly.mul (power f (entry f M i) m) (f.poly.mul (power f q n) h)))
            (Nat.succ_add n i)
            (l.trans (l.mul_congr (l.refl (power f q n)) k.left)
              (prove f.poly l (vars f (power f q n) (power f (entry f M i) (n.succ.add i)) h
                q q q q q) (e0.mul (e1.mul e2)) (e1.mul (e0.mul e2)) rfl)))
          (fun d g => Comaximal.mul l
            (Comaximal.pow l (g Nat.zero (Nat.succ_ne_zero i)) n)
            (k.right d (fun j ij => g j.succ (fun e => ij (Nat.succ.inj e)))))⟩)) i) L

namespace IsSeparableDecomposition

variable {t} {p : List A} {L : List (List A)}

/-- The entry `q` at the index `i` of a separable decomposition has the multiplicity `i + 1`: the
polynomial is `q ^ (i + 1) h` with a combination of `q` and `h` equal to one. -/
theorem factor (h : IsSeparableDecomposition f t p L) (hp : Not (f.poly.eqv p List.nil))
    (i : Nat) : Exists (fun r => And
      (f.poly.eqv p (f.poly.mul (power f (entry f L i) i.succ) r))
      (f.poly.Comaximal (entry f L i) r)) :=
  let l := law.poly
  (powerProduct_factor law L i Nat.zero.succ).elim (fun r hr =>
    ⟨f.poly.mul (C (lead t p)) r, And.intro
      (l.trans h.eqv_powers (l.trans (l.mul_congr (l.refl _)
          (Eq.subst (motive := fun n => f.poly.eqv (powerProduct f L Nat.zero.succ)
              (f.poly.mul (power f (entry f L i) n) r))
            ((Nat.succ_add Nat.zero i).trans (congrArg Nat.succ (Nat.zero_add i))) hr.left))
        (prove f.poly l (vars f (C (lead t p)) (power f (entry f L i) i.succ) r r r r r r)
          (e0.mul (e1.mul e2)) (e1.mul (e0.mul e2)) rfl)))
      (Comaximal.mul l (Comaximal.of_unit l _
          (C_divides_one law (CoeffList.lead_ne_zero law.semiring t hp)))
        (hr.right _ (fun _ ij => h.comaximal law ij)))⟩)

/-- The entry at the index `i` of a separable decomposition of `p` divides `p` and its derivatives
up to the order `i`, and it combines to one with the derivative of order `i + 1`. -/
theorem derivatives (h : IsSeparableDecomposition f t p L) (hp : Not (f.poly.eqv p List.nil))
    (i : Nat) : And (∀ k, Nat.le k i → f.poly.Divides (entry f L i) (hasse f.semiring k p))
      (f.poly.Comaximal (entry f L i) (hasse f.semiring i.succ p)) :=
  let l := law.poly
  (h.factor law hp i).elim (fun r hr =>
    have same (k : Nat) := CoeffList.hasse_congr law.semiring k (l.symm hr.left)
    And.intro
      (fun k hk => Divides.congr l (l.refl _) (same k)
        ((divides_hasse_power_mul law (entry f L i) r i.succ).left k (Nat.succ_le_succ hk)))
      (Comaximal.congr l (l.refl _) (same i.succ)
        (comaximal_hasse_power_mul law (h.separable_entry law i) hr.right i.succ)))

/-- The length of the separable decomposition of `p` is the least exponent of a power of
`q₁ q₂ ... qₙ` that `p` divides. -/
theorem divides_power_iff (h : IsSeparableDecomposition f t p L)
    (hp : Not (f.poly.eqv p List.nil)) (m : Nat) :
    Iff (f.poly.Divides p (power f (product f L) m)) (Nat.le (List.length L) m) :=
  let l := law.poly
  have pow_add (q : List A) (m n : Nat) :
      f.poly.eqv (power f q (m.add n)) (f.poly.mul (power f q m) (power f q n)) :=
    Nat.rec (motive := fun n => f.poly.eqv (power f q (m.add n))
        (f.poly.mul (power f q m) (power f q n))) (l.symm (l.mul_one (power f q m)))
      (fun n ih => l.trans (l.mul_congr (l.refl q) ih)
        (prove f.poly l (vars f q (power f q m) (power f q n) q q q q q)
          (e0.mul (e1.mul e2)) (e1.mul (e0.mul e2)) rfl)) n
  Iff.intro
    (fun hd => (Nat.lt_or_ge m (List.length L)).elim
      (fun lt => False.elim ((Nat.le.dest lt).elim (fun k e =>
        let i := m.add k
        let q := entry f L i
        have length : Eq (List.length L) i.succ := e.symm.trans (Nat.succ_add m k)
        (h.factor law hp i).elim (fun r hr => (entry_divides_product law L i).elim (fun c hc =>
          have apart := Separable.comaximal law h.separable hc
          have divides : f.poly.Divides (power f q i.succ) (power f q m) :=
            Comaximal.divides l (c := power f q m)
              (Comaximal.symm l (Comaximal.pow l (Comaximal.symm l
                (Comaximal.pow l apart m)) i.succ))
              (Divides.congr l (l.refl _)
                (l.trans (law.poly.toCommSemiringLaws.pow_congr
                  (l.trans hc (l.mul_comm q c)) m) (power_mul law c q m))
                (Divides.trans l ⟨r, hr.left⟩ hd))
          have nonzero : Not (f.poly.eqv (power f q m) List.nil) :=
            have hq : Not (f.poly.eqv q List.nil) := fun z => hp (l.trans hr.left
              (l.trans (l.mul_congr (l.mul_congr z (l.refl (power f q i))) (l.refl r))
                (l.refl List.nil)))
            Nat.rec (motive := fun m => Not (f.poly.eqv (power f q m) List.nil))
              (one_ne_zero law) (fun _ ih => mul_ne_zero t law hq ih) m
          divides.elim (fun x hx => h.last i length
            (Divides.trans l (Divides.mul_right l q (power f q k))
              ⟨x, mul_left_cancel t law nonzero (l.trans (l.mul_one (power f q m))
                (l.trans hx (l.trans (l.mul_congr (pow_add q m k.succ) (l.refl x))
                  (l.mul_assoc (power f q m) (power f q k.succ) x))))⟩)))))))
      (fun ge => ge))
    (fun le => (Nat.le.dest le).elim (fun k e =>
      Divides.trans l (h.divides_power law hp) (Eq.subst (motive := fun m =>
          f.poly.Divides (power f (product f L) (List.length L)) (power f (product f L) m)) e
        (Divides.congr l (l.refl _) (l.symm (pow_add (product f L) (List.length L) k))
          (Divides.mul_right l _ _)))))

end IsSeparableDecomposition

end Omega.FieldPolynomial
