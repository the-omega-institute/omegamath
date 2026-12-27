/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Arithmetic.Factorization.Unique

/-!
Omega original.

The exponent of a prime in a natural number: computed by repeated division, characterized by
divisibility through powers, additive on products, and determining the number.
-/

noncomputable section

@[expose] public section

namespace Omega.Arithmetic

open Omega

/-- Count how often `p` divides out of `n`, in at most `fuel` steps. -/
def valuationAux (p fuel n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => Nat.zero)
    (fun _ ih n => Bool.rec (motive := fun _ => Nat) Nat.zero (ih (divMod n p).quotient).succ
      (natEq (divMod n p).remainder Nat.zero)) fuel n

/-- The exponent of `p` in `n`: how often `n` can be divided by `p` without remainder. For
`n = 0` it is zero by convention. The value has a meaning only for `p > 1`: for `p = 1` the
computation returns `n` and for `p = 0` it returns zero. Every law below about divisibility or
products therefore assumes that `p > 1` or that `p` is prime. -/
def valuation (p n : Nat) : Nat := valuationAux p n n

/-- By convention the exponent of every number in zero is zero. -/
theorem valuation_zero (p : Nat) : Eq (valuation p Nat.zero) Nat.zero := rfl

/-- Powers of a positive number are positive. -/
theorem pow_pos {p : Nat} (h : Nat.lt Nat.zero p) (n : Nat) : Nat.lt Nat.zero (p.pow n) :=
  Nat.rec (motive := fun n => Nat.lt Nat.zero (p.pow n)) (Nat.le_refl Nat.one)
    (fun _ ih => mul_pos ih h) n

private theorem pow_succ_mul (p k m : Nat) :
    Eq ((p.pow k.succ).mul m) (p.mul ((p.pow k).mul m)) :=
  (congrArg (fun x : Nat => x.mul m) (Nat.mul_comm (p.pow k) p)).trans (Nat.mul_assoc p (p.pow k) m)

private theorem lt_mul_of_one_lt {p k : Nat} (hp : Nat.lt Nat.one p) (hk : Nat.lt Nat.zero k) :
    Nat.lt k (p.mul k) :=
  lt_of_lt_of_le
    (Eq.subst (motive := fun x => Nat.lt x (k.add k)) (Nat.add_zero k) (add_lt_add_left hk k))
    (Eq.subst (motive := Nat.le (k.add k)) (Nat.mul_comm k p)
      (Eq.subst (motive := fun x => Nat.le (x.add k) (k.mul p)) (Nat.mul_one k)
        (mul_le_mul_left hp k)))

private theorem valuationAux_spec {p : Nat} (hp : Nat.lt Nat.one p) (fuel : Nat) :
    ∀ n, Nat.lt Nat.zero n → Nat.le n fuel →
      Exists (fun m => And (Eq n ((p.pow (valuationAux p fuel n)).mul m)) (Not (Dvd p m))) :=
  Nat.rec (motive := fun fuel => ∀ n, Nat.lt Nat.zero n → Nat.le n fuel →
      Exists (fun m => And (Eq n ((p.pow (valuationAux p fuel n)).mul m)) (Not (Dvd p m))))
    (fun _ hn hle => False.elim (lt_irrefl Nat.zero (lt_of_lt_of_le hn hle)))
    (fun fuel ih n hn hle =>
      let spec := dvd_iff_remainder_zero n p (le_of_lt hp)
      let q := (divMod n p).quotient
      natEq_cases (divMod n p).remainder Nat.zero
        (fun t => Exists (fun m => And (Eq n ((p.pow (Bool.rec (motive := fun _ => Nat) Nat.zero
          (valuationAux p fuel q).succ t)).mul m)) (Not (Dvd p m))))
        (fun e =>
          have split : Eq n (p.mul q) := (divMod_spec n p (le_of_lt hp)).left.trans
            ((congrArg (Nat.add (p.mul q)) e).trans (Nat.add_zero _))
          have positive : Nat.lt Nat.zero q := pos_of_dvd_of_pos
            (Exists.intro p (split.trans (Nat.mul_comm p q))) hn
          have smaller : Nat.le q fuel := Nat.le_of_succ_le_succ (Nat.le_trans
            (Eq.subst (motive := Nat.lt q) split.symm (lt_mul_of_one_lt hp positive)) hle)
          (ih q positive smaller).elim (fun m hm => Exists.intro m (And.intro
            (split.trans ((congrArg (Nat.mul p) hm.left).trans
              (pow_succ_mul p (valuationAux p fuel q) m).symm)) hm.right)))
        (fun ne => Exists.intro n (And.intro (Nat.one_mul n).symm (fun h => ne (spec.mp h)))))
    fuel

/-- **Splitting off a power.** A positive number is a power of `p` with the exponent given by the
valuation, times a number not divisible by `p`. This holds for every `p > 1`. -/
theorem valuation_spec {p n : Nat} (hp : Nat.lt Nat.one p) (hn : Nat.lt Nat.zero n) :
    Exists (fun m => And (Eq n ((p.pow (valuation p n)).mul m)) (Not (Dvd p m))) :=
  valuationAux_spec hp n n hn (Nat.le_refl n)

private theorem exponent_le {p k j m m' : Nat} (hp : Nat.lt Nat.one p)
    (h : Eq ((p.pow k).mul m) ((p.pow j).mul m')) (hm : Not (Dvd p m)) : Nat.le j k :=
  Nat.rec (motive := fun k => ∀ j, Eq ((p.pow k).mul m) ((p.pow j).mul m') → Nat.le j k)
    (fun j => Nat.rec (motive := fun j => Eq ((p.pow Nat.zero).mul m) ((p.pow j).mul m') →
        Nat.le j Nat.zero) (fun _ => Nat.le_refl Nat.zero)
      (fun j _ h => False.elim (hm (Exists.intro ((p.pow j).mul m')
        ((Nat.one_mul m).symm.trans (h.trans (pow_succ_mul p j m')))))) j)
    (fun k ih j => Nat.rec (motive := fun j => Eq ((p.pow k.succ).mul m) ((p.pow j).mul m') →
        Nat.le j k.succ) (fun _ => Nat.zero_le _)
      (fun j _ h => Nat.succ_le_succ (ih j (mul_left_cancel (le_of_lt hp)
        ((pow_succ_mul p k m).symm.trans (h.trans (pow_succ_mul p j m')))))) j) k j h

/-- The exponent is determined: if `n = p ^ k · m` and `p` does not divide `m`, the exponent of
`p` in `n` is `k`. -/
theorem valuation_unique {p n k m : Nat} (hp : Nat.lt Nat.one p) (hn : Nat.lt Nat.zero n)
    (h : Eq n ((p.pow k).mul m)) (hm : Not (Dvd p m)) : Eq (valuation p n) k :=
  (valuation_spec hp hn).elim (fun _ hs =>
    Nat.le_antisymm (exponent_le hp (h.symm.trans hs.left) hm)
      (exponent_le hp (hs.left.symm.trans h) hs.right))

/-- **Divisibility by powers.** A power `p ^ k` divides a positive number exactly when `k` is at
most the exponent of `p`. -/
theorem pow_dvd_iff_le_valuation {p n : Nat} (hp : Nat.lt Nat.one p) (hn : Nat.lt Nat.zero n)
    (k : Nat) : Iff (Dvd (p.pow k) n) (Nat.le k (valuation p n)) :=
  (valuation_spec hp hn).elim (fun m hs => Iff.intro
    (fun h => h.elim (fun _ hx => exponent_le hp (hs.left.symm.trans hx) hs.right))
    (fun h =>
      have grow : Dvd (p.pow k) (p.pow (valuation p n)) :=
        Nat.le.rec (motive := fun j _ => Dvd (p.pow k) (p.pow j)) (dvd_refl _)
          (fun {j} _ ih => dvd_trans ih (dvd_mul_right (p.pow j) p)) h
      dvd_trans grow (Exists.intro m hs.left)))

/-- The exponent of `p` in a positive number is positive exactly when `p` divides it. -/
theorem valuation_pos_iff_dvd {p n : Nat} (hp : Nat.lt Nat.one p) (hn : Nat.lt Nat.zero n) :
    Iff (Nat.lt Nat.zero (valuation p n)) (Dvd p n) :=
  Eq.subst (motive := fun x => Iff (Nat.lt Nat.zero (valuation p n)) (Dvd x n)) (Nat.one_mul p)
    (Iff.symm (pow_dvd_iff_le_valuation hp hn Nat.one))

/-- The exponent of `p` in a positive number is zero exactly when `p` does not divide it. -/
theorem valuation_eq_zero_iff {p n : Nat} (hp : Nat.lt Nat.one p) (hn : Nat.lt Nat.zero n) :
    Iff (Eq (valuation p n) Nat.zero) (Not (Dvd p n)) :=
  Iff.intro (fun h d => ne_of_lt ((valuation_pos_iff_dvd hp hn).mpr d) h.symm)
    (fun h => (eq_zero_or_pos (valuation p n)).elim (fun e => e)
      (fun g => False.elim (h ((valuation_pos_iff_dvd hp hn).mp g))))

/-- **The exponent of a prime is additive.** In a product of positive numbers the exponents of a
prime add up. -/
theorem valuation_mul {p a b : Nat} (hp : IsPrime p) (ha : Nat.lt Nat.zero a)
    (hb : Nat.lt Nat.zero b) :
    Eq (valuation p (a.mul b)) ((valuation p a).add (valuation p b)) :=
  (valuation_spec hp.left ha).elim (fun x hx => (valuation_spec hp.left hb).elim (fun y hy =>
    valuation_unique (m := x.mul y) hp.left (mul_pos ha hb)
      ((Eq.map₂ Nat.mul hx.left hy.left).trans
        ((Nat.mul_mul_mul_comm (p.pow (valuation p a)) x (p.pow (valuation p b)) y).trans
          (congrArg (fun z : Nat => z.mul (x.mul y))
            (Nat.pow_add p (valuation p a) (valuation p b)).symm)))
      (fun h => (euclid_prime_dvd_mul hp h).elim hx.right hy.right)))

/-- Every exponent in the number one is zero. -/
theorem valuation_one {p : Nat} (hp : Nat.lt Nat.one p) : Eq (valuation p Nat.one) Nat.zero :=
  valuation_unique (m := Nat.one) hp (Nat.le_refl Nat.one) rfl
    (fun h => ne_of_lt hp (dvd_one h).symm)

/-- The exponent of `p` in `p` is one. -/
theorem valuation_self {p : Nat} (hp : Nat.lt Nat.one p) : Eq (valuation p p) Nat.one :=
  valuation_unique (m := Nat.one) hp (le_of_lt hp)
    ((Nat.mul_one _).trans (Nat.one_mul p)).symm (fun h => ne_of_lt hp (dvd_one h).symm)

/-- The exponent of a prime in a different prime is zero. -/
theorem valuation_prime_of_ne {p q : Nat} (hp : IsPrime p) (hq : IsPrime q)
    (h : Not (Eq p q)) : Eq (valuation p q) Nat.zero :=
  (valuation_eq_zero_iff hp.left hq.pos).mpr (fun d => h ((prime_dvd_prime_iff_eq hp hq).mp d))

/-- The exponent of a prime in a power is the exponent in the base times the power. -/
theorem valuation_pow {p a : Nat} (hp : IsPrime p) (ha : Nat.lt Nat.zero a) (n : Nat) :
    Eq (valuation p (a.pow n)) ((valuation p a).mul n) :=
  Nat.rec (motive := fun n => Eq (valuation p (a.pow n)) ((valuation p a).mul n))
    (valuation_one hp.left)
    (fun n ih => (valuation_mul hp (pow_pos ha n) ha).trans
      (congrArg (fun x : Nat => x.add (valuation p a)) ih)) n

/-- The exponent of a prime in its own power. -/
theorem valuation_prime_pow {p : Nat} (hp : IsPrime p) (n : Nat) :
    Eq (valuation p (p.pow n)) n :=
  (valuation_pow hp hp.pos n).trans
    ((congrArg (fun x : Nat => x.mul n) (valuation_self hp.left)).trans (Nat.one_mul n))

/-- **Exponent and factorization agree.** In a product of primes the exponent of a prime is the
number of times it is listed. -/
theorem valuation_prod_eq_count {p : Nat} (hp : IsPrime p) {s : NatList}
    (hs : NatList.AllPrime s) : Eq (valuation p s.prod) (NatList.count p s) :=
  NatList.rec (motive := fun s => NatList.AllPrime s →
      Eq (valuation p s.prod) (NatList.count p s)) (fun _ => valuation_one hp.left)
    (fun q t ih h =>
      have hq : IsPrime q := h q (Or.inl rfl)
      have split := (valuation_mul hp hq.pos h.tail.prod_pos).trans
        (congrArg (Nat.add (valuation p q)) (ih h.tail))
      (NatList.eq_or_ne p q).elim
        (fun e => split.trans ((congrArg (fun x : Nat => x.add (NatList.count p t))
          (Eq.subst (motive := fun x => Eq (valuation p x) Nat.one) e
            (valuation_self hp.left))).trans
          ((Nat.one_add _).trans (NatList.count_cons_of_eq e t).symm)))
        (fun ne => split.trans ((congrArg (fun x : Nat => x.add (NatList.count p t))
          (valuation_prime_of_ne hp hq ne)).trans
          ((Nat.zero_add _).trans (NatList.count_cons_of_ne ne t).symm)))) s hs

/-- **Divisibility by exponents.** One positive number divides another exactly when no prime has
a larger exponent in the first. -/
theorem dvd_iff_valuation_le {a b : Nat} (ha : Nat.lt Nat.zero a) (hb : Nat.lt Nat.zero b) :
    Iff (Dvd a b) (∀ p, IsPrime p → Nat.le (valuation p a) (valuation p b)) :=
  Iff.intro
    (fun h _ hp => (pow_dvd_iff_le_valuation hp.left hb _).mp
      (dvd_trans ((pow_dvd_iff_le_valuation hp.left ha _).mpr (Nat.le_refl _)) h))
    (prime_mul_induction (P := fun a => ∀ b, Nat.lt Nat.zero b →
        (∀ p, IsPrime p → Nat.le (valuation p a) (valuation p b)) → Dvd a b)
      (fun b _ _ => one_dvd b)
      (fun q n hq hn ih b hb h =>
        have split (p : Nat) (hp : IsPrime p) := valuation_mul hp hq.pos hn
        have found : Dvd q b := (valuation_pos_iff_dvd hq.left hb).mp
          (Nat.le_trans (Eq.subst (motive := Nat.lt Nat.zero) (split q hq).symm
            (Eq.subst (motive := fun x => Nat.lt Nat.zero (x.add (valuation q n)))
              (valuation_self hq.left).symm
              (Eq.subst (motive := Nat.lt Nat.zero) (Nat.one_add _).symm
                (Nat.succ_le_succ (Nat.zero_le _))))) (h q hq))
        found.elim (fun c hc =>
          have positive : Nat.lt Nat.zero c := pos_of_dvd_of_pos
            (Exists.intro q (hc.trans (Nat.mul_comm q c))) hb
          Eq.subst (motive := Dvd (q.mul n)) hc.symm (mul_dvd_mul (dvd_refl q)
            (ih c positive (fun p hp =>
              Nat.le_of_add_le_add_left (a := valuation p q)
                (Eq.subst (motive := Nat.le ((valuation p q).add (valuation p n)))
                  ((congrArg (valuation p) hc).trans (valuation_mul hp hq.pos positive))
                  (Eq.subst (motive := fun x => Nat.le x (valuation p b)) (split p hp)
                    (h p hp)))))))) a ha b hb)

/-- **A number is determined by its exponents.** Two positive numbers are equal exactly when
every prime has the same exponent in both. -/
theorem eq_iff_valuation_eq {a b : Nat} (ha : Nat.lt Nat.zero a) (hb : Nat.lt Nat.zero b) :
    Iff (Eq a b) (∀ p, IsPrime p → Eq (valuation p a) (valuation p b)) :=
  Iff.intro (fun h p _ => congrArg (valuation p) h)
    (fun h => dvd_antisymm
      ((dvd_iff_valuation_le ha hb).mpr (fun p hp => Eq.subst (motive := Nat.le (valuation p a))
        (h p hp) (Nat.le_refl _)))
      ((dvd_iff_valuation_le hb ha).mpr (fun p hp => Eq.subst (motive := Nat.le (valuation p b))
        (h p hp).symm (Nat.le_refl _))))

/-- **Exponents of a product of prime powers.** For different primes with prescribed exponents,
a listed prime has its prescribed exponent in the product of the powers. -/
theorem valuation_prod_powers {s : NatList} (k : Nat → Nat) (hs : NatList.AllPrime s)
    (distinct : NatList.Distinct s) {p : Nat} (hp : IsPrime p) :
    And (NatList.Mem p s → Eq (valuation p (NatList.powers s k).prod) (k p))
      (Not (NatList.Mem p s) → Eq (valuation p (NatList.powers s k).prod) Nat.zero) :=
  NatList.rec (motive := fun s => NatList.AllPrime s → NatList.Distinct s →
      And (NatList.Mem p s → Eq (valuation p (NatList.powers s k).prod) (k p))
        (Not (NatList.Mem p s) → Eq (valuation p (NatList.powers s k).prod) Nat.zero))
    (fun _ _ => And.intro (fun m => False.elim m) (fun _ => valuation_one hp.left))
    (fun q t ih hs hd =>
      have hq : IsPrime q := hs q (Or.inl rfl)
      have positive : Nat.lt Nat.zero (NatList.powers t k).prod :=
        NatList.prod_map_pos (f := fun p => p.pow (k p)) (s := t)
          (fun r m => pow_pos (hs.tail r m).pos (k r))
      have split := valuation_mul hp (pow_pos hq.pos (k q)) positive
      have rest := ih hs.tail hd.right
      have other (ne : Not (Eq p q)) : Eq (valuation p (NatList.powers (NatList.cons q t) k).prod)
          (valuation p (NatList.powers t k).prod) :=
        split.trans ((congrArg (fun x : Nat => x.add (valuation p (NatList.powers t k).prod))
          ((valuation_pow hp hq.pos (k q)).trans
            ((congrArg (fun x : Nat => x.mul (k q)) (valuation_prime_of_ne hp hq ne)).trans
              (Nat.zero_mul _)))).trans (Nat.zero_add _))
      And.intro
        (fun m => (NatList.eq_or_ne p q).elim
          (fun e =>
            have absent : Not (NatList.Mem p t) := Eq.subst
              (motive := fun x => Not (NatList.Mem x t)) e.symm hd.left
            split.trans ((Eq.map₂ Nat.add
              (Eq.subst (motive := fun x => Eq (valuation p (x.pow (k x))) (k p)) e
                (valuation_prime_pow hp (k p))) (rest.right absent)).trans (Nat.add_zero _)))
          (fun ne => (other ne).trans (rest.left (m.elim (fun e => False.elim (ne e))
            (fun m => m)))))
        (fun n => (other (fun e => n (Or.inl e))).trans (rest.right (fun m => n (Or.inr m)))))
    s hs distinct

/-- **Canonical factorization.** For a list of different primes and a positive number, the
product of the powers `p ^ v_p(n)` over the list equals `n` exactly when the list contains every
prime divisor of `n`. -/
theorem prod_powers_valuation_iff {n : Nat} (hn : Nat.lt Nat.zero n) {s : NatList}
    (hs : NatList.AllPrime s) (distinct : NatList.Distinct s) :
    Iff (Eq (NatList.powers s (fun p => valuation p n)).prod n)
      (∀ p, IsPrime p → Dvd p n → NatList.Mem p s) :=
  have positive : Nat.lt Nat.zero (NatList.powers s (fun p => valuation p n)).prod :=
    NatList.prod_map_pos (f := fun p => p.pow (valuation p n)) (s := s)
      (fun r m => pow_pos (hs r m).pos (valuation r n))
  Iff.intro
    (fun h p hp hd => (NatList.mem_or_not_mem p s).elim (fun m => m) (fun absent =>
      False.elim ((valuation_eq_zero_iff hp.left hn).mp
        ((congrArg (valuation p) h).symm.trans
          ((valuation_prod_powers (fun p => valuation p n) hs distinct hp).right absent)) hd)))
    (fun h => (eq_iff_valuation_eq positive hn).mpr (fun p hp =>
      have known := valuation_prod_powers (fun p => valuation p n) hs distinct hp
      (NatList.mem_or_not_mem p s).elim known.left
        (fun absent => (known.right absent).trans
          ((valuation_eq_zero_iff hp.left hn).mpr (fun hd => absent (h p hp hd))).symm)))

end Omega.Arithmetic
