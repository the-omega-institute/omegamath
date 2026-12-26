/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Arithmetic.Factorization.PrimeDivisors

/-!
Omega original.

Euler's totient, defined by counting: its behaviour under multiplication by a prime, its
multiplicativity, the formula through the prime divisors, and squarefree numbers.
-/

noncomputable section

@[expose] public section

namespace Omega.Arithmetic

open Omega

/-- Euler's totient: the number of `k < n` that are coprime to `n`. -/
def totient (n : Nat) : Nat := countBelow (fun k => natEq (gcd k n) Nat.one) n

/-- The totient counts exactly the numbers `k < n` with greatest common divisor one with `n`:
it is the length of a list without repetitions that contains exactly these numbers. -/
theorem totient_eq_length (n : Nat) : Exists (fun s : NatList => And (Eq (totient n) s.length)
    (And (NatList.Distinct s)
      (∀ k, Iff (NatList.Mem k s) (And (Nat.lt k n) (Eq (gcd k n) Nat.one))))) :=
  let test := fun k => natEq (gcd k n) Nat.one
  Exists.intro (listBelow test n) (And.intro (length_listBelow test n).symm
    (And.intro (distinct_listBelow test n) (fun k => Iff.trans (mem_listBelow_iff test n k)
      (Iff.intro (fun h => And.intro h.left ((natEq_iff _ _).mp h.right))
        (fun h => And.intro h.left ((natEq_iff _ _).mpr h.right))))))

private theorem test_congr {a m b n : Nat}
    (h : Iff (Eq (gcd a m) Nat.one) (Eq (gcd b n) Nat.one)) :
    Eq (natEq (gcd a m) Nat.one) (natEq (gcd b n) Nat.one) :=
  bool_eq_of_iff (Iff.trans (natEq_iff _ _) (Iff.trans h (Iff.symm (natEq_iff _ _))))

private theorem count_full_periods (m n : Nat) :
    Eq (countBelow (fun k => natEq (gcd k m) Nat.one) (n.mul m)) ((totient m).mul n) :=
  (congrArg (countBelow (fun k => natEq (gcd k m) Nat.one)) (Nat.mul_comm n m)).trans
    (countBelow_mul_of_periodic (f := fun k => natEq (gcd k m) Nat.one) (m := m)
      (fun k => congrArg (fun g : Nat => natEq g Nat.one)
        ((congrArg (fun x : Nat => gcd x m) ((Nat.add_comm m k).trans
          (congrArg (Nat.add k) (Nat.mul_one m).symm))).trans (gcd_add_mul_left m k Nat.one))) n)

private theorem block_count {f g : Nat → Bool} {p : Nat} (hp : Nat.lt Nat.zero p)
    (zero : Eq (g Nat.zero) Bool.false)
    (same : ∀ i, Nat.lt Nat.zero i → Nat.lt i p → Eq (g i) (f i)) :
    Eq ((countBelow g p).add (bit (f Nat.zero))) (countBelow f p) :=
  Nat.rec (motive := fun p => Nat.lt Nat.zero p →
      (∀ i, Nat.lt Nat.zero i → Nat.lt i p → Eq (g i) (f i)) →
      Eq ((countBelow g p).add (bit (f Nat.zero))) (countBelow f p))
    (fun h _ => False.elim (lt_irrefl Nat.zero h))
    (fun q ih _ same => (eq_zero_or_pos q).elim
      (fun e => Eq.subst (motive := fun q : Nat => Eq ((countBelow g q.succ).add (bit (f Nat.zero)))
          (countBelow f q.succ)) e.symm
        (congrArg (fun b : Bool => (Nat.zero.add (bit b)).add (bit (f Nat.zero))) zero))
      (fun positive => (Nat.add_right_comm (countBelow g q) (bit (g q)) (bit (f Nat.zero))).trans
        (Eq.map₂ Nat.add (ih positive (fun i h k => same i h (Nat.le.step k)))
          (congrArg bit (same q positive (Nat.le_refl _)))))) p hp same

private theorem count_without_multiples {f g : Nat → Bool} {p : Nat} (hp : Nat.lt Nat.zero p)
    (zero : ∀ j, Eq (g (p.mul j)) Bool.false)
    (same : ∀ j i, Nat.lt Nat.zero i → Nat.lt i p → Eq (g ((p.mul j).add i)) (f ((p.mul j).add i)))
    (n : Nat) :
    Eq ((countBelow g (p.mul n)).add (countBelow (fun j => f (p.mul j)) n))
      (countBelow f (p.mul n)) :=
  Nat.rec (motive := fun n => Eq ((countBelow g (p.mul n)).add
      (countBelow (fun j => f (p.mul j)) n)) (countBelow f (p.mul n))) rfl
    (fun n ih =>
      let start := p.mul n
      (congrArg (fun x : Nat => x.add ((countBelow (fun j => f (p.mul j)) n).add (bit (f start))))
        (countBelow_add g start p)).trans
        ((Nat.add_add_add_comm _ _ _ _).trans
          ((Eq.map₂ Nat.add ih (block_count (f := fun i => f (start.add i))
            (g := fun i => g (start.add i)) hp (zero n) (same n))).trans
            (countBelow_add f start p).symm))) n

/-- Multiplying a number by a prime that already divides it multiplies the totient by it. -/
theorem totient_prime_mul_of_dvd {p m : Nat} (hd : Dvd p m) :
    Eq (totient (p.mul m)) (p.mul (totient m)) :=
  (countBelow_congr (g := fun k => natEq (gcd k m) Nat.one) (p.mul m)
    (fun k _ => test_congr (Iff.intro
      (fun h => ((gcd_mul_eq_one_iff k p m).mp h).right)
      (fun h => (gcd_mul_eq_one_iff k p m).mpr
        (And.intro (gcd_eq_one_of_dvd h (dvd_refl k) hd) h))))).trans
    ((count_full_periods m p).trans (Nat.mul_comm (totient m) p))

/-- Multiplying a number by a prime `p` that does not divide it multiplies the totient by
`p - 1`. -/
theorem totient_prime_mul_of_not_dvd {p m : Nat} (hp : IsPrime p) (hd : Not (Dvd p m)) :
    Eq (totient (p.mul m)) ((Nat.sub p Nat.one).mul (totient m)) :=
  let f := fun k => natEq (gcd k m) Nat.one
  let g := fun k => natEq (gcd k (p.mul m)) Nat.one
  have coprime : Eq (gcd p m) Nat.one := (prime_gcd_eq_one_iff_not_dvd hp m).mpr hd
  have zero (j : Nat) : Eq (g (p.mul j)) Bool.false :=
    (bool_cases (g (p.mul j))).elim
      (fun t => False.elim (hp.not_dvd_one (Eq.subst (motive := Dvd p) ((natEq_iff _ _).mp t)
        (dvd_gcd (dvd_mul_right p j) (dvd_mul_right p m))))) (fun e => e)
  have same (j i : Nat) (hi : Nat.lt Nat.zero i) (small : Nat.lt i p) :
      Eq (g ((p.mul j).add i)) (f ((p.mul j).add i)) :=
    have free : Eq (gcd ((p.mul j).add i) p) Nat.one :=
      (gcd_mul_add_left p j i).trans ((gcd_comm i p).trans
        ((prime_gcd_eq_one_iff_not_dvd hp i).mpr
          (fun h => lt_irrefl i (lt_of_lt_of_le small (le_of_dvd_of_pos h hi)))))
    test_congr (Iff.intro (fun h => ((gcd_mul_eq_one_iff _ p m).mp h).right)
      (fun h => (gcd_mul_eq_one_iff _ p m).mpr (And.intro free h)))
  have multiples : Eq (countBelow (fun j => f (p.mul j)) m) (totient m) :=
    countBelow_congr m (fun j _ => test_congr (Iff.intro
      (fun h => gcd_eq_one_of_dvd h (dvd_mul_left j p) (dvd_refl m))
      (fun h => (gcd_comm _ _).trans ((gcd_mul_eq_one_iff m p j).mpr
        (And.intro ((gcd_comm m p).trans coprime) ((gcd_comm m j).trans h))))))
  have total : Eq ((totient (p.mul m)).add (totient m)) ((totient m).mul p) :=
    (congrArg (Nat.add (totient (p.mul m))) multiples.symm).trans
      ((count_without_multiples hp.pos zero same m).trans (count_full_periods m p))
  Nat.rec (motive := fun q => Nat.lt Nat.zero q →
      Eq ((totient (p.mul m)).add (totient m)) ((totient m).mul q) →
      Eq (totient (p.mul m)) ((Nat.sub q Nat.one).mul (totient m)))
    (fun h _ => False.elim (lt_irrefl Nat.zero h))
    (fun q _ _ h => (Nat.add_right_cancel h).trans (Nat.mul_comm (totient m) q)) p hp.pos total

/-- The totient of a prime `p` is `p - 1`. -/
theorem totient_prime {p : Nat} (hp : IsPrime p) : Eq (totient p) (Nat.sub p Nat.one) :=
  (congrArg totient (Nat.mul_one p)).symm.trans
    ((totient_prime_mul_of_not_dvd hp hp.not_dvd_one).trans (Nat.mul_one _))

/-- The totient of a prime power `p ^ (k + 1)` is `p ^ k · (p - 1)`. -/
theorem totient_prime_pow {p : Nat} (hp : IsPrime p) (k : Nat) :
    Eq (totient (p.pow k.succ)) ((p.pow k).mul (Nat.sub p Nat.one)) :=
  Nat.rec (motive := fun k => Eq (totient (p.pow k.succ)) ((p.pow k).mul (Nat.sub p Nat.one)))
    ((congrArg totient (Nat.one_mul p)).trans
      ((totient_prime hp).trans (Nat.one_mul _).symm))
    (fun k ih => (congrArg totient (Nat.mul_comm (p.pow k.succ) p)).trans
      ((totient_prime_mul_of_dvd (dvd_mul_left p (p.pow k))).trans
        ((congrArg (Nat.mul p) ih).trans ((Nat.mul_assoc p (p.pow k) _).symm.trans
          (congrArg (fun x : Nat => x.mul (Nat.sub p Nat.one)) (Nat.mul_comm p (p.pow k))))))) k

private theorem dvd_or_not (d n : Nat) : Or (Dvd d n) (Not (Dvd d n)) :=
  (bool_cases (dvdTest d n)).elim (fun t => Or.inl ((dvdTest_iff d n).mp t))
    (fun f => Or.inr (fun h => bool_false_ne_true (f.symm.trans ((dvdTest_iff d n).mpr h))))

/-- **The totient is multiplicative** on coprime factors. -/
theorem totient_mul_of_coprime {a b : Nat} (h : Eq (gcd a b) Nat.one) :
    Eq (totient (a.mul b)) ((totient a).mul (totient b)) :=
  (eq_zero_or_pos a).elim
    (fun e => Eq.subst (motive := fun a => Eq (totient (a.mul b)) ((totient a).mul (totient b)))
      e.symm ((congrArg totient (Nat.zero_mul b)).trans (Nat.zero_mul (totient b)).symm))
    (fun ha => prime_mul_induction (P := fun a => Eq (gcd a b) Nat.one →
        Eq (totient (a.mul b)) ((totient a).mul (totient b)))
      (fun _ => (congrArg totient (Nat.one_mul b)).trans (Nat.one_mul _).symm)
      (fun q n hq _ ih h =>
        have hn : Eq (gcd n b) Nat.one := gcd_eq_one_of_dvd h (dvd_mul_left n q) (dvd_refl b)
        have hb : Not (Dvd q b) := (prime_gcd_eq_one_iff_not_dvd hq b).mp
          (gcd_eq_one_of_dvd h (dvd_mul_right q n) (dvd_refl b))
        have start : Eq (totient ((q.mul n).mul b)) (totient (q.mul (n.mul b))) :=
          congrArg totient (Nat.mul_assoc q n b)
        have finish (c : Nat) (e : Eq (totient (q.mul n)) (c.mul (totient n)))
            (g : Eq (totient (q.mul (n.mul b))) (c.mul (totient (n.mul b)))) :
            Eq (totient ((q.mul n).mul b)) ((totient (q.mul n)).mul (totient b)) :=
          start.trans (g.trans ((congrArg (Nat.mul c) (ih hn)).trans
            ((Nat.mul_assoc c _ _).symm.trans
              (congrArg (fun x : Nat => x.mul (totient b)) e.symm))))
        (dvd_or_not q n).elim
          (fun hd => finish q (totient_prime_mul_of_dvd hd)
            (totient_prime_mul_of_dvd (dvd_trans hd (dvd_mul_right n b))))
          (fun hd => finish (Nat.sub q Nat.one) (totient_prime_mul_of_not_dvd hq hd)
            (totient_prime_mul_of_not_dvd hq
              (fun k => (euclid_prime_dvd_mul hq k).elim hd hb)))) a ha h)

/-- **Totient and prime divisors.** For a positive number `n` and any list of its different prime
divisors, the totient times the product of these primes is `n` times the product of the
numbers `p - 1`. -/
theorem totient_mul_prod_prime_divisors {n : Nat} (hn : Nat.lt Nat.zero n) {s : NatList}
    (distinct : NatList.Distinct s)
    (member : ∀ p, Iff (NatList.Mem p s) (And (IsPrime p) (Dvd p n))) :
    Eq ((totient n).mul s.prod) (n.mul (NatList.map (fun p => Nat.sub p Nat.one) s).prod) :=
  prime_mul_induction (P := fun n => ∀ s, NatList.Distinct s →
      (∀ p, Iff (NatList.Mem p s) (And (IsPrime p) (Dvd p n))) →
      Eq ((totient n).mul s.prod) (n.mul (NatList.map (fun p => Nat.sub p Nat.one) s).prod))
    (fun s => NatList.rec (motive := fun s => NatList.Distinct s →
        (∀ p, Iff (NatList.Mem p s) (And (IsPrime p) (Dvd p Nat.one))) →
        Eq ((totient Nat.one).mul s.prod)
          (Nat.one.mul (NatList.map (fun p => Nat.sub p Nat.one) s).prod))
      (fun _ _ => rfl)
      (fun q _ _ _ h => False.elim
        (((h q).mp (Or.inl rfl)).left.not_dvd_one ((h q).mp (Or.inl rfl)).right)) s)
    (fun q n hq _ ih s hs member => (dvd_or_not q n).elim
      (fun hd =>
        have old := ih s hs (fun p => Iff.trans (member p) (Iff.intro
          (fun h => And.intro h.left ((euclid_prime_dvd_mul h.left h.right).elim
            (fun e => dvd_trans e hd) (fun e => e)))
          (fun h => And.intro h.left (dvd_trans h.right (dvd_mul_left n q)))))
        (congrArg (fun x : Nat => x.mul s.prod) (totient_prime_mul_of_dvd hd)).trans
          ((Nat.mul_assoc q (totient n) s.prod).trans
            ((congrArg (Nat.mul q) old).trans (Nat.mul_assoc q n _).symm)))
      (fun hd => (NatList.exists_perm_cons_of_mem
          ((member q).mpr (And.intro hq (dvd_mul_right q n)))).elim (fun t ht =>
        have ds := ht.distinct hs
        have old := ih t ds.right (fun p => Iff.intro
          (fun m =>
            have h := (member p).mp ((ht.mem_iff p).mpr (Or.inr m))
            And.intro h.left ((euclid_prime_dvd_mul h.left h.right).elim
              (fun e => False.elim (ds.left (Eq.subst (motive := fun x => NatList.Mem x t)
                ((prime_dvd_prime_iff_eq h.left hq).mp e) m))) (fun e => e)))
          (fun h => ((ht.mem_iff p).mp ((member p).mpr
            (And.intro h.left (dvd_trans h.right (dvd_mul_left n q))))).elim
              (fun e => False.elim (hd (Eq.subst (motive := fun x => Dvd x n) e h.right)))
              (fun m => m)))
        let c := Nat.sub q Nat.one
        let M := (NatList.map (fun p => Nat.sub p Nat.one) t).prod
        have left : Eq ((totient (q.mul n)).mul s.prod) ((c.mul q).mul (n.mul M)) :=
          (Eq.map₂ Nat.mul (totient_prime_mul_of_not_dvd hq hd) ht.prod_eq).trans
            ((Nat.mul_mul_mul_comm c (totient n) q t.prod).trans
              (congrArg (Nat.mul (c.mul q)) old))
        have right : Eq ((q.mul n).mul (NatList.map (fun p => Nat.sub p Nat.one) s).prod)
            ((c.mul q).mul (n.mul M)) :=
          (congrArg (Nat.mul (q.mul n)) (ht.map (fun p => Nat.sub p Nat.one)).prod_eq).trans
            ((Nat.mul_mul_mul_comm q n c M).trans
              (congrArg (fun x : Nat => x.mul (n.mul M)) (Nat.mul_comm q c)))
        left.trans right.symm))) n hn s distinct member

/-! ### Squarefree numbers -/

/-- A number is squarefree when one is the only number whose square divides it. -/
def Squarefree (d : Nat) : Prop := ∀ x : Nat, Dvd (x.mul x) d → Eq x Nat.one

/-- A squarefree number is positive. -/
theorem Squarefree.pos {d : Nat} (h : Squarefree d) : Nat.lt Nat.zero d :=
  (eq_zero_or_pos d).elim
    (fun e => False.elim (Nat.succ_ne_zero Nat.zero (h Nat.zero
      (Eq.subst (motive := Dvd (Nat.zero.mul Nat.zero)) e.symm (dvd_zero _))).symm))
    (fun p => p)

/-- A positive number is squarefree exactly when every prime has exponent at most one. -/
theorem squarefree_iff_valuation_le_one {d : Nat} (hd : Nat.lt Nat.zero d) :
    Iff (Squarefree d) (∀ p, IsPrime p → Nat.le (valuation p d) Nat.one) :=
  have square (p : Nat) : Eq (p.pow Nat.one.succ) (p.mul p) :=
    congrArg (fun x : Nat => x.mul p) (Nat.one_mul p)
  Iff.intro
    (fun h p hp => (le_or_lt (valuation p d) Nat.one).elim (fun e => e) (fun large =>
      False.elim (ne_of_lt hp.left (h p (Eq.subst (motive := fun x => Dvd x d) (square p)
        ((pow_dvd_iff_le_valuation hp.left hd Nat.one.succ).mpr large))).symm)))
    (fun h x hx => (NatList.eq_or_ne x Nat.one).elim (fun e => e) (fun ne =>
      (exists_prime_dvd x ne).elim (fun p hp => False.elim (lt_irrefl Nat.one
        (Nat.le_trans ((pow_dvd_iff_le_valuation hp.left.left hd Nat.one.succ).mp
          (Eq.subst (motive := fun y => Dvd y d) (square p).symm
            (dvd_trans (mul_dvd_mul hp.right hp.right) hx))) (h p hp.left))))))

/-- A positive number is squarefree exactly when it is the product of its different prime
divisors. -/
theorem squarefree_iff_prod_prime_divisors {d : Nat} (hd : Nat.lt Nat.zero d) {s : NatList}
    (distinct : NatList.Distinct s)
    (member : ∀ p, Iff (NatList.Mem p s) (And (IsPrime p) (Dvd p d))) :
    Iff (Squarefree d) (Eq s.prod d) :=
  have prime : NatList.AllPrime s := fun p m => ((member p).mp m).left
  Iff.trans (squarefree_iff_valuation_le_one hd) (Iff.intro
    (fun h =>
      have flat : Eq (NatList.powers s (fun p => valuation p d)).prod s.prod :=
        (NatList.prod_map_congr (f := fun p => p.pow (valuation p d)) (g := fun p => p) (s := s)
          (fun p m => (congrArg (Nat.pow p) (Nat.le_antisymm (h p (prime p m))
            ((valuation_pos_iff_dvd (prime p m).left hd).mpr ((member p).mp m).right))).trans
              (Nat.one_mul p))).trans (congrArg NatList.prod (NatList.map_id s))
      flat.symm.trans ((prod_powers_valuation_iff hd prime distinct).mpr
        (fun p hp hdvd => (member p).mpr (And.intro hp hdvd))))
    (fun e p hp => Eq.subst (motive := fun n => Nat.le n Nat.one)
      ((congrArg (valuation p) e.symm).trans (valuation_prod_eq_count hp prime)).symm
      ((NatList.distinct_iff_count_le_one s).mp distinct p)))

/-- **Totient of squarefree numbers, with converse.** A positive number is squarefree exactly when
its totient is the product of `p - 1` over its different prime divisors `p`. -/
theorem squarefree_iff_totient_eq_prod {d : Nat} (hd : Nat.lt Nat.zero d) {s : NatList}
    (distinct : NatList.Distinct s)
    (member : ∀ p, Iff (NatList.Mem p s) (And (IsPrime p) (Dvd p d))) :
    Iff (Squarefree d)
      (Eq (totient d) (NatList.map (fun p => Nat.sub p Nat.one) s).prod) :=
  let M := (NatList.map (fun p => Nat.sub p Nat.one) s).prod
  have formula := totient_mul_prod_prime_divisors hd distinct member
  have positive : Nat.lt Nat.zero M := NatList.prod_map_pos (fun p m =>
    Nat.rec (motive := fun p => Nat.lt Nat.one p → Nat.lt Nat.zero (Nat.sub p Nat.one))
      (fun h => False.elim (Nat.not_succ_le_zero Nat.one h))
      (fun _ _ h => Nat.le_of_succ_le_succ h) p ((member p).mp m).left.left)
  Iff.trans (squarefree_iff_prod_prime_divisors hd distinct member) (Iff.intro
    (fun e => mul_right_cancel hd ((congrArg (Nat.mul (totient d)) e).symm.trans
      (formula.trans (Nat.mul_comm d M))))
    (fun e => mul_left_cancel positive ((congrArg (fun x : Nat => x.mul s.prod) e).symm.trans
      (formula.trans (Nat.mul_comm d M)))))

/-- **Totient of a squarefree number.** If `d` is squarefree, the number of `k < d` coprime to `d`
is the product of `p - 1` over the different primes `p` that divide `d`. -/
theorem totient_eq_prod_sub_one_of_squarefree {d : Nat} (hd : Squarefree d) :
    Eq (totient d) (NatList.map (fun p => Nat.sub p Nat.one) (primeDivisors d)).prod :=
  (squarefree_iff_totient_eq_prod hd.pos (distinct_primeDivisors d)
    (mem_primeDivisors_iff hd.pos)).mp hd

/-- The product of a list of different primes has the product of the numbers `p - 1` as its
totient. -/
theorem totient_prod_of_distinct_primes {s : NatList} (prime : ∀ p, NatList.Mem p s → IsPrime p)
    (distinct : NatList.Distinct s) :
    Eq (totient s.prod) (NatList.map (fun p => Nat.sub p Nat.one) s).prod :=
  have positive : Nat.lt Nat.zero s.prod := NatList.AllPrime.prod_pos prime
  have member (p : Nat) : Iff (NatList.Mem p s) (And (IsPrime p) (Dvd p s.prod)) := Iff.intro
    (fun m => And.intro (prime p m) (NatList.dvd_prod_of_mem m))
    (fun h => (NatList.prime_dvd_prod_iff_mem h.left s prime).mp h.right)
  (squarefree_iff_totient_eq_prod positive distinct member).mp
    ((squarefree_iff_prod_prime_divisors positive distinct member).mpr rfl)

end Omega.Arithmetic
