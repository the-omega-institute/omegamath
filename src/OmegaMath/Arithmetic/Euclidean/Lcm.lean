/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Arithmetic.IntCongruence
public import OmegaMath.Arithmetic.Euclidean.Reduced
public import OmegaMath.Arithmetic.Euclidean.Prime

/-!
Omega original.

The least common multiple of two numbers and of a finite list. The greatest common divisor
distributes over it, and for positive numbers it equals the product exactly when the numbers
are pairwise coprime.
-/

noncomputable section

@[expose] public section

namespace Omega.Arithmetic

open Omega

/-! ### Two numbers -/

/-- The least common multiple, zero when one of the numbers is zero. -/
def lcm (a b : Nat) : Nat := a.mul (reducedDenominator a b)

/-- The greatest common divisor times the least common multiple is the product. -/
theorem gcd_mul_lcm (a b : Nat) : Eq ((gcd a b).mul (lcm a b)) (a.mul b) :=
  (Nat.mul_left_comm (gcd a b) a (reducedDenominator a b)).trans
    (congrArg a.mul (gcd_mul_reducedDenominator a b))

/-- The least common multiple as a multiple of the second number. -/
theorem lcm_eq_mul_reducedNumerator (a b : Nat) :
    Eq (lcm a b) (b.mul (reducedNumerator a b)) :=
  (reduced_same_ratio a b).symm.trans (Nat.mul_comm (reducedNumerator a b) b)

/-- The first number divides the least common multiple. -/
theorem dvd_lcm_left (a b : Nat) : Dvd a (lcm a b) := dvd_mul_right a (reducedDenominator a b)

/-- The second number divides the least common multiple. -/
theorem dvd_lcm_right (a b : Nat) : Dvd b (lcm a b) :=
  Eq.subst (motive := Dvd b) (lcm_eq_mul_reducedNumerator a b).symm
    (dvd_mul_right b (reducedNumerator a b))

/-- The least common multiple divides every common multiple. -/
theorem lcm_dvd {a b n : Nat} (ha : Dvd a n) (hb : Dvd b n) : Dvd (lcm a b) n :=
  let g := gcd a b
  let p := reducedNumerator a b
  let q := reducedDenominator a b
  (eq_zero_or_pos a).elim
    (fun hz =>
      have zero : Eq n Nat.zero :=
        eq_zero_of_zero_dvd (Eq.subst (motive := fun x => Dvd x n) hz ha)
      Eq.subst (motive := Dvd (lcm a b)) zero.symm (dvd_zero (lcm a b)))
    (fun positive => ha.elim (fun k hk =>
      have hg : Nat.lt Nat.zero g := (gcd_pos_iff a b).mpr (Or.inl positive)
      have coprime : Eq (gcd p q) Nat.one := (reduced_coprime_iff a b).mpr (Or.inl positive)
      have whole : Dvd (g.mul q) (g.mul (p.mul k)) :=
        Eq.subst (motive := fun x => Dvd x (g.mul (p.mul k)))
          (gcd_mul_reducedDenominator a b).symm
          (Eq.subst (motive := Dvd b)
            (hk.trans ((congrArg (fun x : Nat => x.mul k)
              (gcd_mul_reducedNumerator a b).symm).trans (Nat.mul_assoc g p k))) hb)
      have factor : Dvd q k := dvd_of_dvd_mul_of_gcd_eq_one ((gcd_comm q p).trans coprime)
        ((mul_dvd_mul_left_iff hg).mp whole)
      Eq.subst (motive := Dvd (lcm a b)) hk.symm (mul_dvd_mul (dvd_refl a) factor)))

/-- The multiples of the least common multiple are the common multiples. -/
theorem lcm_dvd_iff (a b n : Nat) : Iff (Dvd (lcm a b) n) (And (Dvd a n) (Dvd b n)) :=
  Iff.intro
    (fun h => And.intro (dvd_trans (dvd_lcm_left a b) h) (dvd_trans (dvd_lcm_right a b) h))
    (fun h => lcm_dvd h.left h.right)

/-- The least common multiple divides a number exactly when both numbers do, with the numbers
left implicit. -/
theorem lcm_dvd_iff_dvd_and_dvd {a b k : Nat} :
    Iff (Dvd (lcm a b) k) (And (Dvd a k) (Dvd b k)) := lcm_dvd_iff a b k

/-- The least common multiple of positive numbers is positive. -/
theorem lcm_pos {a b : Nat} (ha : Nat.lt Nat.zero a) (hb : Nat.lt Nat.zero b) :
    Nat.lt Nat.zero (lcm a b) :=
  pos_of_ne_zero (fun zero => ne_of_lt (mul_pos ha hb)
    ((gcd_mul_lcm a b).symm.trans (congrArg (gcd a b).mul zero)).symm)

/-- The product of `Nat.gcd` and the least common multiple is the product of the numbers. -/
theorem natGcd_mul_lcm (a b : Nat) : Eq ((Nat.gcd a b).mul (lcm a b)) (a.mul b) :=
  Eq.subst (motive := fun g => Eq (g.mul (lcm a b)) (a.mul b)) (gcd_eq_natGcd a b)
    (gcd_mul_lcm a b)

/-- The least common multiple of coprime numbers is their product. -/
theorem lcm_eq_mul_of_gcd_eq_one {a b : Nat} (h : Eq (gcd a b) Nat.one) :
    Eq (lcm a b) (a.mul b) :=
  (Nat.one_mul (lcm a b)).symm.trans
    ((congrArg (fun g : Nat => g.mul (lcm a b)) h.symm).trans (gcd_mul_lcm a b))

/-- The greatest common divisor distributes over the least common multiple. -/
theorem gcd_lcm_distrib (u v n : Nat) :
    Eq (gcd (lcm u v) n) (lcm (gcd u n) (gcd v n)) :=
  let d := gcd (lcm u v) n
  let x := lcm (gcd u n) (gcd v n)
  let p := reducedNumerator u v
  let q := reducedDenominator u v
  have dl : Dvd d (lcm u v) := gcd_dvd_left (lcm u v) n
  have dn : Dvd d n := gcd_dvd_right (lcm u v) n
  have lower : Dvd d x := (eq_zero_or_pos u).elim
    (fun hz => dvd_trans dn (dvd_trans
      (dvd_gcd (Eq.subst (motive := Dvd n) hz.symm (dvd_zero n)) (dvd_refl n))
      (dvd_lcm_left (gcd u n) (gcd v n))))
    (fun positive =>
      have coprime : Eq (gcd p q) Nat.one := (reduced_coprime_iff u v).mpr (Or.inl positive)
      have first : Dvd d (x.mul p) := dvd_trans
        (Eq.subst (motive := Dvd d) (gcd_mul_right v n p)
          (dvd_gcd (Eq.subst (motive := Dvd d) (lcm_eq_mul_reducedNumerator u v) dl)
            (dvd_trans dn (dvd_mul_right n p))))
        (mul_dvd_mul (dvd_lcm_right (gcd u n) (gcd v n)) (dvd_refl p))
      have second : Dvd d (x.mul q) := dvd_trans
        (Eq.subst (motive := Dvd d) (gcd_mul_right u n q)
          (dvd_gcd dl (dvd_trans dn (dvd_mul_right n q))))
        (mul_dvd_mul (dvd_lcm_left (gcd u n) (gcd v n)) (dvd_refl q))
      Eq.subst (motive := Dvd d)
        ((gcd_mul_left x p q).trans ((congrArg x.mul coprime).trans (Nat.mul_one x)))
        (dvd_gcd first second))
  dvd_antisymm lower (lcm_dvd
    (dvd_gcd (dvd_trans (gcd_dvd_left u n) (dvd_lcm_left u v)) (gcd_dvd_right u n))
    (dvd_gcd (dvd_trans (gcd_dvd_left v n) (dvd_lcm_right u v)) (gcd_dvd_right v n)))

namespace NatList

/-! ### Finite lists -/

/-- The least common multiple of a list, equal to one for the empty list. -/
def lcm (s : NatList) : Nat :=
  NatList.rec Nat.one (fun head _ tailLcm => Arithmetic.lcm head tailLcm) s

/-- The multiples of the least common multiple of a list are the common multiples of its
entries. -/
theorem lcm_dvd_iff (s : NatList) (n : Nat) : Iff (Dvd s.lcm n) (∀ m, Mem m s → Dvd m n) :=
  NatList.rec (motive := fun s => Iff (Dvd s.lcm n) (∀ m, Mem m s → Dvd m n))
    (Iff.intro (fun _ _ h => False.elim h) (fun _ => one_dvd n))
    (fun head tail ih =>
      have split := Arithmetic.lcm_dvd_iff head tail.lcm n
      Iff.intro
        (fun h m hm => hm.elim
          (fun e => Eq.subst (motive := fun k => Dvd k n) e.symm (split.mp h).left)
          (ih.mp (split.mp h).right m))
        (fun h => split.mpr (And.intro (h head (Or.inl rfl))
          (ih.mpr (fun m hm => h m (Or.inr hm)))))) s

/-- Every entry divides the least common multiple of the list. -/
theorem dvd_lcm_of_mem {m : Nat} {s : NatList} (h : Mem m s) : Dvd m s.lcm :=
  (lcm_dvd_iff s s.lcm).mp (dvd_refl s.lcm) m h

/-- The least common multiple of a list divides the product. -/
theorem lcm_dvd_prod (s : NatList) : Dvd s.lcm s.prod :=
  (lcm_dvd_iff s s.prod).mpr (fun _ hm => dvd_prod_of_mem hm)

/-- Either all entries of a list are positive or zero is an entry. -/
theorem pos_or_zero_mem (s : NatList) :
    Or (∀ m, Mem m s → Nat.lt Nat.zero m) (Mem Nat.zero s) :=
  NatList.rec (motive := fun s => Or (∀ m, Mem m s → Nat.lt Nat.zero m) (Mem Nat.zero s))
    (Or.inl (fun _ h => False.elim h))
    (fun head _ ih => (eq_zero_or_pos head).elim (fun h => Or.inr (Or.inl h.symm))
      (fun h => ih.elim
        (fun t => Or.inl (fun m hm => hm.elim
          (fun e => Eq.subst (motive := Nat.lt Nat.zero) e.symm h) (t m)))
        (fun t => Or.inr (Or.inr t)))) s

/-- The least common multiple of a list is positive exactly when all entries are positive. -/
theorem lcm_pos_iff (s : NatList) :
    Iff (Nat.lt Nat.zero s.lcm) (∀ m, Mem m s → Nat.lt Nat.zero m) :=
  Iff.intro (fun h _ hm => pos_of_dvd_of_pos (dvd_lcm_of_mem hm) h)
    (fun h => pos_of_dvd_of_pos (lcm_dvd_prod s) (prod_pos h))

/-- The least common multiple of a list is zero exactly when zero is an entry. -/
theorem lcm_eq_zero_iff (s : NatList) : Iff (Eq s.lcm Nat.zero) (Mem Nat.zero s) :=
  Iff.intro
    (fun h => (pos_or_zero_mem s).elim
      (fun p => False.elim (ne_of_lt ((lcm_pos_iff s).mpr p) h.symm)) (fun z => z))
    (fun h => eq_zero_of_zero_dvd (dvd_lcm_of_mem h))

/-- The greatest common divisor of `n` with the least common multiple of a list divides `k`
exactly when the greatest common divisor of `n` with each entry does. -/
theorem gcd_lcm_dvd_iff (s : NatList) (n k : Nat) :
    Iff (Dvd (gcd s.lcm n) k) (∀ m, Mem m s → Dvd (gcd m n) k) :=
  NatList.rec (motive := fun s => Iff (Dvd (gcd s.lcm n) k) (∀ m, Mem m s → Dvd (gcd m n) k))
    (Iff.intro (fun _ _ h => False.elim h)
      (fun _ => Eq.subst (motive := fun d => Dvd d k) (gcd_one_left n).symm (one_dvd k)))
    (fun head tail ih =>
      have split : Iff (Dvd (gcd (Arithmetic.lcm head tail.lcm) n) k)
          (And (Dvd (gcd head n) k) (Dvd (gcd tail.lcm n) k)) :=
        Eq.subst (motive := fun d => Iff (Dvd d k)
            (And (Dvd (gcd head n) k) (Dvd (gcd tail.lcm n) k)))
          (gcd_lcm_distrib head tail.lcm n).symm
          (Arithmetic.lcm_dvd_iff (gcd head n) (gcd tail.lcm n) k)
      Iff.intro
        (fun h m hm => hm.elim
          (fun e => Eq.subst (motive := fun x => Dvd (gcd x n) k) e.symm (split.mp h).left)
          (ih.mp (split.mp h).right m))
        (fun h => split.mpr (And.intro (h head (Or.inl rfl))
          (ih.mpr (fun m hm => h m (Or.inr hm)))))) s

/-- The least common multiple of pairwise coprime numbers is their product. -/
theorem lcm_eq_prod {s : NatList} (h : PairwiseCoprime s) : Eq s.lcm s.prod :=
  dvd_antisymm (lcm_dvd_prod s) ((prod_dvd_iff h s.lcm).mpr (fun _ hm => dvd_lcm_of_mem hm))

/-- For positive numbers the least common multiple equals the product exactly when the
numbers are pairwise coprime. -/
theorem lcm_eq_prod_iff {s : NatList} (positive : ∀ m, Mem m s → Nat.lt Nat.zero m) :
    Iff (Eq s.lcm s.prod) (PairwiseCoprime s) :=
  Iff.intro
    (NatList.rec (motive := fun s => (∀ m, Mem m s → Nat.lt Nat.zero m) →
        Eq s.lcm s.prod → PairwiseCoprime s) (fun _ _ => True.intro)
      (fun head tail ih pos same =>
        let L := tail.lcm
        let P := tail.prod
        let g := gcd head L
        have tailPos : ∀ m, Mem m tail → Nat.lt Nat.zero m := fun m hm => pos m (Or.inr hm)
        have scaled : Eq (head.mul (g.mul P)) (head.mul L) :=
          (Nat.mul_left_comm head g P).trans
            ((congrArg g.mul same.symm).trans (gcd_mul_lcm head L))
        have factor : Eq (g.mul P) L := mul_left_cancel (pos head (Or.inl rfl)) scaled
        have below : Eq L P := dvd_antisymm (lcm_dvd_prod tail)
          (Eq.subst (motive := Dvd P) factor (dvd_mul_left P g))
        have unit : Eq (gcd head L) Nat.one := mul_right_cancel (prod_pos tailPos)
          (factor.trans (below.trans (Nat.one_mul P).symm))
        And.intro ((gcd_prod_eq_one_iff head tail).mp
          (Eq.subst (motive := fun x => Eq (gcd head x) Nat.one) below unit))
          (ih tailPos below)) s positive)
    lcm_eq_prod

/-- Congruence modulo the least common multiple of a list is congruence modulo each entry. -/
theorem intCong_lcm_iff (s : NatList) (x y : Int) :
    Iff (IntCong (Int.ofNat s.lcm) x y) (∀ m, Mem m s → IntCong (Int.ofNat m) x y) :=
  have whole := lcm_dvd_iff s (x.sub y).natAbs
  Iff.intro
    (fun h m hm => (intDvd_ofNat_iff m (x.sub y)).mpr
      (whole.mp ((intDvd_ofNat_iff s.lcm (x.sub y)).mp h) m hm))
    (fun h => (intDvd_ofNat_iff s.lcm (x.sub y)).mpr
      (whole.mpr (fun m hm => (intDvd_ofNat_iff m (x.sub y)).mp (h m hm))))

/-- Congruence modulo the greatest common divisor of `n` with the least common multiple of a
list is congruence modulo the greatest common divisor of `n` with each entry. -/
theorem intCong_gcd_lcm_iff (s : NatList) (n : Nat) (x y : Int) :
    Iff (IntCong (Int.ofNat (gcd s.lcm n)) x y)
      (∀ m, Mem m s → IntCong (Int.ofNat (gcd m n)) x y) :=
  have whole := gcd_lcm_dvd_iff s n (x.sub y).natAbs
  Iff.intro
    (fun h m hm => (intDvd_ofNat_iff (gcd m n) (x.sub y)).mpr
      (whole.mp ((intDvd_ofNat_iff (gcd s.lcm n) (x.sub y)).mp h) m hm))
    (fun h => (intDvd_ofNat_iff (gcd s.lcm n) (x.sub y)).mpr
      (whole.mpr (fun m hm => (intDvd_ofNat_iff (gcd m n) (x.sub y)).mp (h m hm))))

end NatList

end Omega.Arithmetic
