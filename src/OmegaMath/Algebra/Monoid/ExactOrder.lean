/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaInit.Data.List.Lemmas
public import OmegaMath.Algebra.Monoid.Basic
public import OmegaMath.Arithmetic.Euclidean.EuclidLemma
public import OmegaMath.Arithmetic.Euclidean.Reduced

/-!
Omega original.

Computing the exact order of an element from one exponent `m > 0` with `x^m = 1`. Prime factors
are divided out of `m` as long as the smaller power is still one. The computation uses only a
test for "this power is one", so it is stated for any decidable set of exponents that behaves
like the set of all `k` with `x^k = 1`.
-/

noncomputable section

@[expose] public section

namespace Omega.ExactOrder

open Omega

/-- `P` contains zero, and adding an element of `P` does not change membership in `P`. The
exponents `k` with `x^k = 1` form such a set. -/
structure IsReturnSet (P : Nat → Prop) : Prop where
  zero : P Nat.zero
  add_iff : ∀ {a : Nat}, P a → ∀ b, Iff (P (a.add b)) (P b)

/-! ### The computation -/

/-- One attempt to divide `n` by `p`: it is made when `p` divides `n` and the quotient passes
the test. -/
def canStrip (test : Nat → Bool) (p n : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) Bool.false (test (Nat.div n p))
    (Arithmetic.natEq (Nat.mod n p) Nat.zero)

/-- Divide `n` by `p` as long as `p` divides the number and the quotient passes the test, at most
`fuel` times. -/
def stripFactorAux (test : Nat → Bool) (p fuel : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun n => n)
    (fun _ next n => Bool.rec (motive := fun _ => Nat) n (next (Nat.div n p))
      (canStrip test p n)) fuel

/-- Divide `n` by `p` as long as `p` divides the number and the quotient passes the test. -/
def stripFactor (test : Nat → Bool) (p n : Nat) : Nat := stripFactorAux test p n n

/-- Strip the factors of a list one after another, from left to right. -/
def stripFactors (test : Nat → Bool) (factors : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun n => n)
    (fun p _ rest n => rest (stripFactor test p n)) factors

/-! ### Correctness -/

/-- The number `n` can be divided by `p` without leaving `P`. -/
def Reducible (P : Nat → Prop) (p n : Nat) : Prop :=
  Exists (fun k : Nat => And (Eq n (p.mul k)) (P k))

/-- A return set contains all multiples of its elements. -/
theorem IsReturnSet.mul {P : Nat → Prop} (h : IsReturnSet P) {a : Nat} (ha : P a) (k : Nat) :
    P (a.mul k) :=
  Nat.rec (motive := fun k => P (a.mul k)) h.zero (fun k ih =>
    Eq.subst (motive := P) (Nat.add_comm a (a.mul k)) ((h.add_iff ha (a.mul k)).mpr ih)) k

/-- Two elements of a return set have a common divisor in the set. -/
theorem IsReturnSet.exists_common_dvd {P : Nat → Prop} (h : IsReturnSet P) (b : Nat) :
    ∀ a, P a → P b → Exists (fun g => And (P g) (And (Arithmetic.Dvd g a) (Arithmetic.Dvd g b))) :=
  Arithmetic.strongInduction (P := fun b => ∀ a, P a → P b →
      Exists (fun g => And (P g) (And (Arithmetic.Dvd g a) (Arithmetic.Dvd g b))))
    (fun b ih a ha hb => (Nat.eq_zero_or_pos b).elim
      (fun z => Exists.intro a (And.intro ha (And.intro (Arithmetic.dvd_refl a)
        (Eq.subst (motive := Arithmetic.Dvd a) z.symm (Arithmetic.dvd_zero a)))))
      (fun positive =>
        let q := Nat.div a b
        let r := Nat.mod a b
        have split : Eq ((b.mul q).add r) a := Nat.div_add_mod a b
        have hr : P r := (h.add_iff (h.mul hb q) r).mp (Eq.subst (motive := P) split.symm ha)
        (ih r (Nat.mod_lt a positive) b hb hr).elim (fun g hg =>
          Exists.intro g (And.intro hg.left (And.intro
            (Eq.subst (motive := Arithmetic.Dvd g) split
              (Arithmetic.dvd_add (Arithmetic.dvd_trans hg.right.left
                (Arithmetic.dvd_mul_right b q)) hg.right.right))
            hg.right.left))))) b

/-- A factor that can be stripped from a divisor `a` in the set can be stripped from every
multiple of `a`. -/
theorem IsReturnSet.reducible_of_dvd {P : Nat → Prop} (h : IsReturnSet P) {p a n : Nat}
    (hd : Arithmetic.Dvd a n) (ha : Reducible P p a) : Reducible P p n :=
  hd.elim (fun c hc => ha.elim (fun k hk => Exists.intro (k.mul c) (And.intro
    (hc.trans ((congrArg (fun t : Nat => t.mul c) hk.left).trans (Nat.mul_assoc p k c)))
    (h.mul hk.right c))))

private theorem canStrip_cases {P : Nat → Prop} {test : Nat → Bool}
    (decides : ∀ k, Iff (Eq (test k) Bool.true) (P k)) {p n : Nat} (hn : Nat.lt Nat.zero n) :
    Or (And (Eq (canStrip test p n) Bool.true)
        (And (Eq n (p.mul (Nat.div n p))) (P (Nat.div n p))))
      (And (Eq (canStrip test p n) Bool.false) (Not (Reducible P p n))) :=
  have cases : ∀ b : Bool, Eq (test (Nat.div n p)) b → Or (And (Eq b Bool.true) (P (Nat.div n p)))
      (And (Eq b Bool.false) (Not (P (Nat.div n p)))) := fun b =>
    Bool.rec (motive := fun b => Eq (test (Nat.div n p)) b →
        Or (And (Eq b Bool.true) (P (Nat.div n p)))
          (And (Eq b Bool.false) (Not (P (Nat.div n p)))))
      (fun e => Or.inr (And.intro rfl (fun h => Bool.noConfusion
        (e.symm.trans ((decides (Nat.div n p)).mpr h)))))
      (fun e => Or.inl (And.intro rfl ((decides (Nat.div n p)).mp e))) b
  Arithmetic.natEq_cases (Nat.mod n p) Nat.zero
    (fun b =>
      let strip := Bool.rec (motive := fun _ => Bool) Bool.false (test (Nat.div n p)) b
      Or (And (Eq strip Bool.true) (And (Eq n (p.mul (Nat.div n p))) (P (Nat.div n p))))
        (And (Eq strip Bool.false) (Not (Reducible P p n))))
    (fun zero =>
      have exact : Eq n (p.mul (Nat.div n p)) := (Nat.div_add_mod n p).symm.trans
        (congrArg (Nat.add (p.mul (Nat.div n p))) zero)
      (cases (test (Nat.div n p)) rfl).elim
        (fun h => Or.inl (And.intro h.left (And.intro exact h.right)))
        (fun h => Or.inr (And.intro h.left (fun red => red.elim (fun _ hk =>
          have positive : Nat.lt Nat.zero p := Nat.pos_of_ne_zero (fun z =>
            Nat.ne_of_gt hn (exact.trans
              ((congrArg (fun t : Nat => t.mul (Nat.div n p)) z).trans (Nat.zero_mul _))))
          h.right (Eq.subst (motive := P)
            (Arithmetic.mul_left_cancel positive (hk.left.symm.trans exact)) hk.right))))))
    (fun nonzero => Or.inr (And.intro rfl (fun red => red.elim (fun k hk => nonzero
      ((congrArg (fun t => Nat.mod t p) hk.left).trans (Nat.mul_mod_right p k))))))

/-- What stripping achieves: the result `M` is a positive divisor of `n` in `P`, and every prime
divisor of the removed cofactor divides one of the given factors. -/
private def Stripped (P : Nat → Prop) (used : Nat → Prop) (n M : Nat) : Prop :=
  And (Nat.lt Nat.zero M) (And (P M) (Exists (fun c : Nat => And (Eq n (M.mul c))
    (∀ q, Arithmetic.IsPrime q → Arithmetic.Dvd q c → used q))))

private theorem stripped_refl {P used : Nat → Prop} {n : Nat} (hn : Nat.lt Nat.zero n)
    (h : P n) : Stripped P used n n :=
  And.intro hn (And.intro h (Exists.intro Nat.one (And.intro (Nat.mul_one n).symm
    (fun _ hq hd => False.elim (hq.not_dvd_one hd)))))

private theorem stripped_trans {P used used' used'' : Nat → Prop} {n a b : Nat}
    (first : ∀ q, used q → used'' q) (second : ∀ q, used' q → used'' q)
    (h : Stripped P used n a) (g : Stripped P used' a b) : Stripped P used'' n b :=
  h.right.right.elim (fun c hc => g.right.right.elim (fun d hd =>
    And.intro g.left (And.intro g.right.left (Exists.intro (d.mul c) (And.intro
      (hc.left.trans ((congrArg (fun t : Nat => t.mul c) hd.left).trans (Nat.mul_assoc b d c)))
      (fun q hq hdvd => (Arithmetic.euclid_prime_dvd_mul (a := d) (b := c) hq hdvd).elim
        (fun l => second q (hd.right q hq l)) (fun r => first q (hc.right q hq r))))))))

private theorem dvd_of_stripped {P used : Nat → Prop} {n M : Nat} (h : Stripped P used n M) :
    Arithmetic.Dvd M n := h.right.right.elim (fun c hc => Exists.intro c hc.left)

private theorem stripFactorAux_spec {P : Nat → Prop} {test : Nat → Bool}
    (decides : ∀ k, Iff (Eq (test k) Bool.true) (P k)) (p fuel : Nat) :
    ∀ n, Nat.lt Nat.zero n → P n → (Nat.lt Nat.one p → Nat.le n fuel) →
      And (Stripped P (fun q => Arithmetic.Dvd q p) n (stripFactorAux test p fuel n))
        (Nat.lt Nat.one p → Not (Reducible P p (stripFactorAux test p fuel n))) :=
  Nat.rec (motive := fun fuel => ∀ n, Nat.lt Nat.zero n → P n →
      (Nat.lt Nat.one p → Nat.le n fuel) →
      And (Stripped P (fun q => Arithmetic.Dvd q p) n (stripFactorAux test p fuel n))
        (Nat.lt Nat.one p → Not (Reducible P p (stripFactorAux test p fuel n))))
    (fun _ hn h bound => And.intro (stripped_refl hn h)
      (fun hp => False.elim (Nat.lt_irrefl Nat.zero (Nat.lt_of_lt_of_le hn (bound hp)))))
    (fun fuel ih n hn h bound =>
      let q := Nat.div n p
      let next := fun b : Bool =>
        Bool.rec (motive := fun _ => Nat) n (stripFactorAux test p fuel q) b
      let Good := fun M : Nat => And (Stripped P (fun q => Arithmetic.Dvd q p) n M)
        (Nat.lt Nat.one p → Not (Reducible P p M))
      (canStrip_cases decides hn).elim
        (fun yes => Eq.subst (motive := fun b => Good (next b)) yes.left.symm
          (have positive : Nat.lt Nat.zero q := Nat.pos_of_ne_zero (fun z =>
            Nat.ne_of_gt hn (yes.right.left.trans (congrArg p.mul z)))
          have removed : Stripped P (fun r => Arithmetic.Dvd r p) n q :=
            And.intro positive (And.intro yes.right.right (Exists.intro p (And.intro
              (yes.right.left.trans (Nat.mul_comm p q)) (fun _ _ hd => hd))))
          have rest := ih q positive yes.right.right (fun hp =>
            Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Nat.div_lt_self hn hp) (bound hp)))
          And.intro (stripped_trans (fun _ h => h) (fun _ h => h) removed rest.left) rest.right))
        (fun no => Eq.subst (motive := fun b => Good (next b)) no.left.symm
          (And.intro (stripped_refl hn h) (fun _ => no.right)))) fuel

private theorem stripFactors_spec {P : Nat → Prop} (hP : IsReturnSet P) {test : Nat → Bool}
    (decides : ∀ k, Iff (Eq (test k) Bool.true) (P k)) (factors : List Nat) :
    ∀ n, Nat.lt Nat.zero n → P n →
      And (Stripped P (fun q => Exists (fun p => And (List.Mem p factors) (Arithmetic.Dvd q p)))
          n (stripFactors test factors n))
        (∀ p, List.Mem p factors → Nat.lt Nat.one p →
          Not (Reducible P p (stripFactors test factors n))) :=
  List.rec (motive := fun factors => ∀ n, Nat.lt Nat.zero n → P n →
      And (Stripped P (fun q => Exists (fun p => And (List.Mem p factors) (Arithmetic.Dvd q p)))
          n (stripFactors test factors n))
        (∀ p, List.Mem p factors → Nat.lt Nat.one p →
          Not (Reducible P p (stripFactors test factors n))))
    (fun _ hn h => And.intro (stripped_refl hn h)
      (fun _ hm => False.elim (List.not_mem_nil hm)))
    (fun p rest ih n hn h =>
      let a := stripFactor test p n
      have one := stripFactorAux_spec decides p n n hn h (fun _ => Nat.le_refl n)
      have more := ih a one.left.left one.left.right.left
      And.intro
        (stripped_trans
          (fun _ hq => Exists.intro p (And.intro (List.Mem.head rest) hq))
          (fun _ hq => hq.elim (fun r hr => Exists.intro r
            (And.intro (List.Mem.tail p hr.left) hr.right)))
          one.left more.left)
        (fun r hr large => (List.eq_or_mem_of_mem_cons hr).elim
          (fun e red => one.right (Eq.subst (motive := Nat.lt Nat.one) e large)
            (hP.reducible_of_dvd (dvd_of_stripped more.left)
              (Eq.subst (motive := fun t => Reducible P t (stripFactors test rest a)) e red)))
          (fun m => more.right r m large))) factors

/-- **Stripping prime factors gives the exact order.** Let `P` be a decidable set of exponents
closed as in `IsReturnSet`, and let `m > 0` be in `P`. Suppose the list contains every prime that
can be divided out of `m` once without leaving `P`; in particular a list of all prime divisors of
`m` will do. Then the result `M` is a positive divisor of `m`, and `P` consists exactly of the
multiples of `M`. The list may contain repetitions and any other numbers. -/
theorem stripFactors_exact {P : Nat → Prop} (hP : IsReturnSet P) {test : Nat → Bool}
    (decides : ∀ k, Iff (Eq (test k) Bool.true) (P k)) (factors : List Nat) {m : Nat}
    (hm : Nat.lt Nat.zero m) (h : P m)
    (cover : ∀ p, Arithmetic.IsPrime p → Reducible P p m → List.Mem p factors) :
    And (Nat.lt Nat.zero (stripFactors test factors m))
      (And (Arithmetic.Dvd (stripFactors test factors m) m)
        (∀ k, Iff (P k) (Arithmetic.Dvd (stripFactors test factors m) k))) :=
  let M := stripFactors test factors m
  have spec := stripFactors_spec hP decides factors m hm h
  have divides : Arithmetic.Dvd M m := dvd_of_stripped spec.left
  And.intro spec.left.left (And.intro divides (fun k => Iff.intro
    (fun hk => (hP.exists_common_dvd k M spec.left.right.left hk).elim (fun g hg =>
      hg.right.left.elim (fun c hc =>
        Arithmetic.natEq_cases c Nat.one (fun _ => Arithmetic.Dvd M k)
          (fun one => Eq.subst (motive := fun t => Arithmetic.Dvd t k)
            (hc.trans ((congrArg g.mul one).trans (Nat.mul_one g))).symm hg.right.right)
          (fun other => (Arithmetic.exists_prime_dvd c other).elim (fun q hq =>
            hq.right.elim (fun e he =>
              have red : Reducible P q M := Exists.intro (g.mul e) (And.intro
                (hc.trans ((congrArg g.mul he).trans (Nat.mul_left_comm g q e)))
                (hP.mul hg.left e))
              False.elim (spec.right q (cover q hq.left (hP.reducible_of_dvd divides red))
                hq.left.left red)))))))
    (fun hd => hd.elim (fun c hc =>
      Eq.subst (motive := P) hc.symm (hP.mul spec.left.right.left c)))))

/-- For a list of primes the covering condition is also necessary: the result describes `P`
exactly if and only if the list contains every prime that can be divided out of `m` once without
leaving `P`. -/
theorem stripFactors_exact_iff {P : Nat → Prop} (hP : IsReturnSet P) {test : Nat → Bool}
    (decides : ∀ k, Iff (Eq (test k) Bool.true) (P k)) {factors : List Nat}
    (primes : ∀ p, List.Mem p factors → Arithmetic.IsPrime p) {m : Nat}
    (hm : Nat.lt Nat.zero m) (h : P m) :
    Iff (∀ k, Iff (P k) (Arithmetic.Dvd (stripFactors test factors m) k))
      (∀ p, Arithmetic.IsPrime p → Reducible P p m → List.Mem p factors) :=
  Iff.intro
    (fun exact p hp red =>
      let M := stripFactors test factors m
      have spec := (stripFactors_spec hP decides factors m hm h).left
      spec.right.right.elim (fun c hc => red.elim (fun k hk =>
        ((exact k).mp hk.right).elim (fun e he =>
          have cofactor : Eq c (p.mul e) := Arithmetic.mul_left_cancel spec.left
            (hc.left.symm.trans (hk.left.trans ((congrArg p.mul he).trans
              (Nat.mul_left_comm p M e))))
          (hc.right p hp (Exists.intro e cofactor)).elim (fun q hq =>
            Eq.subst (motive := fun t => List.Mem t factors)
              ((Arithmetic.prime_dvd_prime_iff_eq hp (primes q hq.left)).mp hq.right).symm
              hq.left)))))
    (fun cover => (stripFactors_exact hP decides factors hm h cover).right.right)

/-! ### Orders in monoids -/

variable {A : Type u} {relation : A → A → Prop} {G : MonoidOps A relation}

/-- The exponents `k` with `x^k = 1` form a return set. -/
theorem isReturnSet_pow (laws : G.Laws) (x : A) :
    IsReturnSet (fun k => G.eqv (G.pow x k) G.one) :=
  IsReturnSet.mk (laws.refl G.one) (fun h b => laws.pow_add_eq_one_iff h b)

/-- The result of stripping the factors of a list from the exponent `m`, where `isOne` decides
whether an element is one. -/
def orderBy (G : MonoidOps A relation) (isOne : A → Bool) (x : A) (factors : List Nat)
    (m : Nat) : Nat :=
  stripFactors (fun k => isOne (G.pow x k)) factors m

/-- **Exact order by stripping prime factors.** In a monoid where being equal to one can be
decided, let `x^m = 1` with `m > 0` and let the list contain every prime divisor of `m`. Then the
computed `M` is positive, divides `m`, satisfies `x^M = 1`, and `x^k = 1` holds exactly for the
multiples `k` of `M`. -/
theorem orderBy_exact (laws : G.Laws) {isOne : A → Bool}
    (decides : ∀ a, Iff (Eq (isOne a) Bool.true) (G.eqv a G.one)) (x : A) (factors : List Nat)
    {m : Nat} (hm : Nat.lt Nat.zero m) (h : G.eqv (G.pow x m) G.one)
    (cover : ∀ p, Arithmetic.IsPrime p → Arithmetic.Dvd p m → List.Mem p factors) :
    let order := orderBy G isOne x factors m
    And (Nat.lt Nat.zero order) (And (Arithmetic.Dvd order m) (And (G.eqv (G.pow x order) G.one)
      (∀ k, Iff (G.eqv (G.pow x k) G.one) (Arithmetic.Dvd order k)))) :=
  let order := orderBy G isOne x factors m
  have result := stripFactors_exact (isReturnSet_pow laws x) (fun k => decides (G.pow x k))
    factors hm h (fun p hp red => cover p hp (red.elim (fun k hk => Exists.intro k hk.left)))
  And.intro result.left (And.intro result.right.left (And.intro
    ((result.right.right order).mpr (Arithmetic.dvd_refl order)) result.right.right))

/-- If every number in the list is prime, the computed number is the exact order if and only if the
list contains every prime `p` for which `m = p·k` with `x^k = 1`. -/
theorem orderBy_exact_iff (laws : G.Laws) {isOne : A → Bool}
    (decides : ∀ a, Iff (Eq (isOne a) Bool.true) (G.eqv a G.one)) (x : A) {factors : List Nat}
    (primes : ∀ p, List.Mem p factors → Arithmetic.IsPrime p) {m : Nat}
    (hm : Nat.lt Nat.zero m) (h : G.eqv (G.pow x m) G.one) :
    Iff (∀ k, Iff (G.eqv (G.pow x k) G.one) (Arithmetic.Dvd (orderBy G isOne x factors m) k))
      (∀ p, Arithmetic.IsPrime p →
        Exists (fun k : Nat => And (Eq m (p.mul k)) (G.eqv (G.pow x k) G.one)) →
        List.Mem p factors) :=
  stripFactors_exact_iff (isReturnSet_pow laws x) (fun k => decides (G.pow x k)) primes hm h

/-- The exact order is unique: two numbers whose multiples are the same exponents are equal. -/
theorem order_unique {P : Nat → Prop} {a b : Nat} (ha : ∀ k, Iff (P k) (Arithmetic.Dvd a k))
    (hb : ∀ k, Iff (P k) (Arithmetic.Dvd b k)) : Eq a b :=
  Arithmetic.dvd_antisymm ((ha b).mp ((hb b).mpr (Arithmetic.dvd_refl b)))
    ((hb a).mp ((ha a).mpr (Arithmetic.dvd_refl a)))

/-! ### Multiplication modulo `n` -/

/-- Two numbers leave the same remainder modulo `n`. -/
def Congruent (n a b : Nat) : Prop := Eq (Nat.mod a n) (Nat.mod b n)

/-- Multiplication modulo `n`, with every product reduced. -/
def residues (n : Nat) : MonoidOps Nat (Congruent n) where
  one := Nat.one
  mul := fun a b => Nat.mod (a.mul b) n

/-- Multiplication modulo `n` satisfies the monoid laws up to congruence. -/
theorem residues_laws (n : Nat) : (residues n).Laws where
  refl := fun _ => rfl
  symm := fun h => Eq.symm h
  trans := fun h g => Eq.trans h g
  mul_congr := fun {a b c d} h g => congrArg (fun t => Nat.mod t n)
    ((Nat.mul_mod a c n).trans ((Eq.map₂ (fun x y : Nat => Nat.mod (x.mul y) n) h g).trans
      (Nat.mul_mod b d n).symm))
  mul_assoc := fun a b c => congrArg (fun t => Nat.mod t n)
    ((Nat.mod_mul_mod (a.mul b) c n).trans ((congrArg (fun t => Nat.mod t n)
      (Nat.mul_assoc a b c)).trans (Nat.mul_mod_mod a (b.mul c) n).symm))
  one_mul := fun a => (Nat.mod_mod (Nat.one.mul a) n).trans
    (congrArg (fun t => Nat.mod t n) (Nat.one_mul a))
  mul_one := fun a => (Nat.mod_mod (a.mul Nat.one) n).trans
    (congrArg (fun t => Nat.mod t n) (Nat.mul_one a))

/-- Compare the remainder with the remainder of one. -/
def isOneModulo (n a : Nat) : Bool := Arithmetic.natEq (Nat.mod a n) (Nat.mod Nat.one n)

/-- The comparison decides congruence to one. -/
theorem isOneModulo_iff (n a : Nat) :
    Iff (Eq (isOneModulo n a) Bool.true) (Congruent n a (residues n).one) :=
  Arithmetic.natEq_cases (Nat.mod a n) (Nat.mod Nat.one n)
    (fun b => Iff (Eq b Bool.true) (Eq (Nat.mod a n) (Nat.mod Nat.one n)))
    (fun e => Iff.intro (fun _ => e) (fun _ => rfl))
    (fun ne => Iff.intro (fun h => Bool.noConfusion h) (fun h => False.elim (ne h)))

/-- A run of the computation: modulo `15`, stripping the factor `2` from the exponent `8` of the
element `2` returns `4`. -/
theorem orderBy_two_modulo_fifteen :
    Eq (orderBy (residues 15) (isOneModulo 15) 2 (List.cons 2 List.nil) 8) 4 := rfl

/-- A second run: modulo `13`, stripping the factors `2` and `3` from the exponent `12` of the
element `3` returns `3`. -/
theorem orderBy_three_modulo_thirteen :
    Eq (orderBy (residues 13) (isOneModulo 13) 3 (List.cons 2 (List.cons 3 List.nil)) 12) 3 := rfl

/-- The powers of `2` that leave the remainder `1` modulo `15` are those whose exponent is a
multiple of `4`. -/
theorem two_pow_modulo_fifteen (k : Nat) :
    Iff (Congruent 15 ((residues 15).pow 2 k) Nat.one) (Arithmetic.Dvd 4 k) :=
  have small : ∀ d : Nat, Nat.lt Nat.one d → Nat.lt d 2 → False := fun d h g =>
    Nat.lt_irrefl d (Nat.lt_of_lt_of_le g h)
  have prime : Arithmetic.IsPrime 2 := And.intro (Nat.le_refl 2) (fun d hd =>
    (Nat.eq_or_lt_of_le (Arithmetic.le_of_dvd_of_pos hd (Nat.succ_pos Nat.one))).elim Or.inr
      (fun l => Or.inl ((Nat.lt_or_ge Nat.one d).elim (fun g => False.elim (small d g l))
        (fun g => Nat.le_antisymm g (Arithmetic.pos_of_dvd_of_pos hd (Nat.succ_pos Nat.one))))))
  have result := orderBy_exact (residues_laws 15) (isOneModulo_iff 15) 2
    (List.cons 2 List.nil) (m := 8) (Nat.succ_pos _) rfl
    (fun _ hp hd => List.mem_cons.mpr (Or.inl ((Arithmetic.prime_dvd_prime_iff_eq hp prime).mp
      ((Arithmetic.prime_dvd_pow_iff hp 2 3).mp hd).left)))
  result.right.right.right k

end Omega.ExactOrder
