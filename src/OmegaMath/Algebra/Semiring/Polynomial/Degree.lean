/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Semiring.Hasse

/-!
Omega original.

The size of a polynomial given by a list of coefficients: one more than its degree, and zero for
the zero polynomial. A Boolean test for zero coefficients computes it by removing the zeros at the
end of the list. The product of two nonzero polynomials over a semiring without zero divisors has
the sum of the degrees as its degree.
-/

noncomputable section

@[expose] public section

namespace Omega

namespace CommSemiringOps

variable {A : Type u} {relation : A → A → Prop} (R : CommSemiringOps A relation)

/-- A Boolean test for zero, together with a map that replaces an element by an equal one. The map
may be the identity; it serves to keep the computed elements small. -/
structure ZeroTest where
  isZero : A → Bool
  reduce : A → A
  isZero_iff : ∀ x, Iff (Eq (isZero x) .true) (R.eqv x R.zero)
  reduce_eqv : ∀ x, R.eqv (reduce x) x

/-- A product is zero only if one of its factors is zero. -/
def NoZeroDivisors : Prop :=
  ∀ {x y : A}, R.eqv (R.mul x y) R.zero → Or (R.eqv x R.zero) (R.eqv y R.zero)

variable {R}

/-- A Boolean test for zero decides whether an element is zero. -/
theorem ZeroTest.zero_or_not (t : R.ZeroTest) (x : A) :
    Or (R.eqv x R.zero) (Not (R.eqv x R.zero)) :=
  Bool.rec (motive := fun b => Eq (t.isZero x) b → Or (R.eqv x R.zero) (Not (R.eqv x R.zero)))
    (fun h => Or.inr (fun z => Bool.ne_true_of_eq_false h ((t.isZero_iff x).mpr z)))
    (fun h => Or.inl ((t.isZero_iff x).mp h)) (t.isZero x) rfl

end CommSemiringOps

namespace CoeffList

variable {A : Type u} {relation : A → A → Prop} {R : CommSemiringOps A relation}

/-- The coefficient `a` put before a list of coefficients without a zero at the end, with the empty
list as the result if everything is zero. -/
def trimCons (t : R.ZeroTest) (a : A) (p : List A) : List A :=
  List.rec (motive := fun _ => List A)
    (Bool.rec (motive := fun _ => List A) (List.cons (t.reduce a) List.nil) List.nil (t.isZero a))
    (fun b q _ => List.cons (t.reduce a) (List.cons b q)) p

/-- The same polynomial without zeros at the end of the list. -/
def trim (t : R.ZeroTest) (p : List A) : List A :=
  List.rec (motive := fun _ => List A) List.nil (fun a _ rest => trimCons t a rest) p

/-- The number of coefficients up to the last nonzero one: zero for the zero polynomial and one
more than the degree for every other polynomial. -/
def size (t : R.ZeroTest) (p : List A) : Nat := List.length (trim t p)

/-- The coefficient of the highest degree, zero for the zero polynomial. -/
def lead (t : R.ZeroTest) (p : List A) : A := coeff R (trim t p) (Nat.pred (size t p))

section Trim

variable (law : R.Laws) (t : R.ZeroTest)

include law in
private theorem coeff_trimCons (a : A) (p : List A) (k : Nat) :
    R.eqv (coeff R (trimCons t a p) k) (coeff R (List.cons a p) k) :=
  have head (b : A) (q : List A) (k : Nat) :
      R.eqv (coeff R (List.cons (t.reduce b) q) k) (coeff R (List.cons b q) k) :=
    Nat.rec (motive := fun k =>
        R.eqv (coeff R (List.cons (t.reduce b) q) k) (coeff R (List.cons b q) k))
      (t.reduce_eqv b) (fun k _ => law.refl (coeff R q k)) k
  List.rec (motive := fun p => R.eqv (coeff R (trimCons t a p) k) (coeff R (List.cons a p) k))
    (Bool.rec (motive := fun b => Eq (t.isZero a) b →
        R.eqv (coeff R (Bool.rec (motive := fun _ => List A) (List.cons (t.reduce a) List.nil)
          List.nil b) k) (coeff R (List.cons a List.nil) k))
      (fun _ => head a List.nil k)
      (fun h => Nat.rec (motive := fun k => R.eqv R.zero (coeff R (List.cons a List.nil) k))
        (law.symm ((t.isZero_iff a).mp h)) (fun _ _ => law.refl R.zero) k) (t.isZero a) rfl)
    (fun b q _ => head a (List.cons b q) k) p

include law in
/-- Removing the zeros at the end of a list does not change the polynomial. -/
theorem same_trim (p : List A) : Same R (trim t p) p :=
  List.rec (motive := fun p => Same R (trim t p) p) (fun _ => law.refl R.zero)
    (fun a p ih k => law.trans (coeff_trimCons law t a (trim t p) k)
      (Nat.rec (motive := fun k =>
          R.eqv (coeff R (List.cons a (trim t p)) k) (coeff R (List.cons a p) k))
        (law.refl a) (fun k _ => ih k) k)) p

private theorem length_trimCons_le (a : A) (p : List A) :
    Nat.le (List.length (trimCons t a p)) (List.length p).succ :=
  List.rec (motive := fun p => Nat.le (List.length (trimCons t a p)) (List.length p).succ)
    (Bool.rec (motive := fun b => Nat.le (List.length (Bool.rec (motive := fun _ => List A)
        (List.cons (t.reduce a) List.nil) List.nil b)) Nat.zero.succ)
      (Nat.le_refl Nat.zero.succ) (Nat.zero_le Nat.zero.succ) (t.isZero a))
    (fun _ q _ => Nat.le_refl (List.length q).succ.succ) p

/-- If the coefficients of degree `n` and above are zero, the size is at most `n`. -/
theorem size_le {p : List A} {n : Nat} (h : ∀ k, Nat.le n k → R.eqv (coeff R p k) R.zero) :
    Nat.le (size t p) n :=
  List.rec (motive := fun p => ∀ n, (∀ k, Nat.le n k → R.eqv (coeff R p k) R.zero) →
      Nat.le (size t p) n)
    (fun n _ => Nat.zero_le n)
    (fun a p ih n => Nat.rec
      (motive := fun n => (∀ k, Nat.le n k → R.eqv (coeff R (List.cons a p) k) R.zero) →
        Nat.le (size t (List.cons a p)) n)
      (fun h =>
        have rest : Nat.le (List.length (trim t p)) Nat.zero :=
          ih Nat.zero (fun k _ => h k.succ (Nat.zero_le k.succ))
        have test : Eq (t.isZero a) .true :=
          (t.isZero_iff a).mpr (h Nat.zero (Nat.le_refl Nat.zero))
        List.rec (motive := fun q => Nat.le (List.length q) Nat.zero →
            Nat.le (List.length (trimCons t a q)) Nat.zero)
          (fun _ => Eq.subst (motive := fun b => Nat.le (List.length (Bool.rec
              (motive := fun _ => List A) (List.cons (t.reduce a) List.nil) List.nil b)) Nat.zero)
            test.symm (Nat.le_refl Nat.zero))
          (fun _ q _ h => False.elim (Nat.not_succ_le_zero (List.length q) h)) (trim t p) rest)
      (fun n _ h => Nat.le_trans (length_trimCons_le t a (trim t p))
        (Nat.succ_le_succ (ih n (fun k hk => h k.succ (Nat.succ_le_succ hk))))) n) p n h

include law in
/-- The coefficients from the size on are zero. -/
theorem coeff_eq_zero_of_size_le {p : List A} {k : Nat} (h : Nat.le (size t p) k) :
    R.eqv (coeff R p k) R.zero :=
  law.symm_trans (same_trim law t p k) (coeff_eq_zero_of_length_le law (trim t p) k h)

include law in
/-- The size is at most `n` exactly when all coefficients of degree `n` and above are zero. -/
theorem size_le_iff {p : List A} {n : Nat} :
    Iff (Nat.le (size t p) n) (∀ k, Nat.le n k → R.eqv (coeff R p k) R.zero) :=
  Iff.intro (fun h _ hk => coeff_eq_zero_of_size_le law t (Nat.le_trans h hk)) (size_le t)

include law in
/-- The size is at most the length of the list. -/
theorem size_le_length (p : List A) : Nat.le (size t p) (List.length p) :=
  size_le t (coeff_eq_zero_of_length_le law p)

include law in
/-- The size depends only on the polynomial. -/
theorem size_congr {p q : List A} (h : Same R p q) : Eq (size t p) (size t q) :=
  have half {p q : List A} (h : Same R p q) : Nat.le (size t p) (size t q) :=
    size_le t (fun k hk => law.trans (h k) (coeff_eq_zero_of_size_le law t hk))
  Nat.le_antisymm (half h) (half (fun k => law.symm (h k)))

include law in
/-- A polynomial has size zero exactly when it is zero. -/
theorem size_eq_zero_iff {p : List A} : Iff (Eq (size t p) Nat.zero) (Same R p List.nil) :=
  Iff.intro
    (fun h k => coeff_eq_zero_of_size_le law t
      (Eq.subst (motive := fun n => Nat.le n k) h.symm (Nat.zero_le k)))
    (fun h => size_congr law t h)

include law in
/-- Every polynomial is either zero or has a positive size. -/
theorem zero_or_size_pos (p : List A) :
    Or (Same R p List.nil) (Nat.lt Nat.zero (size t p)) :=
  Nat.rec (motive := fun n => Eq (size t p) n → Or (Same R p List.nil) (Nat.lt Nat.zero n))
    (fun h => Or.inl ((size_eq_zero_iff law t).mp h))
    (fun n _ _ => Or.inr (Nat.succ_le_succ (Nat.zero_le n))) (size t p) rfl

include law in
/-- A nonzero polynomial has a positive size. -/
theorem size_pos {p : List A} (h : Not (Same R p List.nil)) : Nat.lt Nat.zero (size t p) :=
  (zero_or_size_pos law t p).elim (fun z => False.elim (h z)) (fun h => h)

include law in
/-- A polynomial of positive size is nonzero. -/
theorem ne_zero_of_size_pos {p : List A} (h : Nat.lt Nat.zero (size t p)) :
    Not (Same R p List.nil) := fun z =>
  Nat.lt_irrefl Nat.zero (Eq.subst (motive := Nat.lt Nat.zero) ((size_eq_zero_iff law t).mpr z) h)

include law in
/-- The highest coefficient is the coefficient whose degree is one less than the size. -/
theorem lead_eqv (p : List A) : R.eqv (lead t p) (coeff R p (Nat.pred (size t p))) :=
  same_trim law t p (Nat.pred (size t p))

include law in
/-- A coefficient that is not zero and has only zeros above it determines the size. -/
theorem size_eq_succ {p : List A} {n : Nat} (h : Not (R.eqv (coeff R p n) R.zero))
    (g : ∀ k, Nat.lt n k → R.eqv (coeff R p k) R.zero) : Eq (size t p) n.succ :=
  Nat.le_antisymm (size_le t g)
    ((Nat.le_total (size t p) n).elim
      (fun le => False.elim (h (coeff_eq_zero_of_size_le law t le)))
      (fun le => Nat.le.rec (motive := fun m _ => Eq (size t p) m → Nat.le n.succ m)
        (fun e => False.elim (h (coeff_eq_zero_of_size_le law t
          (Eq.subst (motive := fun m => Nat.le m n) e.symm (Nat.le_refl n)))))
        (fun hm _ _ => Nat.succ_le_succ hm) le rfl))

include law in
/-- The highest coefficient of a polynomial of size `n + 1` is its coefficient of degree `n`, and it
is not zero. -/
theorem coeff_ne_zero_of_size {p : List A} {n : Nat} (h : Eq (size t p) n.succ) :
    Not (R.eqv (coeff R p n) R.zero) := fun z =>
  have below : Nat.le (size t p) n := size_le t (fun _ hk =>
    Nat.le.rec (n := n) (motive := fun k _ => R.eqv (coeff R p k) R.zero) z
      (fun hm _ => coeff_eq_zero_of_size_le law t
        (Eq.subst (motive := fun m => Nat.le m _) h.symm (Nat.succ_le_succ hm))) hk)
  Nat.lt_irrefl n (Eq.subst (motive := fun m => Nat.le m n) h below)

include law in
/-- The size of a nonzero polynomial is one more than its degree. -/
theorem size_eq_succ_pred {p : List A} (h : Not (Same R p List.nil)) :
    Eq (size t p) (Nat.pred (size t p)).succ :=
  Nat.le.rec (n := Nat.zero.succ) (motive := fun m _ => Eq m (Nat.pred m).succ) rfl
    (fun _ _ => rfl) (size_pos law t h)

include law in
/-- The highest coefficient of a nonzero polynomial is not zero. -/
theorem lead_ne_zero {p : List A} (h : Not (Same R p List.nil)) :
    Not (R.eqv (lead t p) R.zero) := fun z =>
  coeff_ne_zero_of_size law t (size_eq_succ_pred law t h) (law.symm_trans (lead_eqv law t p) z)

include law in
/-- The highest coefficient depends only on the polynomial. -/
theorem lead_congr {p q : List A} (h : Same R p q) : R.eqv (lead t p) (lead t q) :=
  law.trans (lead_eqv law t p)
    (law.trans_symm (h (Nat.pred (size t p)))
      (law.trans (lead_eqv law t q)
        (law.of_eq (congrArg (fun n => coeff R q (Nat.pred n)) (size_congr law t h).symm))))

end Trim

section Products

variable (law : R.Laws)
include law

/-- Let the coefficients of `p` above degree `m` and of `q` above degree `n` be zero. Then the
coefficient of degree `m + n` of the product is the product of the coefficients of degree `m` and
`n`. -/
theorem coeff_mul_top {p q : List A} {m n : Nat}
    (hp : ∀ k, Nat.lt m k → R.eqv (coeff R p k) R.zero)
    (hq : ∀ k, Nat.lt n k → R.eqv (coeff R q k) R.zero) :
    R.eqv (coeff R (mul R p q) (m.add n)) (R.mul (coeff R p m) (coeff R q n)) :=
  let split (a : A) (p : List A) (k : Nat) :
      R.eqv (coeff R (mul R (List.cons a p) q) k)
        (R.add (R.mul a (coeff R q k)) (coeff R (List.cons R.zero (mul R p q)) k)) :=
    law.trans (coeff_add law (smul R a q) (List.cons R.zero (mul R p q)) k)
      (law.add_right (coeff_smul law a q k) (coeff R (List.cons R.zero (mul R p q)) k))
  List.rec (motive := fun p => ∀ m, (∀ k, Nat.lt m k → R.eqv (coeff R p k) R.zero) →
      R.eqv (coeff R (mul R p q) (m.add n)) (R.mul (coeff R p m) (coeff R q n)))
    (fun _ _ => law.symm (law.zero_mul (coeff R q n)))
    (fun a p ih m => Nat.rec
      (motive := fun m => (∀ k, Nat.lt m k → R.eqv (coeff R (List.cons a p) k) R.zero) →
        R.eqv (coeff R (mul R (List.cons a p) q) (m.add n))
          (R.mul (coeff R (List.cons a p) m) (coeff R q n)))
      (fun h =>
        have vanish (k : Nat) : R.eqv (coeff R (List.cons R.zero (mul R p q)) k) R.zero :=
          Nat.rec (motive := fun k =>
              R.eqv (coeff R (List.cons R.zero (mul R p q)) k) R.zero)
            (law.refl R.zero)
            (fun k _ => (polyLaws law).trans
              ((polyLaws law).mul_right (a := p) (b := List.nil)
                (fun i => h i.succ (Nat.succ_le_succ (Nat.zero_le i))) q)
              ((polyLaws law).refl List.nil) k) k
        Eq.subst (motive := fun i => R.eqv (coeff R (mul R (List.cons a p) q) i)
            (R.mul a (coeff R q n))) (Nat.zero_add n).symm
          (law.trans (split a p n) (law.add_of_right_zero _ (vanish n))))
      (fun m _ h =>
        Eq.subst (motive := fun i => R.eqv (coeff R (mul R (List.cons a p) q) i)
            (R.mul (coeff R p m) (coeff R q n))) (Nat.succ_add m n).symm
          (law.trans (split a p (m.add n).succ)
            (law.trans (law.add_of_left_zero
              (law.mul_of_right_zero a
                (hq (m.add n).succ (Nat.succ_le_succ (Nat.le_add_left n m)))) _)
              (ih m (fun k hk => h k.succ (Nat.succ_le_succ hk)))))) m) p m hp

/-- Let the coefficients of `p` above degree `m` and of `q` above degree `n` be zero. Then the
coefficients of the product above degree `m + n` are zero. -/
theorem coeff_mul_eq_zero {p q : List A} {m n : Nat}
    (hp : ∀ k, Nat.lt m k → R.eqv (coeff R p k) R.zero)
    (hq : ∀ k, Nat.lt n k → R.eqv (coeff R q k) R.zero) {k : Nat} (hk : Nat.lt (m.add n) k) :
    R.eqv (coeff R (mul R p q) k) R.zero :=
  (Nat.le.dest hk).elim (fun j e =>
    have place : Eq ((m.succ.add j).add n) k :=
      (Nat.add_right_comm m.succ j n).trans
        ((congrArg (fun i => Nat.add i j) (Nat.succ_add m n)).trans e)
    have above : Nat.lt m (m.succ.add j) := Nat.le_add_right m.succ j
    Eq.subst (motive := fun i => R.eqv (coeff R (mul R p q) i) R.zero) place
      (law.trans (coeff_mul_top law
          (fun i hi => hp i (Nat.le_trans (Nat.le.step above) hi)) hq)
        (law.mul_of_left_zero (hp _ above) _)))

/-- A monic polynomial over a commutative semiring can be cancelled: if its product with another
polynomial is zero, then the other polynomial is zero. -/
theorem eq_zero_of_monic_mul {p q : List A} {n : Nat}
    (monic : R.eqv (coeff R p n) R.one) (above : ∀ k, Nat.lt n k → R.eqv (coeff R p k) R.zero)
    (h : ∀ k, R.eqv (coeff R (mul R p q) k) R.zero) (k : Nat) : R.eqv (coeff R q k) R.zero :=
  have lower : ∀ m : Nat, (∀ k, Nat.le m k → R.eqv (coeff R q k) R.zero) →
      ∀ k, R.eqv (coeff R q k) R.zero := fun m =>
    Nat.rec (motive := fun m => (∀ k, Nat.le m k → R.eqv (coeff R q k) R.zero) →
        ∀ k, R.eqv (coeff R q k) R.zero) (fun h k => h k (Nat.zero_le k))
      (fun m ih zero => ih (fun k hk =>
        have top : R.eqv (coeff R q m) R.zero :=
          law.symm_trans (law.trans (law.symm (law.symm (coeff_mul_top law above zero)))
            (law.trans (law.mul_right monic _) (law.one_mul _))) (h (n.add m))
        (Nat.lt_trichotomy m k).elim (fun l => zero k l)
          (fun c => c.elim (fun e => Eq.subst (motive := fun t => R.eqv (coeff R q t) R.zero) e top)
            (fun l => False.elim (Nat.lt_irrefl k (Nat.le_trans l hk)))))) m
  lower q.length (coeff_eq_zero_of_length_le law q) k

/-- Over a semiring without zero divisors, the sizes of two nonzero polynomials add up to one more
than the size of their product: the degree of the product is the sum of the degrees. -/
theorem size_mul (t : R.ZeroTest) (domain : R.NoZeroDivisors) {p q : List A} {m n : Nat}
    (hp : Eq (size t p) m.succ) (hq : Eq (size t q) n.succ) :
    Eq (size t (mul R p q)) (m.add n).succ :=
  have above {p : List A} {m : Nat} (h : Eq (size t p) m.succ) (k : Nat) (hk : Nat.lt m k) :
      R.eqv (coeff R p k) R.zero :=
    coeff_eq_zero_of_size_le law t (Eq.subst (motive := fun i => Nat.le i k) h.symm hk)
  size_eq_succ law t
    (fun z => (domain (law.symm_trans (coeff_mul_top law (above hp) (above hq)) z)).elim
      (coeff_ne_zero_of_size law t hp) (coeff_ne_zero_of_size law t hq))
    (fun _ hk => coeff_mul_eq_zero law (above hp) (above hq) hk)

end Products

end CoeffList

end Omega
