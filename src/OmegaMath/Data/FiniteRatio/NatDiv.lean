/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Data.Int.Basic
public import OmegaMath.Arithmetic.Euclidean.Division
public import OmegaMath.Data.FiniteRatio.MinMax

/-!
Omega original.

Quotients of natural numbers as exact finite ratios, compared, added, multiplied and raised to
powers through natural-number arithmetic.
-/

noncomputable section

@[expose] public section

namespace Omega.FiniteRatio

/-- The quotient `m / n` of two natural numbers. A zero denominator is read as one. -/
def natDiv (m n : Nat) : FiniteRatio := ⟨Int.ofNat m, n.pred⟩

/-- The natural power of a ratio. -/
def pow (x : FiniteRatio) (k : Nat) : FiniteRatio :=
  Nat.rec (motive := fun _ => FiniteRatio) one (fun _ y => y.mul x) k

/-! ### Comparison -/

private theorem succ_pred {n : Nat} (h : Nat.lt Nat.zero n) : Eq n.pred.succ n :=
  Nat.succ_pred_eq_of_ne_zero (fun e =>
    Arithmetic.lt_irrefl Nat.zero (Eq.subst (motive := Nat.lt Nat.zero) e h))

private theorem int_le_iff {a b : Nat} : Iff ((Int.ofNat a).le (Int.ofNat b)) (Nat.le a b) :=
  Iff.intro
    (fun h => (Int.le.dest h).elim (fun _ e => Nat.le.intro (Int.ofNat_inj.mp e)))
    (fun h => (Nat.le.dest h).elim (fun n e => Int.le.intro n (congrArg Int.ofNat e)))

/-- Two quotients of natural numbers compare by cross multiplication. -/
theorem natDiv_le_iff {m n m' n' : Nat} (hn : Nat.lt Nat.zero n) (hn' : Nat.lt Nat.zero n') :
    Iff (Le (natDiv m n) (natDiv m' n')) (Nat.le (m.mul n') (m'.mul n)) :=
  Eq.subst (motive := fun d => Iff (Le (natDiv m n) (natDiv m' n')) (Nat.le (m.mul d) (m'.mul n)))
    (succ_pred hn')
    (Eq.subst (motive := fun d => Iff (Le (natDiv m n) (natDiv m' n'))
      (Nat.le (m.mul n'.pred.succ) (m'.mul d))) (succ_pred hn) int_le_iff)

/-- Two quotients of natural numbers have equal values exactly when their cross products agree. -/
theorem natDiv_equivalent_iff {m n m' n' : Nat} (hn : Nat.lt Nat.zero n)
    (hn' : Nat.lt Nat.zero n') :
    Iff (Equivalent (natDiv m n) (natDiv m' n')) (Eq (m.mul n') (m'.mul n)) :=
  Iff.intro
    (fun h => Nat.le_antisymm ((natDiv_le_iff hn hn').mp (le_of_equivalent h))
      ((natDiv_le_iff hn' hn).mp (ge_of_equivalent h)))
    (fun h => le_antisymm ((natDiv_le_iff hn hn').mpr (Nat.le_of_eq h))
      ((natDiv_le_iff hn' hn).mpr (Nat.le_of_eq h.symm)))

/-- The strict order of two quotients of natural numbers is the strict order of their cross
products. -/
theorem natDiv_lt_iff {m n m' n' : Nat} (hn : Nat.lt Nat.zero n) (hn' : Nat.lt Nat.zero n') :
    Iff (Lt (natDiv m n) (natDiv m' n')) (Nat.lt (m.mul n') (m'.mul n)) :=
  Iff.intro
    (fun h => Nat.lt_of_not_ge (fun g => lt_iff_not_le.mp h ((natDiv_le_iff hn' hn).mpr g)))
    (fun h => lt_iff_not_le.mpr (fun g => Nat.not_le_of_lt h ((natDiv_le_iff hn' hn).mp g)))

/-- A quotient of natural numbers is nonnegative. -/
theorem natDiv_nonneg (m n : Nat) : Le zero (natDiv m n) :=
  zero_le_iff_num_nonneg.mpr (Int.NonNeg.mk m)

/-- A quotient of natural numbers with a positive numerator is positive. -/
theorem natDiv_pos {m : Nat} (hm : Nat.lt Nat.zero m) (n : Nat) : Lt zero (natDiv m n) :=
  And.intro (natDiv_nonneg m n) (fun e =>
    Arithmetic.ne_of_lt hm (Int.ofNat_inj.mp
      (equivalent_zero_iff_num_eq_zero.mp (equivalent_symm e))).symm)

/-! ### Arithmetic -/

private theorem natDiv_eq {m n : Nat} (hn : Nat.lt Nat.zero n) {x : FiniteRatio} {a d : Nat}
    (hx : Eq x ⟨Int.ofNat a, d⟩) (h : Eq (a.mul n) (m.mul d.succ)) : Equivalent x (natDiv m n) :=
  Eq.subst (motive := fun x => Equivalent x (natDiv m n)) hx.symm
    ((natDiv_equivalent_iff (Nat.succ_le_succ (Nat.zero_le d)) hn).mpr h)

private theorem succ_mulDenPred {n n' : Nat} (hn : Nat.lt Nat.zero n)
    (hn' : Nat.lt Nat.zero n') :
    Eq (IntRatio.mulDenPred n.pred n'.pred).succ (n.mul n') :=
  (IntRatio.nat_denominator_mul n.pred n'.pred).symm.trans
    (Eq.map₂ Nat.mul (succ_pred hn) (succ_pred hn'))

/-- Quotients of natural numbers multiply numerator by numerator and denominator by
denominator. -/
theorem natDiv_mul (m : Nat) {n : Nat} (m' : Nat) {n' : Nat} (hn : Nat.lt Nat.zero n)
    (hn' : Nat.lt Nat.zero n') :
    Equivalent ((natDiv m n).mul (natDiv m' n')) (natDiv (m.mul m') (n.mul n')) :=
  natDiv_eq (Arithmetic.mul_pos hn hn') rfl
    (congrArg (m.mul m').mul (succ_mulDenPred hn hn').symm)

/-- The sum of two quotients of natural numbers over the product of the denominators. -/
theorem natDiv_add (m : Nat) {n : Nat} (m' : Nat) {n' : Nat} (hn : Nat.lt Nat.zero n)
    (hn' : Nat.lt Nat.zero n') :
    Equivalent ((natDiv m n).add (natDiv m' n'))
      (natDiv ((m.mul n').add (m'.mul n)) (n.mul n')) :=
  natDiv_eq (a := (m.mul n'.pred.succ).add (m'.mul n.pred.succ)) (Arithmetic.mul_pos hn hn') rfl
    (Eq.map₂ Nat.mul (Eq.map₂ Nat.add (congrArg m.mul (succ_pred hn'))
      (congrArg m'.mul (succ_pred hn))) (succ_mulDenPred hn hn').symm)

/-- If `m n' = m' n + w`, then `m / n - m' / n' = w / (n n')`. -/
theorem natDiv_sub {m n m' n' w : Nat} (hn : Nat.lt Nat.zero n) (hn' : Nat.lt Nat.zero n')
    (h : Eq ((m'.mul n).add w) (m.mul n')) :
    Equivalent ((natDiv m n).sub (natDiv m' n')) (natDiv w (n.mul n')) :=
  let R := rationalRingLaws
  let N := n.mul n'
  have hN : Nat.lt Nat.zero N := Arithmetic.mul_pos hn hn'
  have split : Equivalent (natDiv m n) ((natDiv m' n').add (natDiv w N)) :=
    equivalent_symm (equivalent_trans (natDiv_add m' w hn' hN)
      ((natDiv_equivalent_iff (Arithmetic.mul_pos hn' hN) hn).mpr
        (have num : Eq ((m'.mul N).add (w.mul n')) ((m.mul n').mul n') :=
          (congrArg (fun x : Nat => x.add (w.mul n')) (Nat.mul_assoc m' n n').symm).trans
            ((Nat.add_mul (m'.mul n) w n').symm.trans (congrArg (fun x : Nat => x.mul n') h))
        (congrArg (fun x : Nat => x.mul n) num).trans
          ((Nat.mul_assoc (m.mul n') n' n).trans
            ((Nat.mul_assoc m n' (n'.mul n)).trans
              (congrArg (fun x : Nat => m.mul (n'.mul x)) (Nat.mul_comm n' n)))))))
  R.trans (R.sub_congr split (R.refl _)) (add_sub_cancel_left (natDiv m' n') (natDiv w N))

/-- The reciprocal of `m / n` is `n / m` for positive `m` and `n`. -/
theorem natDiv_inv {m n : Nat} (hm : Nat.lt Nat.zero m) (hn : Nat.lt Nat.zero n) :
    Equivalent (natDiv m n).inv (natDiv n m) :=
  equivalent_symm (equivalent_inv_of_mul_eq_one (equivalent_trans (natDiv_mul m n hn hm)
    ((natDiv_equivalent_iff (n' := Nat.one) (Arithmetic.mul_pos hn hm) Nat.zero_lt_one).mpr
      ((Nat.mul_one (m.mul n)).trans ((Nat.mul_comm m n).trans (Nat.one_mul (n.mul m)).symm)))))

/-! ### Powers -/

/-- A power depends only on the value of its base. -/
theorem pow_congr {x y : FiniteRatio} (h : Equivalent x y) (k : Nat) :
    Equivalent (x.pow k) (y.pow k) :=
  Nat.rec (motive := fun k => Equivalent (x.pow k) (y.pow k)) (equivalent_refl one)
    (fun _ ih => mul_congr ih h) k

/-- The power of a quotient of natural numbers is the quotient of the powers. -/
theorem natDiv_pow (m : Nat) {n : Nat} (hn : Nat.lt Nat.zero n) (k : Nat) :
    And (Nat.lt Nat.zero (n.pow k))
      (Equivalent ((natDiv m n).pow k) (natDiv (m.pow k) (n.pow k))) :=
  Nat.rec (motive := fun k => And (Nat.lt Nat.zero (n.pow k))
      (Equivalent ((natDiv m n).pow k) (natDiv (m.pow k) (n.pow k))))
    (And.intro Nat.zero_lt_one (equivalent_refl one))
    (fun k ih => And.intro (Arithmetic.mul_pos ih.left hn)
      (equivalent_trans (mul_congr ih.right (equivalent_refl _))
        (natDiv_mul (m.pow k) m ih.left hn)))
    k

/-- A term `(m/n) (u/v)^k` of a geometric sequence is the quotient of `m u^k` by `n v^k`. -/
theorem natDiv_mul_pow (m : Nat) {n : Nat} (u : Nat) {v : Nat} (k : Nat) (hn : Nat.lt Nat.zero n)
    (hv : Nat.lt Nat.zero v) : Equivalent ((natDiv m n).mul ((natDiv u v).pow k))
      (natDiv (m.mul (u.pow k)) (n.mul (v.pow k))) :=
  have e := natDiv_pow u hv k
  equivalent_trans (mul_congr (equivalent_refl _) e.right) (natDiv_mul m (u.pow k) hn e.left)

end Omega.FiniteRatio
