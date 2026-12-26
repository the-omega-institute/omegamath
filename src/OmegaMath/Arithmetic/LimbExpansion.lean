/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import OmegaMath.Data.Ratio

public import OmegaMath.Arithmetic.Euclidean.Division
public import OmegaMath.Algebra.BigOperators.Range

/-!
Omega original.

Expansion of a natural number in a base of at least two by repeated division with remainder:
the number of digits, their size, the sum that recovers the number, and uniqueness.
Digit lists start with the lowest digit.
-/

noncomputable section

@[expose] public section

namespace Omega.Arithmetic

open Omega

/-! ## Division with remainder -/

/-- Two representations with remainders below the divisor have the same quotient. -/
theorem divMod_quotient_unique {d q r q' r' : Nat}
    (h : Eq ((d.mul q).add r) ((d.mul q').add r'))
    (hr : Nat.lt r d) (hr' : Nat.lt r' d) : Eq q q' :=
  have products : Eq (d.mul q) (d.mul q') := Nat.add_right_cancel (h.trans
    (congrArg (Nat.add (d.mul q')) (divMod_remainder_unique h hr hr').symm))
  have hd : Nat.lt Nat.zero d := lt_of_le_of_lt (Nat.zero_le r) hr
  (le_or_lt q q').elim
    (fun l => (le_or_lt q' q).elim (fun g => Nat.le_antisymm l g)
      (fun g => False.elim (ne_of_lt (Nat.mul_lt_mul_of_pos_left g hd) products)))
    (fun g => False.elim (ne_of_lt (Nat.mul_lt_mul_of_pos_left g hd) products.symm))

private theorem pos_of_two_le {B : Nat} (hB : Nat.le Nat.one.succ B) : Nat.lt Nat.zero B :=
  Nat.le_trans (Nat.succ_le_succ (Nat.zero_le Nat.one)) hB

private theorem quotient_lt {B q : Nat} (hB : Nat.le Nat.one.succ B) (hq : Nat.lt Nat.zero q) :
    Nat.lt (divMod q B).quotient q :=
  let s := divMod q B
  have division := (divMod_spec q B (pos_of_two_le hB)).left
  have twice : Nat.le ((Nat.one.mul s.quotient).add s.quotient) (B.mul s.quotient) :=
    Eq.subst (motive := fun t => Nat.le t (B.mul s.quotient)) (Nat.succ_mul Nat.one s.quotient)
      (mul_le_mul_right hB s.quotient)
  have bounded : Nat.le (B.mul s.quotient) q :=
    Eq.subst (motive := Nat.le (B.mul s.quotient)) division.symm (Nat.le_add_right _ s.remainder)
  natEq_cases s.quotient Nat.zero (fun _ => Nat.lt s.quotient q)
    (fun hz => Eq.subst (motive := fun t => Nat.lt t q) hz.symm hq)
    (fun hn =>
      have grow : Nat.lt s.quotient (s.quotient.add s.quotient) :=
        add_lt_add_left (pos_of_ne_zero hn) s.quotient
      have same := congrArg (fun t : Nat => t.add s.quotient) (Nat.one_mul s.quotient)
      lt_of_lt_of_le grow (Eq.subst (motive := fun t => Nat.le t q) same
        (Nat.le_trans twice bounded)))

/-! ## Quotients, digits and the number of digits -/

/-- The number left after dividing `N` by `B` with remainder `i` times. -/
def limbQuotient (B N i : Nat) : Nat := Nat.rec N (fun _ q => (divMod q B).quotient) i

/-- The digit at position `i`: the remainder of the `i`-th quotient modulo the base. -/
def limbDigit (B N i : Nat) : Nat := (divMod (limbQuotient B N i) B).remainder

/-- Count divisions until the quotient is zero, performing at most `fuel` of them. -/
def limbCountAux (B fuel : Nat) : Nat → Nat :=
  Nat.rec (fun _ => Nat.zero) (fun _ count q =>
    Bool.rec (count (divMod q B).quotient).succ Nat.zero (natEq q Nat.zero)) fuel

/-- The number of divisions by `B` that take `N` to zero. -/
def limbCount (B N : Nat) : Nat := limbCountAux B N N

/-- The sum of the lowest `k` digits weighted by powers of the base. -/
def limbPartialSum (B N k : Nat) : Nat :=
  sumRange Nat.zero Nat.add (fun i => (limbDigit B N i).mul (Nat.pow B i)) k

private theorem limbQuotient_shift (B N i : Nat) :
    Eq (limbQuotient B N i.succ) (limbQuotient B (divMod N B).quotient i) :=
  Nat.rec (motive := fun i =>
      Eq (limbQuotient B N i.succ) (limbQuotient B (divMod N B).quotient i))
    rfl (fun _ ih => congrArg (fun q => (divMod q B).quotient) ih) i

private theorem limbQuotient_zero (B i : Nat) : Eq (limbQuotient B Nat.zero i) Nat.zero :=
  Nat.rec (motive := fun i => Eq (limbQuotient B Nat.zero i) Nat.zero)
    rfl (fun _ ih => congrArg (fun q => (divMod q B).quotient) ih) i

private theorem limbCountAux_spec {B : Nat} (hB : Nat.le Nat.one.succ B) (fuel : Nat) :
    ∀ q, Nat.le q fuel → ∀ i,
      Iff (Nat.lt Nat.zero (limbQuotient B q i)) (Nat.lt i (limbCountAux B fuel q)) :=
  have atZero (i : Nat) :
      Iff (Nat.lt Nat.zero (limbQuotient B Nat.zero i)) (Nat.lt i Nat.zero) :=
    Iff.intro (fun h => False.elim (ne_of_lt h (limbQuotient_zero B i).symm))
      (fun h => False.elim (Nat.not_succ_le_zero i h))
  Nat.rec (motive := fun fuel => ∀ q, Nat.le q fuel → ∀ i,
      Iff (Nat.lt Nat.zero (limbQuotient B q i)) (Nat.lt i (limbCountAux B fuel q)))
    (fun q hq i => Eq.subst (motive := fun q =>
        Iff (Nat.lt Nat.zero (limbQuotient B q i)) (Nat.lt i Nat.zero))
      (Nat.le_antisymm (Nat.zero_le q) hq) (atZero i))
    (fun fuel ih q hq i => natEq_cases q Nat.zero
      (fun t => Iff (Nat.lt Nat.zero (limbQuotient B q i))
        (Nat.lt i (Bool.rec (motive := fun _ => Nat)
          (limbCountAux B fuel (divMod q B).quotient).succ Nat.zero t)))
      (fun hz => Eq.subst (motive := fun q =>
        Iff (Nat.lt Nat.zero (limbQuotient B q i)) (Nat.lt i Nat.zero)) hz.symm (atZero i))
      (fun hn =>
        have hpos := pos_of_ne_zero hn
        have next := ih (divMod q B).quotient
          (Nat.le_of_succ_le_succ (Nat.le_trans (quotient_lt hB hpos) hq))
        Nat.rec (motive := fun i => Iff (Nat.lt Nat.zero (limbQuotient B q i))
            (Nat.lt i (limbCountAux B fuel (divMod q B).quotient).succ))
          (Iff.intro (fun _ => Nat.succ_le_succ (Nat.zero_le _)) (fun _ => hpos))
          (fun i _ => Iff.intro
            (fun h => Nat.succ_le_succ ((next i).mp
              (Eq.subst (motive := Nat.lt Nat.zero) (limbQuotient_shift B q i) h)))
            (fun h => Eq.subst (motive := Nat.lt Nat.zero) (limbQuotient_shift B q i).symm
              ((next i).mpr (Nat.le_of_succ_le_succ h)))) i)) fuel

/-- For a base of at least two, a quotient is positive exactly before the counted end. -/
theorem limbQuotient_pos_iff_lt_count {B : Nat} (hB : Nat.le Nat.one.succ B) (N i : Nat) :
    Iff (Nat.lt Nat.zero (limbQuotient B N i)) (Nat.lt i (limbCount B N)) :=
  limbCountAux_spec hB N N (Nat.le_refl N) i

/-- After `k` divisions the number is the last quotient times the `k`-th power of the base
plus the weighted sum of the lowest `k` digits, and that sum is below the power. -/
theorem limb_partial_reconstruct {B : Nat} (hB : Nat.lt Nat.zero B) (N k : Nat) :
    And (Eq N (((Nat.pow B k).mul (limbQuotient B N k)).add (limbPartialSum B N k)))
      (Nat.lt (limbPartialSum B N k) (Nat.pow B k)) :=
  Nat.rec (motive := fun k =>
      And (Eq N (((Nat.pow B k).mul (limbQuotient B N k)).add (limbPartialSum B N k)))
        (Nat.lt (limbPartialSum B N k) (Nat.pow B k)))
    (And.intro
      ((Nat.one_mul N).symm.trans (congrArg (fun t : Nat => t.mul N) (Nat.pow_zero B).symm))
      (Eq.subst (motive := Nat.lt Nat.zero) (Nat.pow_zero B).symm (Nat.le_refl Nat.one)))
    (fun k ih =>
      let W := Nat.pow B k
      let q := limbQuotient B N k
      let S := limbPartialSum B N k
      let d := divMod q B
      have division := divMod_spec q B hB
      have power : Eq (Nat.pow B k.succ) (W.mul B) := Nat.pow_succ (n := B) (m := k)
      have leading : Eq (W.mul q)
          (((W.mul B).mul d.quotient).add (d.remainder.mul W)) :=
        (congrArg W.mul division.left).trans
          ((Nat.mul_add W (B.mul d.quotient) d.remainder).trans
            (Eq.map₂ Nat.add (Nat.mul_assoc W B d.quotient).symm (Nat.mul_comm W d.remainder)))
      have total : Eq N (((W.mul B).mul d.quotient).add (S.add (d.remainder.mul W))) :=
        ih.left.trans ((congrArg (fun t : Nat => t.add S) leading).trans
          ((Nat.add_assoc _ (d.remainder.mul W) S).trans
            (congrArg (Nat.add ((W.mul B).mul d.quotient)) (Nat.add_comm _ S))))
      have below : Nat.lt (S.add (d.remainder.mul W)) (W.mul B) :=
        have first : Nat.lt (S.add (d.remainder.mul W)) (W.add (d.remainder.mul W)) :=
          add_lt_add_right ih.right (d.remainder.mul W)
        have block : Eq (W.add (d.remainder.mul W)) (d.remainder.succ.mul W) :=
          (Nat.add_comm W _).trans (Nat.succ_mul d.remainder W).symm
        have cap : Nat.le (d.remainder.succ.mul W) (W.mul B) :=
          Eq.subst (motive := Nat.le (d.remainder.succ.mul W)) (Nat.mul_comm B W)
            (mul_le_mul_right division.right W)
        lt_of_lt_of_le first (Eq.subst (motive := fun t => Nat.le t (W.mul B)) block.symm cap)
      And.intro
        (total.trans (congrArg
          (fun t : Nat => (t.mul d.quotient).add (S.add (d.remainder.mul W))) power.symm))
        (Eq.subst (motive := Nat.lt (S.add (d.remainder.mul W))) power.symm below)) k

/-- The quotient after `i` divisions by a positive base is the quotient of `N` by the
`i`-th power of the base. -/
theorem limbQuotient_eq_quotient_pow {B : Nat} (hB : Nat.lt Nat.zero B) (N i : Nat) :
    Eq (limbQuotient B N i) (divMod N (Nat.pow B i)).quotient :=
  have spec := limb_partial_reconstruct hB N i
  have division := divMod_spec N (Nat.pow B i) (lt_of_le_of_lt (Nat.zero_le _) spec.right)
  divMod_quotient_unique (spec.left.symm.trans division.left) spec.right division.right

/-- The quotient after `i` divisions by a positive base is positive exactly when the
`i`-th power of the base is at most `N`. -/
theorem limbQuotient_pos_iff_pow_le {B : Nat} (hB : Nat.lt Nat.zero B) (N i : Nat) :
    Iff (Nat.lt Nat.zero (limbQuotient B N i)) (Nat.le (Nat.pow B i) N) :=
  let W := Nat.pow B i
  let q := limbQuotient B N i
  have spec := limb_partial_reconstruct hB N i
  Iff.intro
    (fun h =>
      have one : Nat.le W (W.mul q) :=
        Eq.subst (motive := fun t => Nat.le t (W.mul q)) (Nat.mul_one W) (mul_le_mul_left h W)
      Eq.subst (motive := Nat.le W) spec.left.symm
        (Nat.le_trans one (Nat.le_add_right (W.mul q) (limbPartialSum B N i))))
    (fun h => pos_of_ne_zero (fun hz =>
      have small : Eq N (limbPartialSum B N i) := spec.left.trans
        ((congrArg (fun t : Nat => (W.mul t).add (limbPartialSum B N i)) hz).trans
          ((congrArg (fun t : Nat => t.add (limbPartialSum B N i)) (Nat.mul_zero W)).trans
            (Nat.zero_add _)))
      lt_irrefl N (Eq.subst (motive := fun t => Nat.lt t N) small.symm
        (lt_of_lt_of_le spec.right h))))

private theorem zero_of_not_pos {n : Nat} (h : Not (Nat.lt Nat.zero n)) : Eq n Nat.zero :=
  (le_or_lt n Nat.zero).elim (fun g => Nat.le_antisymm g (Nat.zero_le n))
    (fun g => False.elim (h g))

private theorem limbQuotient_at_count {B : Nat} (hB : Nat.le Nat.one.succ B) (N : Nat) :
    Eq (limbQuotient B N (limbCount B N)) Nat.zero :=
  zero_of_not_pos (fun h =>
    lt_irrefl _ ((limbQuotient_pos_iff_lt_count hB N (limbCount B N)).mp h))

private theorem limbCount_pos {B N : Nat} (hB : Nat.le Nat.one.succ B)
    (hN : Nat.lt Nat.zero N) : Nat.lt Nat.zero (limbCount B N) :=
  (limbQuotient_pos_iff_lt_count hB N Nat.zero).mp hN

private theorem succ_pred_of_pos {n : Nat} (h : Nat.lt Nat.zero n) : Eq n.pred.succ n :=
  Nat.rec (motive := fun n => Nat.lt Nat.zero n → Eq n.pred.succ n)
    (fun h => False.elim (lt_irrefl _ h)) (fun _ _ _ => rfl) n h

/-- For a base of at least two and a positive number, the count `K` satisfies
`B ^ (K - 1) ≤ N < B ^ K`, and the `i`-th quotient is positive exactly when `i < K`. -/
theorem limb_count {B N : Nat} (hB : Nat.le Nat.one.succ B) (hN : Nat.lt Nat.zero N) :
    And (Nat.le (Nat.pow B (limbCount B N).pred) N)
      (And (Nat.lt N (Nat.pow B (limbCount B N)))
        (∀ i, Iff (Nat.lt Nat.zero (limbQuotient B N i)) (Nat.lt i (limbCount B N)))) :=
  have counted := limbQuotient_pos_iff_lt_count hB N
  have bounded := limbQuotient_pos_iff_pow_le (pos_of_two_le hB) N
  let K := limbCount B N
  have before : Nat.lt K.pred K :=
    Eq.subst (motive := Nat.le K.pred.succ) (succ_pred_of_pos (limbCount_pos hB hN))
      (Nat.le_refl _)
  And.intro ((bounded K.pred).mp ((counted K.pred).mpr before))
    (And.intro
      ((le_or_lt (Nat.pow B K) N).elim
        (fun h => False.elim (lt_irrefl K ((counted K).mp ((bounded K).mpr h)))) (fun h => h))
      counted)

/-- For a base of at least two and a positive number, the bounds
`B ^ (k - 1) ≤ N < B ^ k` hold for exactly one `k`, the counted number of digits. -/
theorem limb_count_iff {B N : Nat} (hB : Nat.le Nat.one.succ B) (hN : Nat.lt Nat.zero N)
    (k : Nat) :
    Iff (And (Nat.le (Nat.pow B k.pred) N) (Nat.lt N (Nat.pow B k))) (Eq k (limbCount B N)) :=
  have counted := limbQuotient_pos_iff_lt_count hB N
  have bounded := limbQuotient_pos_iff_pow_le (pos_of_two_le hB) N
  let K := limbCount B N
  Iff.intro
    (fun h =>
      have upper : Nat.le K k := (le_or_lt K k).elim (fun g => g) (fun g =>
        False.elim (lt_irrefl N (lt_of_lt_of_le h.right
          ((bounded k).mp ((counted k).mpr g)))))
      have lower : Nat.lt k.pred K := (counted k.pred).mp ((bounded k.pred).mpr h.left)
      Nat.le_antisymm (Nat.rec (motive := fun k => Nat.lt k.pred K → Nat.le k K)
        (fun _ => Nat.zero_le K) (fun _ _ g => g) k lower) upper)
    (fun h => Eq.subst
      (motive := fun k => And (Nat.le (Nat.pow B k.pred) N) (Nat.lt N (Nat.pow B k))) h.symm
      (And.intro (limb_count hB hN).left (limb_count hB hN).right.left))

/-- Every digit is below a positive base. -/
theorem limbDigit_lt {B : Nat} (hB : Nat.lt Nat.zero B) (N i : Nat) :
    Nat.lt (limbDigit B N i) B :=
  (divMod_spec (limbQuotient B N i) B hB).right

/-- For a base of at least two and a positive number, every digit is below the base, and the
top digit is the last positive quotient, hence nonzero. -/
theorem limb_digits {B N : Nat} (hB : Nat.le Nat.one.succ B) (hN : Nat.lt Nat.zero N) :
    And (∀ i, Nat.lt (limbDigit B N i) B)
      (And (Eq (limbDigit B N (limbCount B N).pred) (limbQuotient B N (limbCount B N).pred))
        (Not (Eq (limbDigit B N (limbCount B N).pred) Nat.zero))) :=
  let j := (limbCount B N).pred
  have next := succ_pred_of_pos (limbCount_pos hB hN)
  have vanish : Eq (limbQuotient B N j.succ) Nat.zero :=
    (congrArg (limbQuotient B N) next).trans (limbQuotient_at_count hB N)
  have top : Eq (limbQuotient B N j) (limbDigit B N j) :=
    (divMod_spec (limbQuotient B N j) B (pos_of_two_le hB)).left.trans
      ((congrArg (fun t : Nat => (B.mul t).add (limbDigit B N j)) vanish).trans
        (Nat.zero_add (limbDigit B N j)))
  have positive := (limbQuotient_pos_iff_lt_count hB N j).mpr
    (Eq.subst (motive := Nat.le j.succ) next (Nat.le_refl _))
  And.intro (limbDigit_lt (pos_of_two_le hB) N)
    (And.intro top.symm (fun hz => ne_of_lt positive (top.trans hz).symm))

/-- For a base of at least two, the digits weighted by powers of the base sum to the number. -/
theorem limb_reconstruct {B : Nat} (hB : Nat.le Nat.one.succ B) (N : Nat) :
    Eq N (sumRange Nat.zero Nat.add
      (fun i => (limbDigit B N i).mul (Nat.pow B i)) (limbCount B N)) :=
  (limb_partial_reconstruct (pos_of_two_le hB) N (limbCount B N)).left.trans
    ((congrArg (fun t : Nat => ((Nat.pow B (limbCount B N)).mul t).add
      (limbPartialSum B N (limbCount B N))) (limbQuotient_at_count hB N)).trans
        (Nat.zero_add _))

/-! ## Digit lists -/

/-- The number of entries of a digit list. -/
def limbLength (digits : NatList) : Nat :=
  NatList.rec Nat.zero (fun _ _ n => n.succ) digits

/-- The entry at position `i` of a digit list, or zero past its end. -/
def limbEntry (digits : NatList) : Nat → Nat :=
  NatList.rec (motive := fun _ => Nat → Nat) (fun _ => Nat.zero)
    (fun head _ entry i => Nat.rec head (fun j _ => entry j) i) digits

/-- The value of a digit list in a base, with the lowest digit first. -/
def limbValue (B : Nat) (digits : NatList) : Nat :=
  NatList.rec Nat.zero (fun head _ value => (B.mul value).add head) digits

/-- Every entry of the digit list is below the base. -/
def LimbsBelow (B : Nat) (digits : NatList) : Prop :=
  NatList.rec True (fun head _ below => And (Nat.lt head B) below) digits

/-- The last entry of the digit list, if there is one, is nonzero. -/
def TopLimbNonzero (digits : NatList) : Prop :=
  NatList.rec True (fun head tail top => And (Eq tail NatList.nil → Not (Eq head Nat.zero)) top)
    digits

/-- The first `k` digits of `q`. -/
def limbTake (B k : Nat) : Nat → NatList :=
  Nat.rec (fun _ => NatList.nil) (fun _ take q =>
    NatList.cons (divMod q B).remainder (take (divMod q B).quotient)) k

/-- The digits of `N` in base `B`, lowest first and without leading zeros. -/
def limbs (B N : Nat) : NatList := limbTake B (limbCount B N) N

private theorem limbTake_length (B k : Nat) : ∀ q, Eq (limbLength (limbTake B k q)) k :=
  Nat.rec (motive := fun k => ∀ q, Eq (limbLength (limbTake B k q)) k)
    (fun _ => rfl) (fun _ ih q => congrArg Nat.succ (ih (divMod q B).quotient)) k

private theorem limbTake_entry (B k : Nat) : ∀ q i, Nat.lt i k →
    Eq (limbEntry (limbTake B k q) i) (limbDigit B q i) :=
  Nat.rec (motive := fun k => ∀ q i, Nat.lt i k →
      Eq (limbEntry (limbTake B k q) i) (limbDigit B q i))
    (fun _ i h => False.elim (Nat.not_succ_le_zero i h))
    (fun k ih q i => Nat.rec (motive := fun i => Nat.lt i k.succ →
        Eq (limbEntry (limbTake B k.succ q) i) (limbDigit B q i))
      (fun _ => rfl)
      (fun i _ h => (ih (divMod q B).quotient i (Nat.le_of_succ_le_succ h)).trans
        (congrArg (fun t => (divMod t B).remainder) (limbQuotient_shift B q i).symm)) i) k

private theorem limbTake_below {B : Nat} (hB : Nat.lt Nat.zero B) (k : Nat) :
    ∀ q, LimbsBelow B (limbTake B k q) :=
  Nat.rec (motive := fun k => ∀ q, LimbsBelow B (limbTake B k q))
    (fun _ => True.intro)
    (fun _ ih q => And.intro (divMod_spec q B hB).right (ih (divMod q B).quotient)) k

private theorem limbTake_value {B : Nat} (hB : Nat.lt Nat.zero B) (k : Nat) :
    ∀ q, Eq (limbQuotient B q k) Nat.zero → Eq (limbValue B (limbTake B k q)) q :=
  Nat.rec (motive := fun k => ∀ q, Eq (limbQuotient B q k) Nat.zero →
      Eq (limbValue B (limbTake B k q)) q)
    (fun _ h => h.symm)
    (fun k ih q h => (congrArg (fun t : Nat => (B.mul t).add (divMod q B).remainder)
      (ih (divMod q B).quotient ((limbQuotient_shift B q k).symm.trans h))).trans
        (divMod_spec q B hB).left.symm) k

private theorem limbTake_top {B : Nat} (hB : Nat.lt Nat.zero B) (k : Nat) :
    ∀ q, Eq (limbQuotient B q k) Nat.zero →
      (∀ i, Nat.lt i k → Nat.lt Nat.zero (limbQuotient B q i)) →
      TopLimbNonzero (limbTake B k q) :=
  Nat.rec (motive := fun k => ∀ q, Eq (limbQuotient B q k) Nat.zero →
      (∀ i, Nat.lt i k → Nat.lt Nat.zero (limbQuotient B q i)) →
      TopLimbNonzero (limbTake B k q))
    (fun _ _ _ => True.intro)
    (fun k ih q h positive =>
      let s := divMod q B
      have h' : Eq (limbQuotient B s.quotient k) Nat.zero :=
        (limbQuotient_shift B q k).symm.trans h
      And.intro
        (fun empty hr =>
          have hs : Eq s.quotient Nat.zero := (limbTake_value hB k s.quotient h').symm.trans
            (congrArg (limbValue B) empty)
          have hq : Eq q Nat.zero := (divMod_spec q B hB).left.trans
            (Eq.map₂ (fun u v : Nat => (B.mul u).add v) hs hr)
          ne_of_lt (positive Nat.zero (Nat.succ_le_succ (Nat.zero_le k))) hq.symm)
        (ih s.quotient h' (fun i hi => Eq.subst (motive := Nat.lt Nat.zero)
          (limbQuotient_shift B q i) (positive i.succ (Nat.succ_le_succ hi))))) k

/-- For a base of at least two, the digit list has the counted length, its entries are the
successive remainders, all entries are below the base, its last entry is nonzero, and its
value is the number. -/
theorem limbs_spec {B : Nat} (hB : Nat.le Nat.one.succ B) (N : Nat) :
    And (Eq (limbLength (limbs B N)) (limbCount B N))
      (And (∀ i, Nat.lt i (limbCount B N) → Eq (limbEntry (limbs B N) i) (limbDigit B N i))
        (And (LimbsBelow B (limbs B N))
          (And (TopLimbNonzero (limbs B N)) (Eq (limbValue B (limbs B N)) N)))) :=
  have hpos := pos_of_two_le hB
  have ends := limbQuotient_at_count hB N
  And.intro (limbTake_length B (limbCount B N) N)
    (And.intro (limbTake_entry B (limbCount B N) N)
      (And.intro (limbTake_below hpos (limbCount B N) N)
        (And.intro (limbTake_top hpos (limbCount B N) N ends
          (fun i hi => (limbQuotient_pos_iff_lt_count hB N i).mpr hi))
          (limbTake_value hpos (limbCount B N) N ends))))

private theorem sum_cons (B head : Nat) (tail : NatList) (n : Nat) :
    Eq (sumRange Nat.zero Nat.add
        (fun i => (limbEntry (NatList.cons head tail) i).mul (Nat.pow B i)) n.succ)
      ((B.mul (sumRange Nat.zero Nat.add
        (fun i => (limbEntry tail i).mul (Nat.pow B i)) n)).add head) :=
  let S := sumRange Nat.zero Nat.add (fun i => (limbEntry tail i).mul (Nat.pow B i))
  Nat.rec (motive := fun n => Eq (sumRange Nat.zero Nat.add
        (fun i => (limbEntry (NatList.cons head tail) i).mul (Nat.pow B i)) n.succ)
      ((B.mul (S n)).add head))
    (congrArg (Nat.add Nat.zero)
      ((congrArg head.mul (Nat.pow_zero B)).trans (Nat.mul_one head)))
    (fun n ih =>
      let t := limbEntry tail n
      let W := Nat.pow B n
      have term : Eq (t.mul (Nat.pow B n.succ)) (B.mul (t.mul W)) :=
        (congrArg t.mul (Nat.pow_succ (n := B) (m := n))).trans
          ((Nat.mul_assoc t W B).symm.trans (Nat.mul_comm (t.mul W) B))
      (Eq.map₂ Nat.add ih term).trans
        ((Nat.add_right_comm (B.mul (S n)) head (B.mul (t.mul W))).trans
          (congrArg (fun u : Nat => u.add head) (Nat.mul_add B (S n) (t.mul W)).symm))) n

/-- The value of a digit list is the sum of its entries weighted by powers of the base. -/
theorem limbValue_eq_sum (B : Nat) (digits : NatList) :
    Eq (limbValue B digits) (sumRange Nat.zero Nat.add
      (fun i => (limbEntry digits i).mul (Nat.pow B i)) (limbLength digits)) :=
  NatList.rec (motive := fun digits => Eq (limbValue B digits) (sumRange Nat.zero Nat.add
      (fun i => (limbEntry digits i).mul (Nat.pow B i)) (limbLength digits)))
    rfl
    (fun head tail ih => (congrArg (fun t : Nat => (B.mul t).add head) ih).trans
      (sum_cons B head tail (limbLength tail)).symm) digits

/-! ## Uniqueness -/

private theorem nil_of_value_zero {B : Nat} (digits : NatList) :
    LimbsBelow B digits → TopLimbNonzero digits → Eq (limbValue B digits) Nat.zero →
      Eq digits NatList.nil :=
  NatList.rec (motive := fun digits => LimbsBelow B digits → TopLimbNonzero digits →
      Eq (limbValue B digits) Nat.zero → Eq digits NatList.nil)
    (fun _ _ _ => rfl)
    (fun head tail ih below top value =>
      have parts := Nat.eq_zero_of_add_eq_zero value
      have hB : Nat.lt Nat.zero B := lt_of_le_of_lt (Nat.zero_le head) below.left
      have tailValue : Eq (limbValue B tail) Nat.zero := (Nat.mul_eq_zero.mp parts.left).elim
        (fun hz => False.elim (ne_of_lt hB hz.symm)) (fun hz => hz)
      False.elim (top.left (ih below.right top.right tailValue) parts.right)) digits

/-- In any base, two digit lists with entries below the base, no zero in the top position
and equal values are equal. -/
theorem limb_lists_unique {B : Nat} (first : NatList) :
    ∀ second : NatList, LimbsBelow B first → TopLimbNonzero first →
      LimbsBelow B second → TopLimbNonzero second →
      Eq (limbValue B first) (limbValue B second) → Eq first second :=
  NatList.rec (motive := fun first => ∀ second : NatList,
      LimbsBelow B first → TopLimbNonzero first →
      LimbsBelow B second → TopLimbNonzero second →
      Eq (limbValue B first) (limbValue B second) → Eq first second)
    (fun second _ _ below top value => (nil_of_value_zero second below top value.symm).symm)
    (fun head tail ih second => NatList.rec (motive := fun second =>
        LimbsBelow B (NatList.cons head tail) → TopLimbNonzero (NatList.cons head tail) →
        LimbsBelow B second → TopLimbNonzero second →
        Eq (limbValue B (NatList.cons head tail)) (limbValue B second) →
        Eq (NatList.cons head tail) second)
      (fun below top _ _ value => nil_of_value_zero (NatList.cons head tail) below top value)
      (fun _ tail' _ below top below' top' value =>
        Eq.map₂ NatList.cons (divMod_remainder_unique value below.left below'.left)
          (ih tail' below.right top.right below'.right top'.right
            (divMod_quotient_unique value below.left below'.left))) second) first

/-- For a base of at least two, a digit list with entries below the base and a nonzero top
entry has value `N` exactly when it is the computed digit list. -/
theorem limb_unique {B : Nat} (hB : Nat.le Nat.one.succ B) (N : Nat) (digits : NatList) :
    Iff (And (LimbsBelow B digits)
        (And (TopLimbNonzero digits) (Eq (limbValue B digits) N)))
      (Eq digits (limbs B N)) :=
  have spec := (limbs_spec hB N).right.right
  Iff.intro
    (fun h => limb_lists_unique digits (limbs B N) h.left h.right.left spec.left
      spec.right.left (h.right.right.trans spec.right.right.symm))
    (fun h => Eq.subst (motive := fun d => And (LimbsBelow B d)
      (And (TopLimbNonzero d) (Eq (limbValue B d) N))) h.symm spec)

/-! ## The convention for zero -/

/-- The digits of `N` in base `B`, with the single digit zero for the number zero. -/
def limbExpansion (B N : Nat) : NatList :=
  Bool.rec (limbs B N) (NatList.cons Nat.zero NatList.nil) (natEq N Nat.zero)

/-- The number zero is written with the single digit zero. -/
theorem limbExpansion_zero (B : Nat) :
    Eq (limbExpansion B Nat.zero) (NatList.cons Nat.zero NatList.nil) := rfl

/-- A positive number is written with its computed digits. -/
theorem limbExpansion_of_pos (B : Nat) {N : Nat} (hN : Nat.lt Nat.zero N) :
    Eq (limbExpansion B N) (limbs B N) :=
  natEq_cases N Nat.zero
    (fun t => Eq (Bool.rec (limbs B N) (NatList.cons Nat.zero NatList.nil) t) (limbs B N))
    (fun hz => False.elim (ne_of_lt hN hz.symm)) (fun _ => rfl)

/-- For a base of at least two, every natural number, zero included, has exactly one nonempty
digit list with entries below the base that is either the single digit zero or has a
nonzero top entry. -/
theorem limbExpansion_unique {B : Nat} (hB : Nat.le Nat.one.succ B) (N : Nat)
    (digits : NatList) :
    Iff (And (LimbsBelow B digits)
        (And (Or (Eq digits (NatList.cons Nat.zero NatList.nil))
            (And (Not (Eq digits NatList.nil)) (TopLimbNonzero digits)))
          (Eq (limbValue B digits) N)))
      (Eq digits (limbExpansion B N)) :=
  let single := NatList.cons Nat.zero NatList.nil
  have singleBelow : LimbsBelow B single := And.intro (pos_of_two_le hB) True.intro
  natEq_cases N Nat.zero (fun t => Iff (And (LimbsBelow B digits)
      (And (Or (Eq digits single) (And (Not (Eq digits NatList.nil)) (TopLimbNonzero digits)))
        (Eq (limbValue B digits) N)))
      (Eq digits (Bool.rec (motive := fun _ => NatList) (limbs B N) single t)))
    (fun hz => Iff.intro
      (fun h => h.right.left.elim (fun e => e) (fun top => False.elim (top.left
        (nil_of_value_zero digits h.left top.right (h.right.right.trans hz)))))
      (fun h => Eq.subst (motive := fun d => And (LimbsBelow B d)
          (And (Or (Eq d single) (And (Not (Eq d NatList.nil)) (TopLimbNonzero d)))
            (Eq (limbValue B d) N))) h.symm
        (And.intro singleBelow (And.intro (Or.inl rfl) hz.symm))))
    (fun hn => Iff.intro
      (fun h => h.right.left.elim
        (fun e => False.elim (hn (h.right.right.symm.trans (congrArg (limbValue B) e))))
        (fun top => (limb_unique hB N digits).mp
          (And.intro h.left (And.intro top.right h.right.right))))
      (fun h =>
        have facts := (limb_unique hB N digits).mpr h
        have nonempty : Not (Eq digits NatList.nil) := fun e =>
          hn (facts.right.right.symm.trans (congrArg (limbValue B) e))
        And.intro facts.left
          (And.intro (Or.inr (And.intro nonempty facts.right.left)) facts.right.right)))

/-! ## The hypotheses are needed -/

private theorem value_zero_of_small_base {B : Nat} (hB : Nat.le B Nat.one) (digits : NatList) :
    LimbsBelow B digits → Eq (limbValue B digits) Nat.zero :=
  NatList.rec (motive := fun digits =>
      LimbsBelow B digits → Eq (limbValue B digits) Nat.zero)
    (fun _ => rfl)
    (fun head _ ih below =>
      have hz : Eq head Nat.zero := Nat.le_antisymm
        (Nat.le_of_succ_le_succ (Nat.le_trans below.left hB)) (Nat.zero_le head)
      Eq.map₂ (fun u v : Nat => (B.mul u).add v) (ih below.right) hz) digits

/-- Every natural number is the value of some digit list with entries below the base exactly
when the base is at least two. -/
theorem limb_base_iff (B : Nat) :
    Iff (∀ N, Exists (fun digits => And (LimbsBelow B digits) (Eq (limbValue B digits) N)))
      (Nat.le Nat.one.succ B) :=
  Iff.intro
    (fun h => (le_or_lt B Nat.one).elim
      (fun hB => (h Nat.one).elim (fun digits hd => False.elim (Nat.succ_ne_zero Nat.zero
        (hd.right.symm.trans (value_zero_of_small_base hB digits hd.left)))))
      (fun hB => hB))
    (fun hB N => have spec := (limbs_spec hB N).right.right
      Exists.intro (limbs B N) (And.intro spec.left spec.right.right))

/-- Add a zero digit above the top of a digit list. -/
def padLimb (digits : NatList) : NatList :=
  NatList.rec (NatList.cons Nat.zero NatList.nil) (fun head _ padded => NatList.cons head padded)
    digits

/-- A zero digit above the top changes the length but neither the value nor the bound on the
entries, so uniqueness needs a nonzero top entry. -/
theorem padLimb_spec {B : Nat} (hB : Nat.lt Nat.zero B) (digits : NatList)
    (h : LimbsBelow B digits) :
    And (LimbsBelow B (padLimb digits))
      (And (Eq (limbValue B (padLimb digits)) (limbValue B digits))
        (Eq (limbLength (padLimb digits)) (limbLength digits).succ)) :=
  NatList.rec (motive := fun digits => LimbsBelow B digits →
      And (LimbsBelow B (padLimb digits))
        (And (Eq (limbValue B (padLimb digits)) (limbValue B digits))
          (Eq (limbLength (padLimb digits)) (limbLength digits).succ)))
    (fun _ => And.intro (And.intro hB True.intro) (And.intro rfl rfl))
    (fun head _ ih below => have prior := ih below.right
      And.intro (And.intro below.left prior.left)
        (And.intro (congrArg (fun t : Nat => (B.mul t).add head) prior.right.left)
          (congrArg Nat.succ prior.right.right))) digits h

end Omega.Arithmetic
