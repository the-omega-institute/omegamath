/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Combinatorics.HeapAgreement.Digits
public import OmegaMath.Combinatorics.HeapAgreement.Tower

/-!
Omega original.

Explicit small labelings showing that no hypothesis of the two-lift bounds can be dropped, that
the upper bound is attained for every width and the lower one for lower words of width two, and
that a tower must separate an antipodal pair at its base.
-/

noncomputable section

@[expose] public section

namespace Omega.HeapAgreement

open FixedWord

/-- The lower bound for two lifts of labelings of width `m`, with `N = 2 ^ m`: twice the middle
count plus `32 * (2 * N ^ 2 - N)`. -/
def twoLiftLower (m middle : Nat) : Nat :=
  (Nat.mul 2 middle).add (Nat.mul 32 ((Nat.mul 2 (Nat.pow (Nat.pow 2 m) 2)).sub (Nat.pow 2 m)))

/-- The word of width one with the given bit. -/
def word₁ (a : Bool) : FixedWord 1 := cons a empty

/-- The word of width three with bits `a`, `b`, `c` from the highest down. -/
def word₃ (a b c : Bool) : FixedWord 3 := cons a (word₂ b c)

/-- The function on three-bit words with the given values at `0`, …, `7`. -/
def table₈ {A : Type} (a b c d e f g h : A) (x : FixedWord 3) : A :=
  Bool.rec (motive := fun _ => A) (table₄ a b c d (low x)) (table₄ e f g h (low x)) (top x)

private theorem compatible_of_test {m : Nat} {q : FixedWord m → FixedWord m}
    {Q : FixedWord m.succ → FixedWord m.succ}
    (h : Eq (all m.succ (fun x => same (low (Q x)) (q (low x)))) Bool.true) : Compatible q Q :=
  fun x => (same_iff _ _).mp (all_apply m.succ h x)

private theorem separates_of_test {m : Nat} {Q : FixedWord m.succ → FixedWord m.succ}
    (h : Eq (all m (fun x => Bool.not (same (Q (cons Bool.true x)) (Q (cons Bool.false x)))))
      Bool.true) : SeparatesFibers Q :=
  fun x e => Bool.ne_true_of_eq_false
    (congrArg Bool.not ((same_iff _ _).mpr e)) (all_apply m h x)

private theorem not_le_of_test {a b : Nat} (h : Eq (Nat.ble a b) Bool.false) :
    Not (Nat.le a b) :=
  fun le => Bool.ne_true_of_eq_false h (Nat.ble_eq_true_of_le le)

private theorem both_fail {Q : FixedWord 2 → FixedWord 2} {R : FixedWord 3 → FixedWord 3}
    (h : Compatible Q R) (sep : SeparatesFibers R) (n : Nat) (count : Eq (agreementCount Q) n)
    (low : Eq (Nat.ble (twoLiftLower 1 n) ((Nat.mul 4 n).add 96)) Bool.false)
    (high : Eq (Nat.ble ((Nat.mul 4 n).add 96) (Nat.mul 6 n)) Bool.false) :
    And (Not (Nat.le (twoLiftLower 1 (agreementCount Q)) (agreementCount R)))
      (Not (Nat.le (agreementCount R) (Nat.mul 6 (agreementCount Q)))) :=
  Eq.subst (motive := fun k => And (Not (Nat.le (twoLiftLower 1 (agreementCount Q)) k))
      (Not (Nat.le k (Nat.mul 6 (agreementCount Q))))) (agreementCount_width_three h sep).symm
    (Eq.subst (motive := fun n => And
        (Not (Nat.le (twoLiftLower 1 n) ((Nat.mul 4 n).add 96)))
        (Not (Nat.le ((Nat.mul 4 n).add 96) (Nat.mul 6 n)))) count.symm
      (And.intro (not_le_of_test low) (not_le_of_test high)))

/-- The lift from `q` to `Q` must be compatible: otherwise both bounds can fail, here with
counts `32` and `224` at `m = 1`. -/
theorem bounds_need_lower_compatible :
    Exists (fun _ : FixedWord 1 → FixedWord 1 => Exists (fun Q : FixedWord 2 → FixedWord 2 =>
      Exists (fun R : FixedWord 3 → FixedWord 3 =>
        And (And (Compatible Q R) (And (SeparatesFibers Q) (SeparatesFibers R)))
          (And (Not (Nat.le (twoLiftLower 1 (agreementCount Q)) (agreementCount R)))
            (Not (Nat.le (agreementCount R) (Nat.mul 6 (agreementCount Q)))))))) :=
  let o := Bool.false
  let i := Bool.true
  Exists.intro (fun x => x)
    (Exists.intro (table₄ (word₂ o i) (word₂ o i) (word₂ o o) (word₂ i i))
      (Exists.intro (table₈ (word₃ o o i) (word₃ o o i) (word₃ i o o) (word₃ o i i)
          (word₃ i o i) (word₃ i o i) (word₃ o o o) (word₃ i i i))
        (And.intro (And.intro (compatible_of_test rfl)
            (And.intro (separates_of_test rfl) (separates_of_test rfl)))
          (both_fail (compatible_of_test rfl) (separates_of_test rfl) 32 rfl rfl rfl))))

/-- The middle labeling must separate fibers: otherwise both bounds can fail, here with counts
`40` and `256` at `m = 1`. -/
theorem bounds_need_lower_separation :
    Exists (fun q : FixedWord 1 → FixedWord 1 => Exists (fun Q : FixedWord 2 → FixedWord 2 =>
      Exists (fun R : FixedWord 3 → FixedWord 3 =>
        And (And (Compatible q Q) (And (Compatible Q R) (SeparatesFibers R)))
          (And (Not (Nat.le (twoLiftLower 1 (agreementCount Q)) (agreementCount R)))
            (Not (Nat.le (agreementCount R) (Nat.mul 6 (agreementCount Q)))))))) :=
  let o := Bool.false
  let i := Bool.true
  Exists.intro (fun x => word₁ (Bool.not (top x)))
    (Exists.intro (table₄ (word₂ i i) (word₂ o o) (word₂ i i) (word₂ i o))
      (Exists.intro (table₈ (word₃ i i i) (word₃ o o o) (word₃ i i i) (word₃ i i o)
          (word₃ o i i) (word₃ i o o) (word₃ o i i) (word₃ o i o))
        (And.intro (And.intro (compatible_of_test rfl)
            (And.intro (compatible_of_test rfl) (separates_of_test rfl)))
          (both_fail (compatible_of_test rfl) (separates_of_test rfl) 40 rfl rfl rfl))))

/-- The upper lift must be compatible for the lower bound, which can otherwise fail with counts
`8` and `32` at `m = 0`. -/
theorem lower_bound_needs_upper_compatible :
    Exists (fun q : FixedWord 0 → FixedWord 0 => Exists (fun Q : FixedWord 1 → FixedWord 1 =>
      Exists (fun R : FixedWord 2 → FixedWord 2 =>
        And (And (Compatible q Q) (And (SeparatesFibers Q) (SeparatesFibers R)))
          (Not (Nat.le (twoLiftLower 0 (agreementCount Q)) (agreementCount R)))))) :=
  let o := Bool.false
  let i := Bool.true
  Exists.intro (fun x => x) (Exists.intro (fun x => x)
    (Exists.intro (table₄ (word₂ i o) (word₂ i o) (word₂ o o) (word₂ i i))
      (And.intro (And.intro (compatible_of_test rfl)
          (And.intro (separates_of_test rfl) (separates_of_test rfl)))
        (not_le_of_test rfl))))

private def topOnly (x : FixedWord 3) : FixedWord 3 := word₃ (top x) Bool.false Bool.false

private theorem topOnly_agrees (a b c : Bool) (x y z : FixedWord 2) :
    Eq (agrees topOnly (cons a x) (cons b y) (cons c z)) (Bool.not (passed x y z)) :=
  let mark (a : Bool) : FixedWord 3 := word₃ a Bool.false Bool.false
  eq_of_not_xor (all_apply 5 (p := fun w =>
    let a := top w
    let b := top (low w)
    let w1 := low (low w)
    let c := top w1
    let p := top (low w1)
    let r := top (low (low w1))
    Bool.not (bitXor
      (same (mark (bitXor (bitXor (bitXor (bitXor a b) p) c) r))
        (FixedWord.xor (FixedWord.xor (mark a) (mark b)) (mark c)))
      (Bool.not (bitXor p r)))) rfl
    (cons a (cons b (cons c (cons (borrow x y) (cons (carry (sub x y) z) empty))))))

private theorem topOnly_count : Eq (agreementCount topOnly) (Nat.mul 8 44) :=
  have eight : ∀ a : Bool, Eq (bitTripleSum (fun _ _ _ => bitValue a)) (Nat.mul 8 (bitValue a)) :=
    Bool.rec rfl rfl
  (tripleSum_succ 2 _).trans ((tripleSum_congr (fun x y z =>
    (bitTripleSum_congr (fun a b c => congrArg bitValue (topOnly_agrees a b c x y z))).trans
      (eight (Bool.not (passed x y z))))).trans
    ((tripleSum_mul 2 8 _).trans (congrArg (Nat.mul 8) (Nat.eq_of_beq_eq_true rfl))))

/-- The upper lift must be compatible for the upper bound, which can otherwise fail with counts
`48` and `352` at `m = 1`. -/
theorem upper_bound_needs_upper_compatible :
    Exists (fun q : FixedWord 1 → FixedWord 1 => Exists (fun Q : FixedWord 2 → FixedWord 2 =>
      Exists (fun R : FixedWord 3 → FixedWord 3 =>
        And (And (Compatible q Q) (And (SeparatesFibers Q) (SeparatesFibers R)))
          (Not (Nat.le (agreementCount R) (Nat.mul 6 (agreementCount Q))))))) :=
  Exists.intro digits (Exists.intro digits (Exists.intro topOnly
    (And.intro (And.intro (digits_compatible 1)
        (And.intro (digits_separates 1) (separates_of_test rfl)))
      (fun le => (not_le_of_test (a := 44) (b := 36) rfl) (Nat.le_of_mul_le_mul_left (c := 8)
        (Eq.subst (motive := fun n => Nat.le n (Nat.mul 8 36)) topOnly_count
          (Eq.subst (motive := Nat.le (agreementCount topOnly))
            ((congrArg (Nat.mul 6) (agreementCount_digits 1)).trans (Nat.mul_left_comm 6 8 6))
            le))
        (Nat.zero_lt_succ 7))))))

/-- The upper labeling must separate fibers for the lower bound, which can otherwise fail with
counts `8` and `40` at `m = 0`. -/
theorem lower_bound_needs_upper_separation :
    Exists (fun q : FixedWord 0 → FixedWord 0 => Exists (fun Q : FixedWord 1 → FixedWord 1 =>
      Exists (fun R : FixedWord 2 → FixedWord 2 =>
        And (And (Compatible q Q) (And (Compatible Q R) (SeparatesFibers Q)))
          (Not (Nat.le (twoLiftLower 0 (agreementCount Q)) (agreementCount R)))))) :=
  let o := Bool.false
  let i := Bool.true
  Exists.intro (fun x => x) (Exists.intro (fun x => word₁ (Bool.not (top x)))
    (Exists.intro (table₄ (word₂ i i) (word₂ o o) (word₂ i i) (word₂ i o))
      (And.intro (And.intro (compatible_of_test rfl)
          (And.intro (compatible_of_test rfl) (separates_of_test rfl)))
        (not_le_of_test rfl))))

/-- The upper labeling must separate fibers for the upper bound, which can otherwise fail with
counts `8` and `64` at `m = 0`. -/
theorem upper_bound_needs_upper_separation :
    Exists (fun q : FixedWord 0 → FixedWord 0 => Exists (fun Q : FixedWord 1 → FixedWord 1 =>
      Exists (fun R : FixedWord 2 → FixedWord 2 =>
        And (And (Compatible q Q) (And (Compatible Q R) (SeparatesFibers Q)))
          (Not (Nat.le (agreementCount R) (Nat.mul 6 (agreementCount Q))))))) :=
  Exists.intro (fun x => x) (Exists.intro (fun x => x)
    (Exists.intro (fun x => cons Bool.false (low x))
      (And.intro (And.intro (compatible_of_test rfl)
          (And.intro (compatible_of_test rfl) (separates_of_test rfl)))
        (not_le_of_test rfl))))

/-- At every width the ordinary labelings attain the upper bound for two lifts. -/
theorem upper_bound_attained (m : Nat) :
    Exists (fun q : FixedWord m → FixedWord m =>
      Exists (fun Q : FixedWord m.succ → FixedWord m.succ =>
        Exists (fun R : FixedWord m.succ.succ → FixedWord m.succ.succ =>
          And (And (And (Compatible q Q) (Compatible Q R))
              (And (SeparatesFibers Q) (SeparatesFibers R)))
            (Eq (agreementCount R) (Nat.mul 6 (agreementCount Q)))))) :=
  Exists.intro digits (Exists.intro digits (Exists.intro digits (And.intro
    (And.intro (And.intro (digits_compatible m) (digits_compatible m.succ))
      (And.intro (digits_separates m) (digits_separates m.succ)))
    (agreementCount_digits_succ m))))

/-- Flip the highest bit of a four-bit word over the words ending in two ones. -/
def flipped (x : FixedWord 4) : FixedWord 4 :=
  cons (bitXor (top x) (Bool.and (top (low (low x))) (top (low (low (low x)))))) (low x)

set_option maxRecDepth 4000 in
private theorem flipped_lifts :
    Eq (tripleSum 3 (fun x y z => bitValue (liftAgrees digits flipped x y z))) 184 :=
  Nat.eq_of_beq_eq_true rfl

/-- Some labelings attain the lower bound where it is smaller than the upper bound: at `m = 2`
the ordinary middle labeling has count `288` and flipping the highest bit over the words ending
in two ones gives `1472`. -/
theorem lower_bound_attained :
    Exists (fun q : FixedWord 2 → FixedWord 2 => Exists (fun Q : FixedWord 3 → FixedWord 3 =>
      Exists (fun R : FixedWord 4 → FixedWord 4 =>
        And (And (And (Compatible q Q) (Compatible Q R))
            (And (SeparatesFibers Q) (SeparatesFibers R)))
          (And (Eq (agreementCount R) (twoLiftLower 2 (agreementCount Q)))
            (Nat.lt (agreementCount R) (Nat.mul 6 (agreementCount Q))))))) :=
  have compatible : Compatible digits flipped := fun _ => rfl
  have separates : SeparatesFibers flipped := separates_of_test rfl
  have middle : Eq (agreementCount (m := 3) digits) (Nat.mul 8 36) := agreementCount_digits 2
  have upper : Eq (agreementCount flipped) (Nat.mul 8 184) :=
    (agreementCount_lift compatible separates).trans ((tripleSum_mul 3 8 _).trans
      (congrArg (Nat.mul 8) flipped_lifts))
  have bound : Eq (twoLiftLower 2 (Nat.mul 8 36)) (Nat.mul 8 184) :=
    (congrArg (fun n => Nat.add n (Nat.mul 32 28)) (Nat.mul_left_comm 2 8 36)).trans
      ((congrArg (Nat.add (Nat.mul 8 72)) (Nat.mul_assoc 8 4 28)).trans
        (Nat.mul_add 8 72 112).symm)
  have below : Nat.lt (Nat.mul 8 184) (Nat.mul 6 (Nat.mul 8 36)) :=
    Eq.subst (motive := Nat.lt (Nat.mul 8 184)) (Nat.mul_left_comm 6 8 36).symm
      (Nat.mul_lt_mul_of_pos_left (n := 184) (m := 216) (k := 8) (Nat.le_of_ble_eq_true rfl)
        (Nat.zero_lt_succ 7))
  Exists.intro digits (Exists.intro digits (Exists.intro flipped (And.intro
    (And.intro (And.intro (digits_compatible 2) compatible)
      (And.intro (digits_separates 2) separates))
    (And.intro
      (upper.trans (bound.symm.trans (congrArg (twoLiftLower 2) middle).symm))
      (Eq.subst (motive := fun n => Nat.lt n (Nat.mul 6 (agreementCount (m := 3) digits)))
        upper.symm (Eq.subst (motive := fun n => Nat.lt (Nat.mul 8 184) (Nat.mul 6 n))
          middle.symm below))))))

/-- The base condition of a tower is needed: a labeling of two-bit words that separates no
antipodal pair can agree on all `64` triples, more than `8 * 6`. -/
theorem prefix_needs_separated_pair :
    Exists (fun q : FixedWord 2 → FixedWord 2 =>
      And (And (Eq (q (word₂ Bool.false Bool.false)) (q (word₂ Bool.true Bool.false)))
          (Eq (q (word₂ Bool.false Bool.true)) (q (word₂ Bool.true Bool.true))))
        (And (Eq (agreementCount q) 64)
          (Not (Nat.le (agreementCount q) (Nat.mul 8 (Nat.pow 6 1)))))) :=
  Exists.intro (fun _ => word₂ Bool.false Bool.false)
    (And.intro (And.intro rfl rfl) (And.intro rfl (not_le_of_test rfl)))

end Omega.HeapAgreement
