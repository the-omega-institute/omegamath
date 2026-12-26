/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

import all OmegaInit.Prelude
public import OmegaMath.Combinatorics.HeapAgreement.Necessity

/-!
Omega original.

Small widths of the two-lift bounds. For lower words of width zero or one the two bounds are
equal, so every pair of lifts attains them. For lower words of width three an explicit pair of
lifts attains the lower bound strictly below the upper one.
-/

noncomputable section

@[expose] public section

namespace Omega.HeapAgreement

open FixedWord

/-- Every labeling of one-bit words agrees on all `8` triples. -/
theorem agreementCount_width_one (q : FixedWord 1 → FixedWord 1) : Eq (agreementCount q) 8 :=
  let f (x : FixedWord 1) : Bool := top (q x)
  let read (u v a : Bool) : Bool := table u v a
  have bits : ∀ x, Eq (q x) (word₁ (read (f (word₁ Bool.false)) (f (word₁ Bool.true)) (top x))) :=
    fun x => congrArg word₁ (table_eq (fun a => f (word₁ a)) (top x))
  have test : ∀ u v a b c : Bool, Eq (same (word₁ (read u v (top (heap (word₁ a) (word₁ b)
      (word₁ c))))) (FixedWord.xor (FixedWord.xor (word₁ (read u v a)) (word₁ (read u v b)))
        (word₁ (read u v c)))) Bool.true := fun u v a b c =>
    all_apply 5 (p := fun w =>
      let u := top w
      let v := top (low w)
      let w1 := low (low w)
      let a := top w1
      let b := top (low w1)
      let c := top (low (low w1))
      same (word₁ (read u v (top (heap (word₁ a) (word₁ b) (word₁ c)))))
        (FixedWord.xor (FixedWord.xor (word₁ (read u v a)) (word₁ (read u v b)))
          (word₁ (read u v c)))) rfl (cons u (cons v (cons a (cons b (cons c empty)))))
  let score (k u v w : FixedWord 1) : Bool := same k (FixedWord.xor (FixedWord.xor u v) w)
  have always : ∀ x y z, Eq (agrees q x y z) Bool.true := fun x y z =>
    ((congrArg (fun k => score k (q x) (q y) (q z)) (bits (heap x y z))).trans
      ((congrArg (fun k => score _ k (q y) (q z)) (bits x)).trans
        ((congrArg (fun k => score _ _ k (q z)) (bits y)).trans
          (congrArg (fun k => score _ _ _ k) (bits z))))).trans
      (test _ _ (top x) (top y) (top z))
  tripleSum_congr (m := 1) (g := fun _ _ _ => 1) (fun x y z => congrArg bitValue (always x y z))

/-- Every compatible separating lift to two-bit words agrees on exactly `48` triples. -/
theorem agreementCount_width_two_of_lift {q : FixedWord 1 → FixedWord 1}
    {Q : FixedWord 2 → FixedWord 2} (h : Compatible q Q) (sep : SeparatesFibers Q) :
    Eq (agreementCount Q) 48 :=
  let a := Q (word₂ Bool.false Bool.false)
  let b := Q (word₂ Bool.false Bool.true)
  let c := Q (word₂ Bool.true Bool.false)
  let d := Q (word₂ Bool.true Bool.true)
  let known (a b c d : FixedWord 2) : Bool := Bool.and
    (Bool.and (same (low a) (low c)) (same (low b) (low d)))
    (Bool.and (Bool.not (same a c)) (Bool.not (same b d)))
  let claim (a b c d : FixedWord 2) : Bool := Nat.beq (fourScore (same a c) (same b d)
    (same d (FixedWord.xor (FixedWord.xor a b) c))) 48
  have checked : Eq (Bool.or (Bool.not (known a b c d)) (claim a b c d)) Bool.true :=
    all_apply 8 (p := fun w =>
      let v := low (low w)
      let u := low (low v)
      let a := word₂ (top w) (top (low w))
      let b := word₂ (top v) (top (low v))
      let c := word₂ (top u) (top (low u))
      let d := word₂ (top (low (low u))) (top (low (low (low u))))
      Bool.or (Bool.not (known a b c d)) (claim a b c d)) rfl
      (cons (top a) (cons (top (low a)) (cons (top b) (cons (top (low b))
        (cons (top c) (cons (top (low c)) (cons (top d) (cons (top (low d)) empty))))))))
  have use : ∀ k s : Bool, Eq k Bool.true → Eq (Bool.or (Bool.not k) s) Bool.true →
      Eq s Bool.true :=
    Bool.rec (motive := fun k => ∀ s : Bool, Eq k Bool.true →
        Eq (Bool.or (Bool.not k) s) Bool.true → Eq s Bool.true)
      (fun _ no _ => (Bool.ne_true_of_eq_false rfl no).elim) (fun _ _ h => h)
  have pair : ∀ {k s : Bool}, Eq k Bool.true → Eq s Bool.true → Eq (Bool.and k s) Bool.true :=
    fun hk hs => (congrArg (fun k => Bool.and k _) hk).trans hs
  have apart : ∀ {u v : FixedWord 2}, Not (Eq v u) → Eq (Bool.not (same u v)) Bool.true :=
    fun {u v} no => Bool.rec (motive := fun k => Eq (same u v) k → Eq (Bool.not k) Bool.true)
      (fun _ => rfl) (fun e => (no ((same_iff u v).mp e).symm).elim) (same u v) rfl
  have facts : Eq (known a b c d) Bool.true :=
    pair (pair ((same_iff _ _).mpr ((h (word₂ Bool.false Bool.false)).trans
          (h (word₂ Bool.true Bool.false)).symm))
        ((same_iff _ _).mpr ((h (word₂ Bool.false Bool.true)).trans
          (h (word₂ Bool.true Bool.true)).symm)))
      (pair (apart (sep (word₁ Bool.false))) (apart (sep (word₁ Bool.true))))
  (agreementCount_width_two Q).trans (Nat.eq_of_beq_eq_true (use _ _ facts checked))

/-- For lower words of width zero every compatible separating pair of lifts has counts `8` and
`48`, and both two-lift bounds are equal to the second count. The lower lift need not separate. -/
theorem two_lift_bounds_coincide_zero (Q : FixedWord 1 → FixedWord 1)
    {R : FixedWord 2 → FixedWord 2} (h : Compatible Q R) (sep : SeparatesFibers R) :
    And (And (Eq (agreementCount Q) 8) (Eq (agreementCount R) 48))
      (And (Eq (agreementCount R) (twoLiftLower 0 (agreementCount Q)))
        (Eq (agreementCount R) (Nat.mul 6 (agreementCount Q)))) :=
  have middle := agreementCount_width_one Q
  have upper := agreementCount_width_two_of_lift h sep
  And.intro (And.intro middle upper)
    (And.intro (upper.trans (congrArg (twoLiftLower 0) middle).symm)
      (upper.trans (congrArg (Nat.mul 6) middle).symm))

/-- For lower words of width one every compatible separating pair of lifts has counts `48` and
`288`, and both two-lift bounds are equal to the second count. -/
theorem two_lift_bounds_coincide_one {q : FixedWord 1 → FixedWord 1}
    {Q : FixedWord 2 → FixedWord 2} {R : FixedWord 3 → FixedWord 3} (h : Compatible q Q)
    (h' : Compatible Q R) (hQ : SeparatesFibers Q) (hR : SeparatesFibers R) :
    And (And (Eq (agreementCount Q) 48) (Eq (agreementCount R) 288))
      (And (Eq (agreementCount R) (twoLiftLower 1 (agreementCount Q)))
        (Eq (agreementCount R) (Nat.mul 6 (agreementCount Q)))) :=
  have middle := agreementCount_width_two_of_lift h hQ
  have upper : Eq (agreementCount R) 288 := (agreementCount_width_three h' hR).trans
    (congrArg (fun n => (Nat.mul 4 n).add 96) middle)
  And.intro (And.intro middle upper)
    (And.intro (upper.trans (congrArg (twoLiftLower 1) middle).symm)
      (upper.trans (congrArg (Nat.mul 6) middle).symm))

/-! ### Lower words of width three -/

/-- The lift of a labeling whose highest label bit is the highest bit of the word, flipped where
`f` holds for the lower word. -/
def liftBy {m : Nat} (f : FixedWord m → Bool) (q : FixedWord m → FixedWord m)
    (x : FixedWord m.succ) : FixedWord m.succ := cons (bitXor (top x) (f (low x))) (q (low x))

/-- The lift by a flip is compatible with the labeling it lifts. -/
theorem liftBy_compatible {m : Nat} (f : FixedWord m → Bool) (q : FixedWord m → FixedWord m) :
    Compatible q (liftBy f q) := fun _ => rfl

/-- The lift by a flip separates the fibers. -/
theorem liftBy_separates {m : Nat} (f : FixedWord m → Bool) (q : FixedWord m → FixedWord m) :
    SeparatesFibers (liftBy f q) := fun x e =>
  have key : ∀ b : Bool, Not (Eq (bitXor Bool.true b) (bitXor Bool.false b)) :=
    Bool.rec (fun h => Bool.ne_true_of_eq_false rfl h.symm)
      (fun h => Bool.ne_true_of_eq_false rfl h)
  key (f x) (congrArg top e)

/-- The labels `4, 1, 3, 7, 2, 0, 6, 4` of the three-bit words. -/
def lowerThree : FixedWord 3 → FixedWord 3 :=
  let o := Bool.false
  let i := Bool.true
  table₈ (word₃ i o o) (word₃ o o i) (word₃ o i i) (word₃ i i i)
    (word₃ o i o) (word₃ o o o) (word₃ i i o) (word₃ i o o)

/-- The lift of `lowerThree` flipped over the words `0`, `2`, `3` and `4`. -/
def middleThree : FixedWord 4 → FixedWord 4 :=
  let o := Bool.false
  let i := Bool.true
  liftBy (table₈ i o i i i o o o) lowerThree

/-- The set of the words `0`, `1`, `2`, `5`, `6`, `7`, `10`, `12` and `13` among the four-bit
words. -/
def upperFlip (x : FixedWord 4) : Bool :=
  let o := Bool.false
  let i := Bool.true
  Bool.rec (motive := fun _ => Bool) (table₈ i i i o o i i i (low x))
    (table₈ o o i o i i o o (low x)) (top x)

/-- The lift of `middleThree` flipped over the words of `upperFlip`. -/
def upperThree : FixedWord 5 → FixedWord 5 := liftBy upperFlip middleThree

private theorem middleThree_row : Eq (all 3 (fun x => Nat.beq
    (sum 3 (fun y => sum 3 (fun z => bitValue (liftAgrees lowerThree middleThree x y z))))
    (table₈ 15 17 17 15 17 17 15 15 x))) Bool.true := rfl

set_option maxRecDepth 8000 in
private theorem upperThree_row : Eq (all 4 (fun x => Nat.beq
    (sum 4 (fun y => sum 4 (fun z => bitValue (liftAgrees middleThree upperThree x y z))))
    (table₈ 45 47 47 45 47 47 45 45 (low x)))) Bool.true := rfl

/-- The labeling `middleThree` agrees on `1024` triples. -/
theorem agreementCount_middleThree : Eq (agreementCount middleThree) (Nat.mul 8 128) :=
  (agreementCount_lift (liftBy_compatible _ _) (liftBy_separates _ _)).trans
    ((tripleSum_mul 3 8 _).trans (congrArg (Nat.mul 8)
      ((sum_congr 3 (fun x => Nat.eq_of_beq_eq_true (all_apply 3 middleThree_row x))).trans
        (Nat.eq_of_beq_eq_true rfl))))

/-- The labeling `upperThree` agrees on `5888` triples. -/
theorem agreementCount_upperThree : Eq (agreementCount upperThree) (Nat.mul 8 736) :=
  (agreementCount_lift (liftBy_compatible _ _) (liftBy_separates _ _)).trans
    ((tripleSum_mul 4 8 _).trans (congrArg (Nat.mul 8)
      ((sum_congr 4 (fun x => Nat.eq_of_beq_eq_true (all_apply 4 upperThree_row x))).trans
        (Nat.eq_of_beq_eq_true rfl))))

/-- For lower words of width three the lifts `middleThree` and `upperThree` of `lowerThree` are
compatible and separate fibers; their counts `1024` and `5888` attain the lower bound, which is
smaller than the upper bound `6144`. -/
theorem lower_bound_attained_three :
    And (And (And (Compatible lowerThree middleThree) (Compatible middleThree upperThree))
        (And (SeparatesFibers middleThree) (SeparatesFibers upperThree)))
      (And (Eq (agreementCount upperThree) (twoLiftLower 3 (agreementCount middleThree)))
        (Nat.lt (agreementCount upperThree) (Nat.mul 6 (agreementCount middleThree)))) :=
  have bound : Eq (twoLiftLower 3 (Nat.mul 8 128)) (Nat.mul 8 736) :=
    (congrArg (fun n => Nat.add n (Nat.mul 32 120)) (Nat.mul_left_comm 2 8 128)).trans
      ((congrArg (Nat.add (Nat.mul 8 256)) (Nat.mul_assoc 8 4 120)).trans
        (Nat.mul_add 8 256 480).symm)
  have below : Nat.lt (Nat.mul 8 736) (Nat.mul 6 (Nat.mul 8 128)) :=
    Eq.subst (motive := Nat.lt (Nat.mul 8 736)) (Nat.mul_left_comm 6 8 128).symm
      (Nat.mul_lt_mul_of_pos_left (n := 736) (m := 768) (k := 8) (Nat.le_of_ble_eq_true rfl)
        (Nat.zero_lt_succ 7))
  And.intro
    (And.intro (And.intro (liftBy_compatible _ _) (liftBy_compatible _ _))
      (And.intro (liftBy_separates _ lowerThree) (liftBy_separates upperFlip middleThree)))
    (And.intro
      (agreementCount_upperThree.trans
        (bound.symm.trans (congrArg (twoLiftLower 3) agreementCount_middleThree).symm))
      (Eq.subst (motive := fun n => Nat.lt n (Nat.mul 6 (agreementCount middleThree)))
        agreementCount_upperThree.symm (Eq.subst (motive := fun n =>
            Nat.lt (Nat.mul 8 736) (Nat.mul 6 n)) agreementCount_middleThree.symm below)))
end Omega.HeapAgreement
