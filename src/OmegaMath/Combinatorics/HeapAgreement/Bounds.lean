/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Combinatorics.HeapAgreement.Basic

/-!
Omega original.

Two further label bits change the number of agreeing triples by a factor between two and six,
with an extra gain from the triples in which two neighbouring words coincide.
-/

noncomputable section

@[expose] public section

namespace Omega.HeapAgreement

open FixedWord

/-! ### One block -/

/-- Every block contributes at least `16` and at most `48`. -/
theorem block_bounds (p r : Bool) (f g h j : Bool → Bool) :
    And (Nat.le 16 (block p r f g h j)) (Nat.le (block p r f g h j) 48) :=
  let test (n : Nat) : Bool := Bool.and (Nat.ble 16 n) (Nat.ble n 48)
  let value (w : FixedWord 10) : Nat :=
    let w1 := low w
    let w2 := low w1
    let w3 := low w2
    let w4 := low w3
    let w5 := low w4
    let w6 := low w5
    let w7 := low w6
    let w8 := low w7
    block (top w) (top w1) (table (top w2) (top w3)) (table (top w4) (top w5))
      (table (top w6) (top w7)) (table (top w8) (top (low w8)))
  have checked : Eq (test (block p r f g h j)) Bool.true :=
    Eq.subst (motive := fun n => Eq (test n) Bool.true) (block_table p r f g h j).symm
      (all_apply 10 (p := fun w => test (value w)) rfl
        (cons p (cons r (cons (f Bool.false) (cons (f Bool.true) (cons (g Bool.false)
          (cons (g Bool.true) (cons (h Bool.false) (cons (h Bool.true) (cons (j Bool.false)
            (cons (j Bool.true) empty)))))))))))
  And.intro (Nat.le_of_ble_eq_true (both_of_and checked).left)
    (Nat.le_of_ble_eq_true (both_of_and checked).right)

private theorem block_left (f h : Bool → Bool) :
    Eq (block Bool.false Bool.false f f h h) 48 :=
  (block_table _ _ f f h h).trans (Nat.eq_of_beq_eq_true (all_apply 4
    (p := fun w =>
      let w1 := low w
      let w2 := low w1
      let u := table (top w) (top w1)
      let v := table (top w2) (top (low w2))
      Nat.beq (block Bool.false Bool.false u u v v) 48) rfl
    (cons (f Bool.false) (cons (f Bool.true) (cons (h Bool.false) (cons (h Bool.true) empty))))))

private theorem block_right (p : Bool) (f g : Bool → Bool) : Eq (block p p f g g f) 48 :=
  (block_table p p f g g f).trans (Nat.eq_of_beq_eq_true (all_apply 5
    (p := fun w =>
      let w1 := low w
      let w2 := low w1
      let w3 := low w2
      let u := table (top w1) (top w2)
      let v := table (top w3) (top (low w3))
      Nat.beq (block (top w) (top w) u v v u) 48) rfl
    (cons p (cons (f Bool.false) (cons (f Bool.true) (cons (g Bool.false)
      (cons (g Bool.true) empty)))))))

/-! ### Coinciding neighbours -/

/-- Subtracting a word from itself and adding `z` gives `z`, with no borrow and no carry. -/
theorem heap_left {m : Nat} : ∀ x z : FixedWord m,
    And (Eq (heap x x z) z)
      (And (Eq (borrow x x) Bool.false) (Eq (carry (sub x x) z) Bool.false)) :=
  Nat.rec (motive := fun m => ∀ x z : FixedWord m,
      And (Eq (heap x x z) z)
        (And (Eq (borrow x x) Bool.false) (Eq (carry (sub x x) z) Bool.false)))
    (fun _ _ => And.intro rfl (And.intro rfl rfl))
    (fun m ih x z =>
      have step : ∀ (a c p r : Bool) (v : FixedWord m), Eq v (low z) → Eq p Bool.false →
          Eq r Bool.false →
          And (Eq (cons (bitXor (bitXor (bitXor (bitXor a a) p) c) r) v) (cons c (low z)))
            (And (Eq (borrowBit a a p) Bool.false)
              (Eq (carryBit (bitXor (bitXor a a) p) c r) Bool.false)) :=
        fun a c _ r v hv hp hr =>
          Eq.subst (motive := fun p =>
              And (Eq (cons (bitXor (bitXor (bitXor (bitXor a a) p) c) r) v) (cons c (low z)))
                (And (Eq (borrowBit a a p) Bool.false)
                  (Eq (carryBit (bitXor (bitXor a a) p) c r) Bool.false))) hp.symm
            (Eq.subst (motive := fun r =>
                And (Eq (cons (bitXor (bitXor (bitXor (bitXor a a) Bool.false) c) r) v)
                    (cons c (low z)))
                  (And (Eq (borrowBit a a Bool.false) Bool.false)
                    (Eq (carryBit (bitXor (bitXor a a) Bool.false) c r) Bool.false))) hr.symm
              (And.intro
                (Bool.rec (motive := fun a =>
                    Eq (cons (bitXor (bitXor (bitXor (bitXor a a) Bool.false) c) Bool.false) v)
                      (cons c (low z)))
                  (Bool.rec (motive := fun c => Eq (cons (bitXor c Bool.false) v)
                      (cons c (low z)))
                    (congrArg (cons Bool.false) hv) (congrArg (cons Bool.true) hv) c)
                  (Bool.rec (motive := fun c => Eq (cons (bitXor c Bool.false) v)
                      (cons c (low z)))
                    (congrArg (cons Bool.false) hv) (congrArg (cons Bool.true) hv) c) a)
                (And.intro (Bool.rec (motive := fun a =>
                    Eq (borrowBit a a Bool.false) Bool.false) rfl rfl a)
                  (Bool.rec (motive := fun a =>
                      Eq (carryBit (bitXor (bitXor a a) Bool.false) c Bool.false) Bool.false)
                    (Bool.rec rfl rfl c) (Bool.rec rfl rfl c) a))))
      step (top x) (top z) _ _ _ (ih (low x) (low z)).left (ih (low x) (low z)).right.left
        (ih (low x) (low z)).right.right) m

/-- Subtracting `y` from a word and adding it back restores the word, and the borrow equals the
carry. -/
theorem heap_right {m : Nat} : ∀ x y : FixedWord m,
    And (Eq (heap x y y) x) (Eq (carry (sub x y) y) (borrow x y)) :=
  Nat.rec (motive := fun m => ∀ x y : FixedWord m,
      And (Eq (heap x y y) x) (Eq (carry (sub x y) y) (borrow x y)))
    (fun _ _ => And.intro rfl rfl)
    (fun _ ih x y =>
      let p := borrow (low x) (low y)
      let a := top x
      let b := top y
      have bits : ∀ a b p : Bool,
          And (Eq (bitXor (bitXor (bitXor (bitXor a b) p) b) p) a)
            (Eq (carryBit (bitXor (bitXor a b) p) b p) (borrowBit a b p)) :=
        fun a b p => Bool.rec (motive := fun a =>
            And (Eq (bitXor (bitXor (bitXor (bitXor a b) p) b) p) a)
              (Eq (carryBit (bitXor (bitXor a b) p) b p) (borrowBit a b p)))
          (Bool.rec (Bool.rec (And.intro rfl rfl) (And.intro rfl rfl) p)
            (Bool.rec (And.intro rfl rfl) (And.intro rfl rfl) p) b)
          (Bool.rec (Bool.rec (And.intro rfl rfl) (And.intro rfl rfl) p)
            (Bool.rec (And.intro rfl rfl) (And.intro rfl rfl) p) b) a
      have lower := ih (low x) (low y)
      And.intro
        ((congrArg (fun r => cons (bitXor (bitXor (bitXor (bitXor a b) p) b) r)
            (heap (low x) (low y) (low y))) lower.right).trans
          ((congrArg (fun a => cons a (heap (low x) (low y) (low y))) (bits a b p).left).trans
            (congrArg (cons a) lower.left)))
        ((congrArg (carryBit (bitXor (bitXor a b) p) b) lower.right).trans (bits a b p).right)) m

private theorem xor_cancel_left {m : Nat} : ∀ u v : FixedWord m,
    Eq (FixedWord.xor (FixedWord.xor u u) v) v :=
  Nat.rec (motive := fun m => ∀ u v : FixedWord m,
      Eq (FixedWord.xor (FixedWord.xor u u) v) v) (fun _ _ => rfl)
    (fun _ ih u v =>
      (congrArg (cons (bitXor (bitXor (top u) (top u)) (top v))) (ih (low u) (low v))).trans
        (congrArg (fun a => cons a (low v)) (Bool.rec (motive := fun a =>
          Eq (bitXor (bitXor a a) (top v)) (top v)) rfl rfl (top u)))) m

private theorem xor_cancel_right {m : Nat} : ∀ u v : FixedWord m,
    Eq (FixedWord.xor (FixedWord.xor u v) v) u :=
  Nat.rec (motive := fun m => ∀ u v : FixedWord m,
      Eq (FixedWord.xor (FixedWord.xor u v) v) u) (fun _ _ => rfl)
    (fun _ ih u v =>
      (congrArg (cons (bitXor (bitXor (top u) (top v)) (top v))) (ih (low u) (low v))).trans
        (congrArg (fun a => cons a (low u)) (Bool.rec (motive := fun a =>
          Eq (bitXor (bitXor a (top v)) (top v)) a)
            (Bool.rec (motive := fun b => Eq (bitXor (bitXor Bool.false b) b) Bool.false)
              rfl rfl (top v))
            (Bool.rec (motive := fun b => Eq (bitXor (bitXor Bool.true b) b) Bool.true)
              rfl rfl (top v)) (top u)))) m

/-- Whether two neighbouring words of the triple coincide. -/
def repeats {m : Nat} (x y z : FixedWord m) : Bool := Bool.or (same x y) (same y z)

private theorem no_change (a b : Bool) :
    And (Eq (Bool.not (bitXor Bool.false (bitXor (bitXor (bitXor a a) b) b))) Bool.true)
      (Eq (Bool.not (bitXor Bool.false (bitXor (bitXor (bitXor a b) b) a))) Bool.true) :=
  Bool.rec (motive := fun a =>
      And (Eq (Bool.not (bitXor Bool.false (bitXor (bitXor (bitXor a a) b) b))) Bool.true)
        (Eq (Bool.not (bitXor Bool.false (bitXor (bitXor (bitXor a b) b) a))) Bool.true))
    (Bool.rec (And.intro rfl rfl) (And.intro rfl rfl) b)
    (Bool.rec (And.intro rfl rfl) (And.intro rfl rfl) b) a

private theorem true_and {a b : Bool} (h : Eq a Bool.true) (g : Eq b Bool.true) :
    Eq (Bool.and a b) Bool.true :=
  (congrArg (fun a => Bool.and a b) h).trans g

private theorem left_repeat {m : Nat} (q : FixedWord m → FixedWord m)
    (Q : FixedWord m.succ → FixedWord m.succ)
    (R : FixedWord m.succ.succ → FixedWord m.succ.succ)
    (x z : FixedWord m) :
    And (Eq (liftAgrees q Q x x z) Bool.true) (Eq (blockOf R x x z) 48) :=
  have facts := heap_left x z
  have quiet : Eq (passed x x z) Bool.false :=
    (congrArg (fun p => bitXor p _) facts.right.left).trans facts.right.right
  And.intro
    (true_and
      ((agrees_iff q x x z).mpr ((congrArg q facts.left).trans (xor_cancel_left (q x) (q z)).symm))
      ((congrArg (fun p => Bool.not (bitXor p _)) quiet).trans
        ((congrArg (fun v => Bool.not (bitXor Bool.false (bitXor (bitXor (bitXor
            (switch Q x) (switch Q x)) (switch Q z)) (switch Q v)))) facts.left).trans
          (no_change (switch Q x) (switch Q z)).left)))
    ((congrArg (fun p => block p _ _ _ _ _) facts.right.left).trans
      ((congrArg (fun r => block Bool.false r _ _ _ _) facts.right.right).trans
        ((congrArg (fun v => block Bool.false Bool.false (middleSwitch R x) (middleSwitch R x)
            (middleSwitch R z) (middleSwitch R v)) facts.left).trans
          (block_left (middleSwitch R x) (middleSwitch R z)))))

private theorem right_repeat {m : Nat} (q : FixedWord m → FixedWord m)
    (Q : FixedWord m.succ → FixedWord m.succ)
    (R : FixedWord m.succ.succ → FixedWord m.succ.succ)
    (x y : FixedWord m) :
    And (Eq (liftAgrees q Q x y y) Bool.true) (Eq (blockOf R x y y) 48) :=
  have facts := heap_right x y
  have quiet : Eq (passed x y y) Bool.false :=
    (congrArg (bitXor (borrow x y)) facts.right).trans
      (Bool.rec (motive := fun p => Eq (bitXor p p) Bool.false) rfl rfl (borrow x y))
  And.intro
    (true_and
      ((agrees_iff q x y y).mpr
        ((congrArg q facts.left).trans (xor_cancel_right (q x) (q y)).symm))
      ((congrArg (fun p => Bool.not (bitXor p _)) quiet).trans
        ((congrArg (fun v => Bool.not (bitXor Bool.false (bitXor (bitXor (bitXor
            (switch Q x) (switch Q y)) (switch Q y)) (switch Q v)))) facts.left).trans
          (no_change (switch Q x) (switch Q y)).right)))
    ((congrArg (fun r => block (borrow x y) r _ _ _ _) facts.right).trans
      ((congrArg (fun v => block (borrow x y) (borrow x y) (middleSwitch R x) (middleSwitch R y)
          (middleSwitch R y) (middleSwitch R v)) facts.left).trans
        (block_right (borrow x y) (middleSwitch R x) (middleSwitch R y))))

private theorem repeat_facts {m : Nat} (q : FixedWord m → FixedWord m)
    (Q : FixedWord m.succ → FixedWord m.succ)
    (R : FixedWord m.succ.succ → FixedWord m.succ.succ)
    (x y z : FixedWord m) (h : Eq (repeats x y z) Bool.true) :
    And (Eq (liftAgrees q Q x y z) Bool.true) (Eq (blockOf R x y z) 48) :=
  have either : ∀ a b : Bool, Eq (Bool.or a b) Bool.true →
      Or (Eq a Bool.true) (Eq b Bool.true) :=
    Bool.rec (motive := fun a => ∀ b : Bool, Eq (Bool.or a b) Bool.true →
        Or (Eq a Bool.true) (Eq b Bool.true)) (fun _ h => Or.inr h) (fun _ _ => Or.inl rfl)
  (either _ _ h).elim
    (fun h => Eq.subst (motive := fun y =>
        And (Eq (liftAgrees q Q x y z) Bool.true) (Eq (blockOf R x y z) 48))
      ((same_iff x y).mp h) (left_repeat q Q R x z))
    (fun h => Eq.subst (motive := fun z =>
        And (Eq (liftAgrees q Q x y z) Bool.true) (Eq (blockOf R x y z) 48))
      ((same_iff y z).mp h) (right_repeat q Q R x y))

/-- For width `m` and `N = 2 ^ m`, the triples in which two neighbouring words coincide number
`2 * N ^ 2 - N`. -/
theorem repeats_count (m : Nat) :
    Eq (tripleSum m (fun x y z => bitValue (repeats x y z)))
      ((Nat.mul 2 (Nat.pow (Nat.pow 2 m) 2)).sub (Nat.pow 2 m)) :=
  let n := Nat.pow 2 m
  have overlap : ∀ a b : Bool, Eq ((bitValue (Bool.or a b)).add (bitValue (Bool.and a b)))
      ((bitValue a).add (bitValue b)) :=
    Bool.rec (motive := fun a => ∀ b : Bool,
        Eq ((bitValue (Bool.or a b)).add (bitValue (Bool.and a b)))
          ((bitValue a).add (bitValue b)))
      (Bool.rec rfl rfl) (Bool.rec rfl rfl)
  have ones : Eq (sum m (fun _ => 1)) n := (sum_const m 1).trans (Nat.mul_one n)
  have first : Eq (tripleSum m (fun x y _ => bitValue (same x y))) (n.mul n) :=
    (sum_congr m (fun x => (sum_congr m (fun y => sum_const m (bitValue (same x y)))).trans
      ((sum_mul m n (fun y => bitValue (same x y))).trans
        ((congrArg (Nat.mul n) (sum_same m x)).trans (Nat.mul_one n))))).trans (sum_const m n)
  have second : Eq (tripleSum m (fun _ y z => bitValue (same y z))) (n.mul n) :=
    (sum_congr m (fun _ => (sum_congr m (fun y => sum_same m y)).trans ones)).trans
      (sum_const m n)
  have inner : ∀ (a : Bool) (y : FixedWord m),
      Eq (sum m (fun z => bitValue (Bool.and a (same y z)))) (bitValue a) := fun a y =>
    Bool.rec (motive := fun a =>
        Eq (sum m (fun z => bitValue (Bool.and a (same y z)))) (bitValue a))
      (sum_const m 0) (sum_same m y) a
  have both : Eq (tripleSum m (fun x y z => bitValue (Bool.and (same x y) (same y z)))) n :=
    (sum_congr m (fun x => (sum_congr m (fun y => inner (same x y) y)).trans
      (sum_same m x))).trans ones
  have total : Eq ((tripleSum m (fun x y z => bitValue (repeats x y z))).add n)
      (Nat.mul 2 (Nat.pow n 2)) :=
    (congrArg (Nat.add _) both.symm).trans ((tripleSum_add m _ _).symm.trans
      ((tripleSum_congr (fun x y z => overlap (same x y) (same y z))).trans
        ((tripleSum_add m _ _).trans ((congrArg (fun k => Nat.add k _) first).trans
          ((congrArg (Nat.add (n.mul n)) second).trans
            ((Nat.two_mul (n.mul n)).symm.trans
              (congrArg (Nat.mul 2) (Nat.pow_two n).symm)))))))
  (Nat.add_sub_cancel _ n).symm.trans (congrArg (fun k => Nat.sub k n) total)

/-! ### The two bounds -/

/-- Let `Q` lift `q` and `R` lift `Q`, both compatibly and separating fibers, and let
`N = 2 ^ m`. The agreement count of `R` is at least twice that of `Q` plus
`32 * (2 * N ^ 2 - N)` and at most six times that of `Q`. -/
theorem agreementCount_succ_bounds {m : Nat} {q : FixedWord m → FixedWord m}
    {Q : FixedWord m.succ → FixedWord m.succ}
    {R : FixedWord m.succ.succ → FixedWord m.succ.succ}
    (h : Compatible q Q) (h' : Compatible Q R) (hQ : SeparatesFibers Q)
    (hR : SeparatesFibers R) :
    And
      (Nat.le ((Nat.mul 2 (agreementCount Q)).add
          (Nat.mul 32 ((Nat.mul 2 (Nat.pow (Nat.pow 2 m) 2)).sub (Nat.pow 2 m))))
        (agreementCount R))
      (Nat.le (agreementCount R) (Nat.mul 6 (agreementCount Q))) :=
  have table : ∀ (s k : Bool) (n : Nat),
      (Eq s Bool.true → And (Eq k Bool.true) (Eq n 48)) → And (Nat.le 16 n) (Nat.le n 48) →
      And (Nat.le ((Nat.mul 2 (Nat.mul 8 (bitValue k))).add (Nat.mul 32 (bitValue s)))
          (countIf k n))
        (Nat.le (countIf k n) (Nat.mul 6 (Nat.mul 8 (bitValue k)))) := fun s k n =>
    Bool.rec (motive := fun s =>
        (Eq s Bool.true → And (Eq k Bool.true) (Eq n 48)) → And (Nat.le 16 n) (Nat.le n 48) →
        And (Nat.le ((Nat.mul 2 (Nat.mul 8 (bitValue k))).add (Nat.mul 32 (bitValue s)))
            (countIf k n))
          (Nat.le (countIf k n) (Nat.mul 6 (Nat.mul 8 (bitValue k)))))
      (fun _ range => Bool.rec (motive := fun k =>
          And (Nat.le ((Nat.mul 2 (Nat.mul 8 (bitValue k))).add
              (Nat.mul 32 (bitValue Bool.false))) (countIf k n))
            (Nat.le (countIf k n) (Nat.mul 6 (Nat.mul 8 (bitValue k)))))
        (And.intro (Nat.le_refl _) (Nat.le_refl _)) range k)
      (fun forced _ => Eq.subst (motive := fun k =>
          And (Nat.le ((Nat.mul 2 (Nat.mul 8 (bitValue k))).add
              (Nat.mul 32 (bitValue Bool.true))) (countIf k n))
            (Nat.le (countIf k n) (Nat.mul 6 (Nat.mul 8 (bitValue k)))))
        (forced rfl).left.symm
        (Eq.subst (motive := fun n => And (Nat.le 48 n) (Nat.le n 48)) (forced rfl).right.symm
          (And.intro (Nat.le_refl _) (Nat.le_refl _)))) s
  have local_bounds := fun x y z : FixedWord m =>
    table (repeats x y z) (liftAgrees q Q x y z) (blockOf R x y z) (repeat_facts q Q R x y z)
      (block_bounds _ _ _ _ _ _)
  have middle := agreementCount_lift h hQ
  have upper := agreementCount_two_lifts h hQ h' hR
  And.intro
    (Eq.subst (motive := fun k => Nat.le k (agreementCount R))
      ((tripleSum_add m _ _).trans
        ((congrArg (fun k => Nat.add k _) ((tripleSum_mul m 2 _).trans
            (congrArg (Nat.mul 2) middle.symm))).trans
          (congrArg (Nat.add (Nat.mul 2 (agreementCount Q))) ((tripleSum_mul m 32 _).trans
            (congrArg (Nat.mul 32) (repeats_count m))))))
      (Eq.subst (motive := Nat.le _) upper.symm
        (tripleSum_le (fun x y z => (local_bounds x y z).left))))
    (Eq.subst (motive := Nat.le (agreementCount R))
      ((tripleSum_mul m 6 _).trans (congrArg (Nat.mul 6) middle.symm))
      (Eq.subst (motive := fun k => Nat.le k _) upper.symm
        (tripleSum_le (fun x y z => (local_bounds x y z).right))))

end Omega.HeapAgreement
