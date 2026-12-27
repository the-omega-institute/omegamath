/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Combinatorics.HeapAgreement.Bounds

/-!
Omega original.

Labelings of words of width two and three, and the bound `8 * 6 ^ m` for a tower of compatible
labelings that separates one antipodal pair of two-bit words.
-/

noncomputable section

@[expose] public section

namespace Omega.HeapAgreement

open FixedWord

/-- The word of width two with highest bit `a` and lowest bit `b`; it writes `2 a + b`. -/
def word₂ (a b : Bool) : FixedWord 2 := cons a (cons b empty)

/-- The function on two-bit words with the given values at `0`, `1`, `2`, `3`. -/
def table₄ {A : Type} (a b c d : A) (x : FixedWord 2) : A :=
  Bool.rec (motive := fun _ => A)
    (Bool.rec (motive := fun _ => A) a b (top (low x)))
    (Bool.rec (motive := fun _ => A) c d (top (low x))) (top x)

/-- Every function on two-bit words is read from its four values. -/
theorem table₄_eq {A : Type} (f : FixedWord 2 → A) (x : FixedWord 2) :
    Eq (f x) (table₄ (f (word₂ Bool.false Bool.false)) (f (word₂ Bool.false Bool.true))
      (f (word₂ Bool.true Bool.false)) (f (word₂ Bool.true Bool.true)) x) :=
  Bool.rec (motive := fun a => ∀ b, Eq (f (word₂ a b))
      (table₄ (f (word₂ Bool.false Bool.false)) (f (word₂ Bool.false Bool.true))
        (f (word₂ Bool.true Bool.false)) (f (word₂ Bool.true Bool.true)) (word₂ a b)))
    (Bool.rec rfl rfl) (Bool.rec rfl rfl) (top x) (top (low x))

private theorem fourXor_congr {m : Nat} {f g : FixedWord m → Bool} (h : ∀ x, Eq (f x) (g x))
    (x y z : FixedWord m) : Eq (fourXor f x y z) (fourXor g x y z) :=
  (congrArg (fun u => bitXor (bitXor (bitXor u _) _) _) (h x)).trans
    ((congrArg (fun u => bitXor (bitXor (bitXor _ u) _) _) (h y)).trans
      ((congrArg (fun u => bitXor (bitXor _ u) _) (h z)).trans
        (congrArg (bitXor _) (h (heap x y z)))))

/-! ### The four patterns of a triple of two-bit words -/

/-- Whether the word `u` occurs an odd number of times among `x`, `y`, `z` and `x - y + z`. -/
def occursOdd (u x y z : FixedWord 2) : Bool := fourXor (same u) x y z

/-- Choose among four bits by the values of two bits. -/
def choose (neither zeroOnly oneOnly both u v : Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) neither oneOnly v)
    (Bool.rec (motive := fun _ => Bool) zeroOnly both v) u

/-- Choose by whether `0` and `1` occur an odd number of times; `2` and `3` occur with the same
parities as `0` and `1`. -/
def byPattern (neither zeroOnly oneOnly both : Bool) (x y z : FixedWord 2) : Bool :=
  choose neither zeroOnly oneOnly both (occursOdd (word₂ Bool.false Bool.false) x y z)
    (occursOdd (word₂ Bool.false Bool.true) x y z)

private def first₂ {m : Nat} (w : FixedWord m.succ.succ) : FixedWord 2 :=
  word₂ (top w) (top (low w))

private def rest₂ {m : Nat} (w : FixedWord m.succ.succ) : FixedWord m := low (low w)

private def join₂ {m : Nat} (u : FixedWord 2) (w : FixedWord m) : FixedWord m.succ.succ :=
  cons (top u) (cons (top (low u)) w)

private theorem switch_pattern (a b c d : Bool) (x y z : FixedWord 2) :
    Eq (fourXor (table₄ a b c d) x y z)
      (byPattern Bool.false (bitXor a c) (bitXor b d) (bitXor (bitXor a c) (bitXor b d)) x y z) :=
  eq_of_not_xor (all_apply 10 (p := fun w =>
    let u := first₂ w
    let v := first₂ (rest₂ w)
    let w2 := rest₂ (rest₂ w)
    let x := first₂ w2
    let y := first₂ (rest₂ w2)
    let z := first₂ (rest₂ (rest₂ w2))
    let a := top u
    let b := top (low u)
    let c := top v
    let d := top (low v)
    Bool.not (bitXor (fourXor (table₄ a b c d) x y z)
      (byPattern Bool.false (bitXor a c) (bitXor b d)
        (bitXor (bitXor a c) (bitXor b d)) x y z))) rfl
    (join₂ (word₂ a b) (join₂ (word₂ c d) (join₂ x (join₂ y (join₂ z empty))))))

/-- The exclusive or of a bit over the four words of a triple, read from its four values. -/
theorem fourXor_width_two (f : FixedWord 2 → Bool) (x y z : FixedWord 2) :
    let even := bitXor (f (word₂ Bool.false Bool.false)) (f (word₂ Bool.true Bool.false))
    let odd := bitXor (f (word₂ Bool.false Bool.true)) (f (word₂ Bool.true Bool.true))
    Eq (fourXor f x y z) (byPattern Bool.false even odd (bitXor even odd) x y z) :=
  (fourXor_congr (table₄_eq f) x y z).trans (switch_pattern _ _ _ _ x y z)

private theorem same_by_bits (a b c d : FixedWord 2) :
    Eq (same d (FixedWord.xor (FixedWord.xor a b) c))
      (Bool.and
        (Bool.not (bitXor (bitXor (bitXor (top (low a)) (top (low b))) (top (low c)))
          (top (low d))))
        (Bool.not (bitXor (bitXor (bitXor (top a) (top b)) (top c)) (top d)))) :=
  eq_of_not_xor (all_apply 8 (p := fun w =>
    let a := first₂ w
    let b := first₂ (rest₂ w)
    let c := first₂ (rest₂ (rest₂ w))
    let d := first₂ (rest₂ (rest₂ (rest₂ w)))
    Bool.not (bitXor (same d (FixedWord.xor (FixedWord.xor a b) c))
      (Bool.and
        (Bool.not (bitXor (bitXor (bitXor (top (low a)) (top (low b))) (top (low c)))
          (top (low d))))
        (Bool.not (bitXor (bitXor (bitXor (top a) (top b)) (top c)) (top d)))))) rfl
    (join₂ a (join₂ b (join₂ c (join₂ d empty)))))

private theorem both_bits (a b c d : FixedWord 2) (u v : Bool) :
    let chosen (bit : FixedWord 2 → Bool) : Bool :=
      choose Bool.false (bitXor (bit a) (bit c)) (bitXor (bit b) (bit d))
        (bitXor (bitXor (bit a) (bit c)) (bitXor (bit b) (bit d))) u v
    Eq (Bool.and (Bool.not (chosen (fun x => top (low x)))) (Bool.not (chosen top)))
      (choose Bool.true (same a c) (same b d) (same d (FixedWord.xor (FixedWord.xor a b) c))
        u v) :=
  eq_of_not_xor (all_apply 10 (p := fun w =>
    let u := top w
    let v := top (low w)
    let w1 := rest₂ w
    let a := first₂ w1
    let b := first₂ (rest₂ w1)
    let c := first₂ (rest₂ (rest₂ w1))
    let d := first₂ (rest₂ (rest₂ (rest₂ w1)))
    let chosen (bit : FixedWord 2 → Bool) : Bool :=
      choose Bool.false (bitXor (bit a) (bit c)) (bitXor (bit b) (bit d))
        (bitXor (bitXor (bit a) (bit c)) (bitXor (bit b) (bit d))) u v
    Bool.not (bitXor
      (Bool.and (Bool.not (chosen (fun x => top (low x)))) (Bool.not (chosen top)))
      (choose Bool.true (same a c) (same b d) (same d (FixedWord.xor (FixedWord.xor a b) c))
        u v))) rfl
    (cons u (cons v (join₂ a (join₂ b (join₂ c (join₂ d empty)))))))

/-- Whether a triple of two-bit words agrees depends on its pattern and on three comparisons of
the four labels. -/
theorem agrees_width_two (q : FixedWord 2 → FixedWord 2) (x y z : FixedWord 2) :
    let a := q (word₂ Bool.false Bool.false)
    let b := q (word₂ Bool.false Bool.true)
    let c := q (word₂ Bool.true Bool.false)
    let d := q (word₂ Bool.true Bool.true)
    Eq (agrees q x y z)
      (byPattern Bool.true (same a c) (same b d)
        (same d (FixedWord.xor (FixedWord.xor a b) c)) x y z) :=
  (same_by_bits (q x) (q y) (q z) (q (heap x y z))).trans
    ((congrArg (fun k => Bool.and (Bool.not k) _)
      (fourXor_width_two (fun x => top (low (q x))) x y z)).trans
      ((congrArg (fun k => Bool.and _ (Bool.not k))
        (fourXor_width_two (fun x => top (q x)) x y z)).trans
        (both_bits (q (word₂ Bool.false Bool.false)) (q (word₂ Bool.false Bool.true))
          (q (word₂ Bool.true Bool.false)) (q (word₂ Bool.true Bool.true))
          (occursOdd (word₂ Bool.false Bool.false) x y z)
          (occursOdd (word₂ Bool.false Bool.true) x y z))))

/-- The agreement count of a labeling of two-bit words with labels `a`, `b`, `c`, `d`, in terms
of whether `a = c`, `b = d` and `d = a xor b xor c`. -/
def fourScore (even odd total : Bool) : Nat :=
  tripleSum 2 (fun x y z => bitValue (byPattern Bool.true even odd total x y z))

/-- The count of a two-bit labeling depends only on whether each antipodal pair shares its label
and whether the four labels have exclusive or zero. -/
theorem agreementCount_width_two (q : FixedWord 2 → FixedWord 2) :
    Eq (agreementCount q)
      (fourScore (same (q (word₂ Bool.false Bool.false)) (q (word₂ Bool.true Bool.false)))
        (same (q (word₂ Bool.false Bool.true)) (q (word₂ Bool.true Bool.true)))
        (same (q (word₂ Bool.true Bool.true))
          (FixedWord.xor (FixedWord.xor (q (word₂ Bool.false Bool.false))
            (q (word₂ Bool.false Bool.true))) (q (word₂ Bool.true Bool.false))))) :=
  tripleSum_congr (fun x y z => congrArg bitValue (agrees_width_two q x y z))

/-- The number `32`, plus `8` for each of the first two bits, plus `16` for the third. -/
def scoreFormula (even odd total : Bool) : Nat :=
  ((Nat.add 32 (Nat.mul 8 (bitValue even))).add (Nat.mul 8 (bitValue odd))).add
    (Nat.mul 16 (bitValue total))

/-- The four-label score is `32`, plus `8` for each antipodal pair with equal labels, plus `16`
when the four labels have exclusive or zero. -/
theorem fourScore_eq (even odd total : Bool) :
    Eq (fourScore even odd total) (scoreFormula even odd total) :=
  Nat.eq_of_beq_eq_true (all_apply 3 (p := fun w => Nat.beq
    (fourScore (top w) (top (low w)) (top (low (low w))))
    (scoreFormula (top w) (top (low w)) (top (low (low w)))))
    rfl (cons even (cons odd (cons total empty))))

/-- A labeling of two-bit words that separates one antipodal pair agrees on at most `48`
triples. -/
theorem agreementCount_width_two_le (q : FixedWord 2 → FixedWord 2)
    (h : Or (Not (Eq (q (word₂ Bool.false Bool.false)) (q (word₂ Bool.true Bool.false))))
      (Not (Eq (q (word₂ Bool.false Bool.true)) (q (word₂ Bool.true Bool.true))))) :
    Nat.le (agreementCount q) 48 :=
  let a := q (word₂ Bool.false Bool.false)
  let b := q (word₂ Bool.false Bool.true)
  let c := q (word₂ Bool.true Bool.false)
  let d := q (word₂ Bool.true Bool.true)
  have checked : Eq (Bool.or (Bool.and (same a c) (same b d))
      (Nat.ble (fourScore (same a c) (same b d)
        (same d (FixedWord.xor (FixedWord.xor a b) c))) 48)) Bool.true :=
    all_apply 8 (p := fun w =>
      let a := first₂ w
      let b := first₂ (rest₂ w)
      let c := first₂ (rest₂ (rest₂ w))
      let d := first₂ (rest₂ (rest₂ (rest₂ w)))
      Bool.or (Bool.and (same a c) (same b d))
        (Nat.ble (fourScore (same a c) (same b d)
          (same d (FixedWord.xor (FixedWord.xor a b) c))) 48)) rfl
      (join₂ a (join₂ b (join₂ c (join₂ d empty))))
  have split : ∀ k s : Bool, Not (Eq k Bool.true) → Eq (Bool.or k s) Bool.true →
      Eq s Bool.true :=
    Bool.rec (motive := fun k => ∀ s : Bool, Not (Eq k Bool.true) →
        Eq (Bool.or k s) Bool.true → Eq s Bool.true)
      (fun _ _ h => h) (fun _ no _ => (no rfl).elim)
  have apart : Not (Eq (Bool.and (same a c) (same b d)) Bool.true) := fun both =>
    h.elim (fun no => no ((same_iff a c).mp (both_of_and both).left))
      (fun no => no ((same_iff b d).mp (both_of_and both).right))
  Eq.subst (motive := fun n => Nat.le n 48) (agreementCount_width_two q).symm
    (Nat.le_of_ble_eq_true (split _ _ apart checked))

private def partTerm (s t p u v w : Bool) : Nat :=
  countIf (Bool.and (Bool.not (bitXor s u)) (Bool.not (bitXor t v)))
    (Nat.mul 8 (bitValue (Bool.not (bitXor p w))))

/-- Eight times the number of triples of two-bit words with the pattern `u`, `v` that pass the
bit `w` upwards. -/
private def patternPart (u v w : Bool) : Nat :=
  tripleSum 2 (fun x y z => partTerm (occursOdd (word₂ Bool.false Bool.false) x y z)
    (occursOdd (word₂ Bool.false Bool.true) x y z) (passed x y z) u v w)

private theorem patternPart_values :
    And (Eq (patternPart Bool.false Bool.false Bool.false) 224)
      (And (∀ w, Eq (patternPart Bool.true Bool.false w) 32)
        (And (∀ w, Eq (patternPart Bool.false Bool.true w) 32)
          (∀ w, Eq (patternPart Bool.true Bool.true w) 64))) :=
  And.intro (Nat.eq_of_beq_eq_true rfl)
    (And.intro (Bool.rec (Nat.eq_of_beq_eq_true rfl) (Nat.eq_of_beq_eq_true rfl))
      (And.intro (Bool.rec (Nat.eq_of_beq_eq_true rfl) (Nat.eq_of_beq_eq_true rfl))
        (Bool.rec (Nat.eq_of_beq_eq_true rfl) (Nat.eq_of_beq_eq_true rfl))))

private def fourParts (even odd total : Bool) (a b c d : Nat) : Nat :=
  ((countIf Bool.true a).add (countIf even b)).add ((countIf odd c).add (countIf total d))

private theorem split_pattern (even odd total u v s t p : Bool) :
    Eq (Nat.mul 8 (bitValue (Bool.and (choose Bool.true even odd total s t)
        (Bool.not (bitXor p (choose Bool.false u v (bitXor u v) s t))))))
      (fourParts even odd total (partTerm s t p Bool.false Bool.false Bool.false)
        (partTerm s t p Bool.true Bool.false u) (partTerm s t p Bool.false Bool.true v)
        (partTerm s t p Bool.true Bool.true (bitXor u v))) :=
  Nat.eq_of_beq_eq_true (all_apply 8 (p := fun w =>
    let even := top w
    let odd := top (low w)
    let w1 := low (low w)
    let total := top w1
    let u := top (low w1)
    let w2 := low (low w1)
    let v := top w2
    let s := top (low w2)
    let w3 := low (low w2)
    let t := top w3
    let p := top (low w3)
    Nat.beq (Nat.mul 8 (bitValue (Bool.and (choose Bool.true even odd total s t)
        (Bool.not (bitXor p (choose Bool.false u v (bitXor u v) s t))))))
      (fourParts even odd total (partTerm s t p Bool.false Bool.false Bool.false)
        (partTerm s t p Bool.true Bool.false u) (partTerm s t p Bool.false Bool.true v)
        (partTerm s t p Bool.true Bool.true (bitXor u v)))) rfl
    (cons even (cons odd (cons total (cons u (cons v (cons s (cons t (cons p empty)))))))))

private theorem sum_countIf {m : Nat} (k : Bool)
    (f : FixedWord m → FixedWord m → FixedWord m → Nat) :
    Eq (tripleSum m (fun x y z => countIf k (f x y z))) (countIf k (tripleSum m f)) :=
  Bool.rec (motive := fun k =>
      Eq (tripleSum m (fun x y z => countIf k (f x y z))) (countIf k (tripleSum m f)))
    ((tripleSum_mul m 0 (fun _ _ _ => 0)).trans (Nat.zero_mul _)) rfl k

private theorem sum_fourParts {m : Nat} (even odd total : Bool)
    (a b c d : FixedWord m → FixedWord m → FixedWord m → Nat) :
    Eq (tripleSum m (fun x y z =>
        fourParts even odd total (a x y z) (b x y z) (c x y z) (d x y z)))
      (fourParts even odd total (tripleSum m a) (tripleSum m b) (tripleSum m c)
        (tripleSum m d)) :=
  have join : ∀ {i j k l : Nat}, Eq i j → Eq k l → Eq (i.add k) (j.add l) :=
    fun h g => (congrArg (fun n => Nat.add n _) h).trans (congrArg (Nat.add _) g)
  (tripleSum_add m _ _).trans (join
    ((tripleSum_add m _ _).trans (join (sum_countIf Bool.true a) (sum_countIf even b)))
    ((tripleSum_add m _ _).trans (join (sum_countIf odd c) (sum_countIf total d))))

/-- A compatible separating lift of any labeling of two-bit words has four times its agreement
count plus `96`. -/
theorem agreementCount_width_three {q : FixedWord 2 → FixedWord 2}
    {Q : FixedWord 3 → FixedWord 3} (h : Compatible q Q) (sep : SeparatesFibers Q) :
    Eq (agreementCount Q) ((Nat.mul 4 (agreementCount q)).add 96) :=
  let f := switch Q
  let u := bitXor (f (word₂ Bool.false Bool.false)) (f (word₂ Bool.true Bool.false))
  let v := bitXor (f (word₂ Bool.false Bool.true)) (f (word₂ Bool.true Bool.true))
  let a := q (word₂ Bool.false Bool.false)
  let b := q (word₂ Bool.false Bool.true)
  let c := q (word₂ Bool.true Bool.false)
  let d := q (word₂ Bool.true Bool.true)
  let total := same d (FixedWord.xor (FixedWord.xor a b) c)
  let zero (x y z : FixedWord 2) := occursOdd (word₂ Bool.false Bool.false) x y z
  let one (x y z : FixedWord 2) := occursOdd (word₂ Bool.false Bool.true) x y z
  have counted : ∀ even odd total : Bool,
      Eq (tripleSum 2 (fun x y z => Nat.mul 8 (bitValue (Bool.and
          (byPattern Bool.true even odd total x y z)
          (Bool.not (bitXor (passed x y z) (byPattern Bool.false u v (bitXor u v) x y z)))))))
        ((Nat.mul 4 (fourScore even odd total)).add 96) := fun even odd total =>
    (tripleSum_congr (fun x y z =>
      split_pattern even odd total u v (zero x y z) (one x y z) (passed x y z))).trans
      ((sum_fourParts even odd total _ _ _ _).trans
        ((congrArg (fun n => fourParts even odd total n _ _ _) patternPart_values.left).trans
          ((congrArg (fun n => fourParts even odd total _ n _ _)
              (patternPart_values.right.left u)).trans
            ((congrArg (fun n => fourParts even odd total _ _ n _)
                (patternPart_values.right.right.left v)).trans
              ((congrArg (fun n => fourParts even odd total _ _ _ n)
                  (patternPart_values.right.right.right (bitXor u v))).trans
                ((Nat.eq_of_beq_eq_true (all_apply 3 (p := fun w =>
                  Nat.beq (fourParts (top w) (top (low w)) (top (low (low w))) 224 32 32 64)
                    ((Nat.mul 4 (scoreFormula (top w) (top (low w)) (top (low (low w))))).add 96))
                  rfl (cons even (cons odd (cons total empty))))).trans
                  (congrArg (fun n => (Nat.mul 4 n).add 96)
                    (fourScore_eq even odd total).symm)))))))
  (agreementCount_lift h sep).trans
    ((tripleSum_congr (fun x y z =>
      (congrArg (fun k => Nat.mul 8 (bitValue (Bool.and k
          (Bool.not (bitXor (passed x y z) (fourXor f x y z))))))
        (agrees_width_two q x y z)).trans
        (congrArg (fun k => Nat.mul 8 (bitValue (Bool.and
            (byPattern Bool.true (same a c) (same b d) total x y z)
            (Bool.not (bitXor (passed x y z) k)))))
          (fourXor_width_two f x y z)))).trans
      ((counted (same a c) (same b d) total).trans
        (congrArg (fun n => (Nat.mul 4 n).add 96) (agreementCount_width_two q).symm)))

/-! ### The tower -/

private theorem bitValue_le (a : Bool) : Nat.le (bitValue a) 1 :=
  Bool.rec (motive := fun a => Nat.le (bitValue a) 1) (Nat.zero_le 1) (Nat.le_refl 1) a

/-- Let labelings be given up to width `m + 1`. If one antipodal pair of two-bit words gets
different labels, and every step upwards from a width of at least two is a compatible lift that
separates fibers, then the labeling of width `m + 1` agrees on at most `8 * 6 ^ m` triples. -/
theorem agreementCount_prefix_le (m : Nat) :
    ∀ (q : (j : Nat) → Nat.le j m.succ → FixedWord j → FixedWord j),
    (∀ h : Nat.le 2 m.succ,
      Or (Not (Eq (q 2 h (word₂ Bool.false Bool.false)) (q 2 h (word₂ Bool.true Bool.false))))
        (Not (Eq (q 2 h (word₂ Bool.false Bool.true)) (q 2 h (word₂ Bool.true Bool.true))))) →
    (∀ (j : Nat) (hj : Nat.le j.succ m.succ), Nat.le 2 j →
      And (Compatible (q j (Nat.le_of_succ_le hj)) (q j.succ hj))
        (SeparatesFibers (q j.succ hj))) →
    Nat.le (agreementCount (q m.succ (Nat.le_refl m.succ))) (Nat.mul 8 (Nat.pow 6 m)) :=
  let Claim (m : Nat) : Prop :=
    ∀ (q : (j : Nat) → Nat.le j m.succ → FixedWord j → FixedWord j),
    (∀ h : Nat.le 2 m.succ,
      Or (Not (Eq (q 2 h (word₂ Bool.false Bool.false)) (q 2 h (word₂ Bool.true Bool.false))))
        (Not (Eq (q 2 h (word₂ Bool.false Bool.true)) (q 2 h (word₂ Bool.true Bool.true))))) →
    (∀ (j : Nat) (hj : Nat.le j.succ m.succ), Nat.le 2 j →
      And (Compatible (q j (Nat.le_of_succ_le hj)) (q j.succ hj))
        (SeparatesFibers (q j.succ hj))) →
    Nat.le (agreementCount (q m.succ (Nat.le_refl m.succ))) (Nat.mul 8 (Nat.pow 6 m))
  have width_one : Claim 0 := fun q _ _ =>
    tripleSum_le (m := 1) (g := fun _ _ _ => 1)
      (fun x y z => bitValue_le (agrees (q 1 (Nat.le_refl 1)) x y z))
  have width_two : Claim 1 := fun q base _ =>
    agreementCount_width_two_le (q 2 (Nat.le_refl 2)) (base (Nat.le_refl 2))
  have width_three : Claim 2 := fun _ base lifts =>
    have lift := lifts 2 (Nat.le_refl 3) (Nat.le_refl 2)
    have small := agreementCount_width_two_le _ (base (Nat.le_succ 2))
    Eq.subst (motive := fun n => Nat.le n 288)
      (agreementCount_width_three lift.left lift.right).symm
      (Nat.add_le_add_right (Nat.mul_le_mul_left 4 small) 96)
  have step : ∀ k, Claim (Nat.succ (Nat.succ k)) → Claim (Nat.succ (Nat.succ (Nat.succ k))) :=
    fun k ih q base lifts =>
      have wide : Nat.le 2 k.succ.succ := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))
      have lower := lifts k.succ.succ (Nat.le_succ _) wide
      have upper := lifts k.succ.succ.succ (Nat.le_refl _) (Nat.le_succ_of_le wide)
      have previous := ih (fun j hj => q j (Nat.le_succ_of_le hj))
        (fun h => base (Nat.le_succ_of_le h))
        (fun j hj large => lifts j (Nat.le_succ_of_le hj) large)
      Nat.le_trans
        (agreementCount_succ_bounds lower.left upper.left lower.right upper.right).right
        (Eq.subst (motive := Nat.le _)
          ((Nat.mul_left_comm 6 8 (Nat.pow 6 k.succ.succ)).trans
            (congrArg (Nat.mul 8) (Nat.mul_comm 6 (Nat.pow 6 k.succ.succ))))
          (Nat.mul_le_mul_left 6 previous))
  Nat.rec (motive := Claim) width_one
    (fun n ih => Nat.rec (motive := fun n => Claim n → Claim n.succ) (fun _ => width_two)
      (fun k _ => Nat.rec (motive := fun k => Claim (Nat.succ k) → Claim (Nat.succ (Nat.succ k)))
        (fun _ => width_three) (fun k _ => step k) k) n ih) m

end Omega.HeapAgreement
