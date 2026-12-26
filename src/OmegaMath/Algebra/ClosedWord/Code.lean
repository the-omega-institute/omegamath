/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.ClosedWord.Basic

/-!
Omega original.

Codes of vectors and words. A vector has the code `x₁ + 4 * x₂ + 16 * x₃` and a word `(a, b)`
has the code `64 * a + b`. Reading base-four digits inverts both codes, so the words are
exactly the numbers below `4096 = 64 * 64`.
-/

noncomputable section

@[expose] public section

namespace Omega.ClosedWord

/-- Append a base-four digit on the right of a number. -/
def pushDigit (d : F4) (n : Nat) : Nat := Nat.add (Nat.mul 4 n) d.code

/-- Add one to a number given by its last base-four digit and the remaining number. -/
def succDigit (p : Prod F4 Nat) : Prod F4 Nat :=
  F4.rec (motive := fun _ => Prod F4 Nat)
    ⟨.one, p.snd⟩ ⟨.two, p.snd⟩ ⟨.three, p.snd⟩ ⟨.zero, Nat.succ p.snd⟩ p.fst

/-- The last base-four digit of a number and the remaining number. -/
def popDigit (n : Nat) : Prod F4 Nat :=
  Nat.rec (motive := fun _ => Prod F4 Nat) ⟨.zero, .zero⟩ (fun _ => succDigit) n

/-- Removing an appended digit returns the digit and the number. -/
theorem popDigit_pushDigit (d : F4) (n : Nat) : Eq (popDigit (pushDigit d n)) ⟨d, n⟩ :=
  have base : Eq (popDigit (Nat.mul 4 n)) ⟨.zero, n⟩ :=
    Nat.rec (motive := fun n => Eq (popDigit (Nat.mul 4 n)) ⟨.zero, n⟩) rfl
      (fun _ ih => congrArg (fun p => succDigit (succDigit (succDigit (succDigit p)))) ih) n
  F4.rec (motive := fun d => Eq (popDigit (pushDigit d n)) ⟨d, n⟩) base
    (congrArg succDigit base) (congrArg (fun p => succDigit (succDigit p)) base)
    (congrArg (fun p => succDigit (succDigit (succDigit p))) base) d

/-- Every number is recovered from its last digit and the remaining number. -/
theorem pushDigit_popDigit (n : Nat) :
    Eq (pushDigit (popDigit n).fst (popDigit n).snd) n :=
  have advance (p : Prod F4 Nat) :
      Eq (pushDigit (succDigit p).fst (succDigit p).snd) (Nat.succ (pushDigit p.fst p.snd)) :=
    F4.rec (motive := fun d => Eq (pushDigit (succDigit ⟨d, p.snd⟩).fst
      (succDigit ⟨d, p.snd⟩).snd)
      (Nat.succ (pushDigit d p.snd))) rfl rfl rfl rfl p.fst
  Nat.rec (motive := fun n => Eq (pushDigit (popDigit n).fst (popDigit n).snd) n) rfl
    (fun n ih => (advance (popDigit n)).trans (congrArg Nat.succ ih)) n

/-- Appending digits is injective in the digit and in the number. -/
theorem pushDigit_injective {d e : F4} {n m : Nat} (h : Eq (pushDigit d n) (pushDigit e m)) :
    And (Eq d e) (Eq n m) :=
  have same := (popDigit_pushDigit d n).symm.trans
    ((congrArg popDigit h).trans (popDigit_pushDigit e m))
  And.intro (congrArg Prod.fst same) (congrArg Prod.snd same)

/-- A number with an appended digit is below `4 * m` exactly when the number is below `m`. -/
theorem pushDigit_lt_iff (d : F4) (n m : Nat) :
    Iff (Nat.lt (pushDigit d n) (Nat.mul 4 m)) (Nat.lt n m) :=
  have small : Nat.lt d.code 4 :=
    F4.rec (motive := fun d => Nat.lt (F4.code d) 4)
      (Nat.le_add_right 1 3) (Nat.le_add_right 2 2) (Nat.le_add_right 3 1) (Nat.le_refl 4) d
  Iff.intro
    (fun h => Or.elim (Nat.lt_or_ge n m) (fun lt => lt) (fun ge =>
      False.elim (Nat.lt_irrefl _ (Nat.le_trans h
        (Nat.le_trans (Nat.mul_le_mul_left 4 ge) (Nat.le_add_right _ d.code))))))
    (fun h => Nat.le_trans (Nat.add_le_add_left small (Nat.mul 4 n))
      (Nat.mul_le_mul_left 4 h))

namespace Point

/-- The code `x₁ + 4 * x₂ + 16 * x₃` of a vector. -/
def code (x : Point) : Nat :=
  Nat.add (Nat.add x.first.code (Nat.mul 4 x.second.code)) (Nat.mul 16 x.third.code)

/-- Append the three digits of a vector to a number. -/
def push (x : Point) (n : Nat) : Nat :=
  pushDigit x.first (pushDigit x.second (pushDigit x.third n))

/-- Appending the three digits of a vector adds its code to `64` times the number. -/
theorem push_eq (x : Point) (n : Nat) : Eq (x.push n) (Nat.add (Nat.mul 64 n) x.code) :=
  let a := x.first.code
  let b := x.second.code
  let c := x.third.code
  have inner : Eq (Nat.mul 4 (Nat.add (Nat.mul 4 n) c)) (Nat.add (Nat.mul 16 n) (Nat.mul 4 c)) :=
    (Nat.mul_add 4 (Nat.mul 4 n) c).trans
      (congrArg (fun t => Nat.add t (Nat.mul 4 c)) (Nat.mul_assoc 4 4 n).symm)
  have outer : Eq (Nat.mul 4 (Nat.add (Nat.mul 4 (Nat.add (Nat.mul 4 n) c)) b))
      (Nat.add (Nat.add (Nat.mul 64 n) (Nat.mul 16 c)) (Nat.mul 4 b)) :=
    (Nat.mul_add 4 _ b).trans (congrArg (fun t => Nat.add t (Nat.mul 4 b))
      ((congrArg (Nat.mul 4) inner).trans ((Nat.mul_add 4 (Nat.mul 16 n) (Nat.mul 4 c)).trans
        (Eq.map₂ Nat.add (Nat.mul_assoc 4 16 n).symm (Nat.mul_assoc 4 4 c).symm))))
  (congrArg (fun t => Nat.add t a) outer).trans
    ((Nat.add_assoc _ (Nat.mul 4 b) a).trans
      ((Nat.add_assoc (Nat.mul 64 n) (Nat.mul 16 c) (Nat.add (Nat.mul 4 b) a)).trans
        (congrArg (Nat.add (Nat.mul 64 n))
          ((Nat.add_comm (Nat.mul 16 c) (Nat.add (Nat.mul 4 b) a)).trans
            (congrArg (fun t => Nat.add t (Nat.mul 16 c)) (Nat.add_comm (Nat.mul 4 b) a))))))

/-- The digits of a vector and the number before them are determined by the result. -/
theorem push_injective {x y : Point} {n m : Nat} (h : Eq (x.push n) (y.push m)) :
    And (Eq x y) (Eq n m) :=
  have h₁ := pushDigit_injective h
  have h₂ := pushDigit_injective h₁.right
  have h₃ := pushDigit_injective h₂.right
  And.intro (ext (Axis.rec h₁.left h₂.left h₃.left)) h₃.right

/-- Appending three digits to a number gives less than `64 * m` exactly when the number is
less than `m`. -/
theorem push_lt_iff (x : Point) (n m : Nat) :
    Iff (Nat.lt (x.push n) (Nat.mul 64 m)) (Nat.lt n m) :=
  have scale : Eq (Nat.mul 4 (Nat.mul 4 (Nat.mul 4 m))) (Nat.mul 64 m) :=
    (congrArg (Nat.mul 4) (Nat.mul_assoc 4 4 m).symm).trans (Nat.mul_assoc 4 16 m).symm
  Eq.subst (motive := fun t => Iff (Nat.lt (x.push n) t) (Nat.lt n m)) scale
    ((pushDigit_lt_iff x.first _ _).trans
      ((pushDigit_lt_iff x.second _ _).trans (pushDigit_lt_iff x.third n m)))

/-- Every number is obtained by appending three digits to some number. -/
theorem exists_push (n : Nat) : Exists fun x : Point => Exists fun m : Nat => Eq (x.push m) n :=
  let p := popDigit n
  let q := popDigit p.snd
  let r := popDigit q.snd
  Exists.intro (mk p.fst q.fst r.fst) (Exists.intro r.snd
    ((congrArg (fun t => pushDigit p.fst (pushDigit q.fst t)) (pushDigit_popDigit q.snd)).trans
      ((congrArg (pushDigit p.fst) (pushDigit_popDigit p.snd)).trans (pushDigit_popDigit n))))

private theorem push_zero (x : Point) : Eq (x.push .zero) x.code :=
  (push_eq x .zero).trans (Nat.zero_add x.code)

/-- Two vectors have the same code exactly when they are equal. -/
theorem code_eq_iff (x y : Point) : Iff (Eq x.code y.code) (Eq x y) :=
  Iff.intro
    (fun h => (push_injective ((push_zero x).trans (h.trans (push_zero y).symm))).left)
    (congrArg code)

/-- The codes of vectors are exactly the numbers below `64`. -/
theorem exists_code_iff (n : Nat) : Iff (Exists fun x : Point => Eq x.code n) (Nat.lt n 64) :=
  Iff.intro
    (Exists.rec (fun x h => Eq.subst (motive := fun t => Nat.lt t 64) h
      (Eq.subst (motive := fun t => Nat.lt t 64) (push_zero x)
        ((push_lt_iff x .zero 1).mpr (Nat.le_refl 1)))))
    (fun small => Exists.rec (fun x => Exists.rec (fun m h =>
      have low : Nat.lt m 1 := (push_lt_iff x m 1).mp
        (Eq.subst (motive := fun t => Nat.lt t 64) h.symm small)
      have zero : Eq m .zero := Nat.le_antisymm (Nat.le_of_succ_le_succ low) (Nat.zero_le m)
      Exists.intro x ((push_zero x).symm.trans ((congrArg x.push zero).symm.trans h))))
      (exists_push n))

/-- The all-one vector has code `21`. -/
theorem code_one : Eq one.code 21 := rfl

end Point

namespace Word

/-- The code `64 * a + b` of the word `(a, b)`. -/
def code (P : Word) : Nat := Nat.add (Nat.mul 64 P.mult.code) P.shift.code

/-- Two words have the same code exactly when they are equal. -/
theorem code_eq_iff (P Q : Word) : Iff (Eq P.code Q.code) (Eq P Q) :=
  Iff.intro
    (fun h =>
      have parts := Point.push_injective ((Point.push_eq P.shift P.mult.code).trans
        (h.trans (Point.push_eq Q.shift Q.mult.code).symm))
      Eq.map₂ mk ((Point.code_eq_iff P.mult Q.mult).mp parts.right) parts.left)
    (congrArg code)

/-- The codes of words are exactly the numbers below `64 * 64 = 4096`. -/
theorem exists_code_iff (n : Nat) :
    Iff (Exists fun P : Word => Eq P.code n) (Nat.lt n (Nat.mul 64 64)) :=
  Iff.intro
    (Exists.rec (fun P h =>
      have small : Nat.lt P.mult.code 64 :=
        (Point.exists_code_iff P.mult.code).mp (Exists.intro P.mult rfl)
      Eq.subst (motive := fun t => Nat.lt t (Nat.mul 64 64))
        ((Point.push_eq P.shift P.mult.code).trans h)
        ((Point.push_lt_iff P.shift P.mult.code 64).mpr small)))
    (fun small => Exists.rec (fun b => Exists.rec (fun m h =>
      have high : Nat.lt m 64 := (Point.push_lt_iff b m 64).mp
        (Eq.subst (motive := fun t => Nat.lt t (Nat.mul 64 64)) h.symm small)
      Exists.rec (fun a ha => Exists.intro (mk a b)
        ((Point.push_eq b a.code).symm.trans ((congrArg b.push ha).trans h)))
        ((Point.exists_code_iff m).mpr high)))
      (Point.exists_push n))

/-- The identity word has code `1344`. -/
theorem code_unit : Eq unit.code 1344 := rfl

end Word
end Omega.ClosedWord
