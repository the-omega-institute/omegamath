/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.QuadraticExt.Polynomial
public import OmegaInit.Data.List.Basic

/-!
Omega original.

A list of positive multiplicities is compared with the sum of its squares. The threshold two above
the total is sharp.
-/

noncomputable section

@[expose] public section

namespace Omega.SquareMultiplicity

/-- The sum of a list of natural numbers. -/
def total (l : List Nat) : Nat := List.rec 0 (fun m _ rest => m.add rest) l

/-- The sum of the squares of a list of natural numbers. -/
def squares (l : List Nat) : Nat := List.rec 0 (fun m _ rest => (m.mul m).add rest) l

/-- Twice the number of pairs of equal occurrences: the sum of `m(m-1)` for the list with entries
one smaller, so that an entry `k` stands for the multiplicity `k+1`. -/
def excess (l : List Nat) : Nat := List.rec 0 (fun k _ rest => (k.succ.mul k).add rest) l

/-- The multiplicities `k+1` for the entries `k` of a list. -/
def positive (l : List Nat) : List Nat := List.rec .nil (fun k _ rest => .cons k.succ rest) l

/-- The sum of the squares of positive multiplicities is their total plus twice the number of pairs
of equal occurrences. -/
theorem squares_eq (l : List Nat) :
    Eq (squares (positive l)) ((total (positive l)).add (excess l)) :=
  List.rec (motive := fun l => Eq (squares (positive l)) ((total (positive l)).add (excess l))) rfl
    (fun k l ih => (congrArg ((k.succ.mul k).add k.succ).add ih).trans
      ((congrArg (fun t => Nat.add t ((total (positive l)).add (excess l)))
        (Nat.add_comm (k.succ.mul k) k.succ)).trans
          (Nat.add_add_add_comm k.succ (k.succ.mul k) (total (positive l)) (excess l)))) l

/-- Every entry of the list is zero. -/
def AllZero (l : List Nat) : Prop := List.rec True (fun k _ rest => And (Eq k 0) rest) l

private theorem excess_cases (l : List Nat) :
    Or (And (AllZero l) (Eq (excess l) 0)) (And (Not (AllZero l)) (Nat.le 2 (excess l))) :=
  List.rec (motive := fun l =>
      Or (And (AllZero l) (Eq (excess l) 0)) (And (Not (AllZero l)) (Nat.le 2 (excess l))))
    (Or.inl ⟨True.intro, rfl⟩)
    (fun k l ih => Nat.casesOn (motive := fun k => Or
        (And (AllZero (.cons k l)) (Eq (excess (.cons k l)) 0))
        (And (Not (AllZero (.cons k l))) (Nat.le 2 (excess (.cons k l))))) k
      (ih.elim (fun h => Or.inl ⟨⟨rfl, h.left⟩, (Nat.zero_add _).trans h.right⟩)
        (fun h => Or.inr ⟨fun all => h.left all.right,
          Eq.subst (motive := Nat.le 2) (Nat.zero_add (excess l)).symm h.right⟩))
      (fun k => Or.inr ⟨fun all => Nat.succ_ne_zero k all.left,
        Nat.le_trans (Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k)))
          (Nat.le_add_left k.succ.succ (k.succ.succ.mul k)))
          (Nat.le_add_right (k.succ.succ.mul k.succ) (excess l))⟩)) l

/-- Positive multiplicities are all one exactly when the sum of their squares is less than their
total plus two. An entry `k` of the list stands for the multiplicity `k+1`. -/
theorem all_one_iff_squares_lt (l : List Nat) :
    Iff (AllZero l) (Nat.lt (squares (positive l)) ((total (positive l)).add 2)) :=
  Iff.intro
    (fun h => Eq.subst (motive := fun s => Nat.lt s ((total (positive l)).add 2))
      (squares_eq l).symm (Nat.add_lt_add_left ((excess_cases l).elim
        (fun g => Eq.subst (motive := fun e => Nat.lt e 2) g.right.symm
          (Nat.succ_le_succ (Nat.zero_le 1))) (fun g => False.elim (g.left h))) _))
    (fun h => (excess_cases l).elim (fun g => g.left) (fun g => False.elim (Nat.not_lt_of_ge
      (Eq.subst (motive := fun s => Nat.le ((total (positive l)).add 2) s) (squares_eq l).symm
        (Nat.add_le_add_left g.right _)) h)))

/-- One double multiplicity among otherwise simple ones attains the threshold: the sum of the
squares then equals the total plus two. -/
theorem squares_of_one_double (l : List Nat) (h : AllZero l) :
    Eq (squares (positive (.cons 1 l))) ((total (positive (.cons 1 l))).add 2) :=
  (squares_eq (.cons 1 l)).trans (congrArg (total (positive (.cons 1 l))).add
    ((excess_cases l).elim (fun g => congrArg (Nat.add 2) g.right)
      (fun g => False.elim (g.left h))))

end Omega.SquareMultiplicity
