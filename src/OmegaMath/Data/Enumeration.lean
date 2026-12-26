/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaInit.Data.Nat.Basic

/-!
Omega original.

Finite types given by an equality test and a list in which every element occurs exactly once.
-/

noncomputable section

@[expose] public section

namespace Omega

/-- A Boolean test for equality of the elements of a type. -/
structure EqTest (I : Type u) where
  same : I → I → Bool
  same_iff : ∀ i j, Iff (Eq (same i j) .true) (Eq i j)

/-- The number of entries of a list that pass a test. -/
def countTrue {I : Type u} (p : I → Bool) (xs : List I) : Nat :=
  List.rec (motive := fun _ => Nat) Nat.zero (fun x _ n => Bool.rec n n.succ (p x)) xs

/-- A finite type: an equality test and a list containing every element exactly once. -/
structure Enumeration (I : Type u) where
  test : EqTest I
  list : List I
  once : ∀ i, Eq (countTrue (test.same i) list) Nat.zero.succ

/-- A bit is false or true. -/
theorem bool_cases (b : Bool) : Or (Eq b .false) (Eq b .true) :=
  Bool.rec (motive := fun b => Or (Eq b Bool.false) (Eq b .true)) (Or.inl rfl) (Or.inr rfl) b

/-- Two bits are equal when one is true exactly when the other is. -/
theorem bool_eq_of_iff {a b : Bool} (h : Iff (Eq a .true) (Eq b .true)) : Eq a b :=
  (bool_cases a).elim
    (fun f => f.trans ((bool_cases b).elim (fun g => g.symm)
      (fun t => (Bool.ne_false_of_eq_true (h.mpr t) f).elim)))
    (fun t => t.trans (h.mp t).symm)

namespace EqTest

variable {I : Type u} (T : EqTest I)

/-- Every element passes the test against itself. -/
theorem self (i : I) : Eq (T.same i i) .true := (T.same_iff i i).mpr rfl

/-- The order of the two elements does not matter. -/
theorem comm (i j : I) : Eq (T.same i j) (T.same j i) :=
  bool_eq_of_iff (Iff.intro
    (fun h => (T.same_iff j i).mpr ((T.same_iff i j).mp h).symm)
    (fun h => (T.same_iff i j).mpr ((T.same_iff j i).mp h).symm))

/-- Any two equality tests on a type agree. -/
theorem agree (T T' : EqTest I) (i j : I) : Eq (T.same i j) (T'.same i j) :=
  bool_eq_of_iff ((T.same_iff i j).trans (T'.same_iff i j).symm)

include T in
/-- Two elements of a type with an equality test are equal or different. -/
theorem eq_or_ne (i j : I) : Or (Eq i j) (Not (Eq i j)) :=
  (bool_cases (T.same i j)).elim
    (fun f => Or.inr (fun h => Bool.ne_false_of_eq_true ((T.same_iff i j).mpr h) f))
    (fun t => Or.inl ((T.same_iff i j).mp t))

/-- Different elements fail the test. -/
theorem of_ne {i j : I} (h : Not (Eq i j)) : Eq (T.same i j) .false :=
  Bool.eq_false_of_ne_true (fun t => h ((T.same_iff i j).mp t))

end EqTest

/-- Tests that agree everywhere count the same number of entries. -/
theorem countTrue_congr {I : Type u} {p q : I → Bool} (h : ∀ i, Eq (p i) (q i)) (xs : List I) :
    Eq (countTrue p xs) (countTrue q xs) :=
  List.rec (motive := fun xs => Eq (countTrue p xs) (countTrue q xs)) rfl
    (fun x xs ih =>
      (congrArg (fun n : Nat => Bool.rec (motive := fun _ => Nat) n n.succ (p x)) ih).trans
        (congrArg (fun b => Bool.rec (motive := fun _ => Nat)
          (countTrue q xs) (countTrue q xs).succ b) (h x))) xs

end Omega
