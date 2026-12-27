/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Data.Enumeration
public import OmegaInit.Data.Nat.Basic

/-!
Omega original.

Finite cycles: a finite type with a successor and a predecessor that undo each other, all of whose
elements are reached from one of them. The numbers below `n + 1`, with the last followed by zero,
are the cycle with `n + 1` elements.
-/

noncomputable section

@[expose] public section

namespace Omega

/-- A finite type arranged in one cycle. -/
structure Cycle (I : Type u) where
  enum : Enumeration I
  base : I
  next : I → I
  prev : I → I
  next_prev : ∀ i, Eq (next (prev i)) i
  prev_next : ∀ i, Eq (prev (next i)) i
  induct : ∀ P : I → Prop, P base → (∀ i, P i → P (next i)) → ∀ i, P i

namespace Cycle

/-- An element is the predecessor of `i` exactly when `i` precedes its successor. -/
theorem prev_eq_iff {I : Type u} (C : Cycle I) (i j : I) :
    Iff (Eq (C.prev j) i) (Eq j (C.next i)) :=
  Iff.intro (fun h => (C.next_prev j).symm.trans (congrArg C.next h))
    (fun h => (congrArg C.prev h).trans (C.prev_next i))

/-! ## The cycle of the numbers below `n + 1` -/

/-- The equality test on the numbers below a bound. -/
def finTest (n : Nat) : EqTest (Fin n) where
  same := fun i j => Nat.beq i.val j.val
  same_iff := fun i _ => Iff.intro
    (fun h => Fin.eq_of_val_eq (Nat.eq_of_beq_eq_true h))
    (fun h => Eq.subst (motive := fun k : Fin n => Eq (Nat.beq i.val k.val) .true) h
      (Nat.beq_refl i.val))

/-- The numbers below `k`, as elements of the numbers below `n`, in decreasing order. -/
def below (n : Nat) (k : Nat) : Nat.le k n → List (Fin n) :=
  Nat.rec (motive := fun k => Nat.le k n → List (Fin n)) (fun _ => .nil)
    (fun k rest h => .cons ⟨k, h⟩ (rest (Nat.le_of_succ_le h))) k

/-- A number below `n` is listed once among the numbers below `k` when it is one of them, and never
otherwise. -/
theorem count_below (n : Nat) (i : Fin n) (k : Nat) (h : Nat.le k n) :
    And (Nat.lt i.val k → Eq (countTrue ((finTest n).same i) (below n k h)) Nat.zero.succ)
      (Nat.le k i.val → Eq (countTrue ((finTest n).same i) (below n k h)) Nat.zero) :=
  Nat.rec
    (motive := fun k => ∀ h : Nat.le k n,
      And (Nat.lt i.val k → Eq (countTrue ((finTest n).same i) (below n k h)) Nat.zero.succ)
        (Nat.le k i.val → Eq (countTrue ((finTest n).same i) (below n k h)) Nat.zero))
    (fun _ => And.intro (fun l => (Nat.not_lt_zero i.val l).elim) (fun _ => rfl))
    (fun k ih h =>
      have before := ih (Nat.le_of_succ_le h)
      (Bool.eq_false_or_eq_true (Nat.beq i.val k)).symm.elim
        (fun f => And.intro
          (fun l => (countTrue_cons_false (p := (finTest n).same i) (x := ⟨k, h⟩) f _).trans
            (before.left (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ l) (fun e =>
              Bool.ne_false_of_eq_true
                (Eq.subst (motive := fun k => Eq (Nat.beq i.val k) .true) e
                  (Nat.beq_refl i.val)) f))))
          (fun l => (countTrue_cons_false (p := (finTest n).same i) (x := ⟨k, h⟩) f _).trans
            (before.right (Nat.le_of_succ_le l))))
        (fun t =>
          have same : Eq i.val k := Nat.eq_of_beq_eq_true t
          And.intro
            (fun _ => (countTrue_cons_true (p := (finTest n).same i) (x := ⟨k, h⟩) t _).trans
              (congrArg Nat.succ (before.right
                (Eq.subst (motive := fun m => Nat.le k m) same.symm (Nat.le_refl k)))))
            (fun l => (Nat.lt_irrefl k
              (Eq.subst (motive := fun m => Nat.le k.succ m) same l)).elim)))
    k h

/-- The numbers below a bound form a finite type. -/
def finEnumeration (n : Nat) : Enumeration (Fin n) where
  test := finTest n
  list := below n n (Nat.le_refl n)
  once := fun i => (count_below n i n (Nat.le_refl n)).left i.isLt

private theorem lt_last {n : Nat} (i : Fin n.succ) (h : Eq (Nat.beq i.val n) .false) :
    Nat.lt i.val n :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) (fun e => Bool.ne_false_of_eq_true
    (Eq.subst (motive := fun m => Eq (Nat.beq i.val m) .true) e (Nat.beq_refl i.val)) h)

/-- The value of the next number: zero after the last number, and one more otherwise. -/
def nextValue (n m : Nat) : Nat := Bool.rec (motive := fun _ => Nat) m.succ Nat.zero (Nat.beq m n)

/-- The last number is followed by zero, and every other number by its successor. -/
theorem nextValue_cases {n : Nat} (i : Fin n.succ) :
    Or (And (Eq i.val n) (Eq (nextValue n i.val) Nat.zero))
      (And (Nat.lt i.val n) (Eq (nextValue n i.val) i.val.succ)) :=
  (Bool.eq_false_or_eq_true (Nat.beq i.val n)).symm.elim
    (fun f => Or.inr (And.intro (lt_last i f)
      (congrArg (fun b => Bool.rec (motive := fun _ => Nat) i.val.succ Nat.zero b) f)))
    (fun t => Or.inl (And.intro (Nat.eq_of_beq_eq_true t)
      (congrArg (fun b => Bool.rec (motive := fun _ => Nat) i.val.succ Nat.zero b) t)))

/-- The next number stays below the bound. -/
theorem nextValue_lt {n : Nat} (i : Fin n.succ) : Nat.lt (nextValue n i.val) n.succ :=
  (nextValue_cases i).elim
    (fun h => Eq.subst (motive := fun m => Nat.lt m n.succ) h.right.symm
      (Nat.succ_le_succ (Nat.zero_le n)))
    (fun h => Eq.subst (motive := fun m => Nat.lt m n.succ) h.right.symm
      (Nat.succ_le_succ h.left))

/-- The value of the previous number: the last number before zero, and one less otherwise. -/
def prevValue (n m : Nat) : Nat := Nat.rec (motive := fun _ => Nat) n (fun k _ => k) m

/-- The previous number stays below the bound. -/
theorem prevValue_lt {n : Nat} (i : Fin n.succ) : Nat.lt (prevValue n i.val) n.succ :=
  Nat.rec (motive := fun m => Nat.lt m n.succ → Nat.lt (prevValue n m) n.succ)
    (fun _ => Nat.lt_succ_self n) (fun _ _ h => Nat.le_of_succ_le h) i.val i.isLt

/-- The number after the previous number is the number itself. -/
theorem next_prevValue (n m : Nat) (h : Nat.lt m n.succ) :
    Eq (nextValue n (prevValue n m)) m :=
  Nat.rec (motive := fun m => Nat.lt m n.succ → Eq (nextValue n (prevValue n m)) m)
    (fun _ => congrArg (fun b => Bool.rec (motive := fun _ => Nat) n.succ Nat.zero b)
      (Nat.beq_refl n))
    (fun k _ h => (nextValue_cases (n := n) ⟨k, Nat.le_of_succ_le h⟩).elim
      (fun last => (Nat.lt_irrefl n (Eq.subst (motive := fun m => Nat.lt m n) last.left
        (Nat.le_of_succ_le_succ h))).elim)
      (fun step => step.right)) m h

/-- The cycle of the numbers below `n + 1`. -/
def fin (n : Nat) : Cycle (Fin n.succ) where
  enum := finEnumeration n.succ
  base := ⟨Nat.zero, Nat.succ_le_succ (Nat.zero_le n)⟩
  next := fun i => ⟨nextValue n i.val, nextValue_lt i⟩
  prev := fun i => ⟨prevValue n i.val, prevValue_lt i⟩
  next_prev := fun i => Fin.eq_of_val_eq (next_prevValue n i.val i.isLt)
  prev_next := fun i => Fin.eq_of_val_eq ((nextValue_cases i).elim
    (fun h => (congrArg (prevValue n) h.right).trans h.left.symm)
    (fun h => congrArg (prevValue n) h.right))
  induct := fun P zero step i =>
    Nat.rec (motive := fun m => ∀ h : Nat.lt m n.succ, P ⟨m, h⟩) (fun _ => zero)
      (fun k ih h => (nextValue_cases (n := n) ⟨k, Nat.le_of_succ_le h⟩).elim
        (fun last => (Nat.lt_irrefl n (Eq.subst (motive := fun m => Nat.lt m n) last.left
          (Nat.le_of_succ_le_succ h))).elim)
        (fun next => Eq.subst (motive := P) (Fin.eq_of_val_eq next.right)
          (step ⟨k, Nat.le_of_succ_le h⟩ (ih (Nat.le_of_succ_le h))))) i.val i.isLt

end Cycle

end Omega
