/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Data.Enumeration.Constructions
public import OmegaMath.Data.Finite.Numbering

/-!
Omega original.

Counts of types given by a list that contains every element once, and Boolean tests read off from
counts.
-/

noncomputable section

@[expose] public section

namespace Omega

open FiniteCount Pigeonhole

variable {I : Type u}

/-- An element occurs in a list exactly when some entry passes the test against it. -/
theorem EqTest.mem_iff (T : EqTest I) (i : I) (xs : List I) :
    Iff (List.Mem i xs) (Not (Eq (countTrue (T.same i) xs) Nat.zero)) :=
  List.rec (motive := fun xs => Iff (List.Mem i xs) (Not (Eq (countTrue (T.same i) xs) Nat.zero)))
    (Iff.intro (fun m => (List.not_mem_nil m).elim) (fun h => (h rfl).elim))
    (fun x xs ih => (Bool.eq_false_or_eq_true (T.same i x)).symm.elim
      (fun f =>
        have kept := countTrue_cons_false f xs
        Iff.intro
          (fun m => (List.eq_or_mem_of_mem_cons m).elim
            (fun e => (Bool.ne_false_of_eq_true ((T.same_iff i x).mpr e) f).elim)
            (fun m z => ih.mp m (kept.symm.trans z)))
          (fun h => .tail x (ih.mpr (fun z => h (kept.trans z)))))
      (fun t => Iff.intro
        (fun _ z => (Nat.noConfusion ((countTrue_cons_true t xs).symm.trans z) :))
        (fun _ => Eq.subst (motive := fun j => List.Mem j (.cons x xs)) ((T.same_iff i x).mp t).symm
          (.head xs)))) xs

private theorem apart_of_count (T : EqTest I) (xs : List I)
    (h : ∀ i, Nat.le (countTrue (T.same i) xs) Nat.zero.succ) : PairwiseNot (Eq (α := I)) xs :=
  List.rec (motive := fun xs => (∀ i, Nat.le (countTrue (T.same i) xs) Nat.zero.succ) →
      PairwiseNot (Eq (α := I)) xs) (fun _ => True.intro)
    (fun x xs ih h => And.intro
      (fun b m e => (T.mem_iff b xs).mp m (Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ
        (Eq.subst (motive := fun n => Nat.le n Nat.zero.succ)
          (countTrue_cons_true ((T.same_iff b x).mpr e.symm) xs) (h b)))))
      (ih (fun i => (Bool.eq_false_or_eq_true (T.same i x)).symm.elim
        (fun f => Eq.subst (motive := fun n => Nat.le n Nat.zero.succ)
          (countTrue_cons_false f xs) (h i))
        (fun t => Nat.le_of_succ_le (Eq.subst (motive := fun n => Nat.le n Nat.zero.succ)
          (countTrue_cons_true t xs) (h i)))))) xs h

/-- A type listed by an enumeration has as many elements as the list has entries. -/
theorem Enumeration.hasCard (enum : Enumeration I) : HasCard (Eq (α := I)) enum.list.length :=
  Exists.intro enum.list (And.intro
    (And.intro (fun _ _ => True.intro) (And.intro
      (apart_of_count enum.test enum.list (fun i => Nat.le_of_eq (enum.once i)))
      (fun i _ => Exists.intro i (And.intro
        ((enum.test.mem_iff i enum.list).mpr
          (fun z => (Nat.noConfusion ((enum.once i).symm.trans z) :))) rfl)))) rfl)

/-- A type with an equality test and a count can be numbered. -/
theorem EqTest.hasNumbering (T : EqTest I) {n : Nat} (h : HasCard (Eq (α := I)) n) :
    HasNumbering (Eq (α := I)) n :=
  (hasNumbering_iff eqEquivalence).mpr (And.intro h (Exists.intro T.same T.same_iff))

/-- On a type with an equality test, a counted property is decided by a Boolean test. -/
theorem EqTest.exists_test (T : EqTest I) {P : I → Prop} {n : Nat}
    (h : HasCount (Eq (α := I)) P n) :
    Exists (fun t : I → Bool => ∀ i, Iff (Eq (t i) .true) (P i)) :=
  h.elim (fun xs e => Exists.intro
    (fun i => Nat.rec (motive := fun _ => Bool) .false (fun _ _ => .true)
      (countTrue (T.same i) xs))
    (fun i =>
      have positive (n : Nat) : Iff (Eq (Nat.rec (motive := fun _ => Bool) Bool.false
          (fun _ _ => .true) n) .true) (Not (Eq n Nat.zero)) :=
        Nat.rec (motive := fun n => Iff (Eq (Nat.rec (motive := fun _ => Bool) Bool.false
            (fun _ _ => .true) n) .true) (Not (Eq n Nat.zero)))
          (Iff.intro (fun t => (Bool.ne_false_of_eq_true t rfl).elim) (fun h => (h rfl).elim))
          (fun _ _ => Iff.intro (fun _ z => (Nat.noConfusion z :)) (fun _ => rfl)) n
      (positive _).trans ((T.mem_iff i xs).symm.trans (Iff.intro (e.left.left i)
        (fun p => (e.left.right.right i p).elim (fun _ m =>
          Eq.subst (motive := fun k => List.Mem k xs) m.right.symm m.left))))))

/-- The elements with `P` and `Q` are as many as the elements with `Q` of the subtype cut out by
`P`. -/
theorem FiniteCount.HasCount.within {E : I → I → Prop} (hE : Equivalence E) {P Q : I → Prop}
    {n : Nat} (h : HasCount E (fun i => And (P i) (Q i)) n) :
    HasCount (Within E P) (fun i => Q i.val) n :=
  HasCount.image (withinEquivalence hE P) ((hasCard_subtype_iff hE).mpr h)
    (fun i => Subtype.mk i.val i.property.left) (fun i _ => i.property.right)
    (fun _ _ _ _ e => e) (fun _ _ _ _ e => e)
    (fun i q => Exists.intro (Subtype.mk i.val (And.intro i.property q))
      (And.intro True.intro (hE.refl i.val)))

end Omega
