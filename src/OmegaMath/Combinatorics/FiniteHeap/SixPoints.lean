/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Combinatorics.FiniteHeap.Basic

/-!
Omega original.

A noncommutative finite group has at least six elements. If it has exactly six, it is generated
by two involutions `s` and `t` with `s t s = t s t`.
-/

noncomputable section

@[expose] public section

namespace Omega.FiniteHeap.GroupLaws

open KernelRank (Row)

variable {X : Type} {mul : X → X → X} {one : X} {inv : X → X} (h : GroupLaws mul one inv)
include h

/-- The identity commutes with everything. -/
theorem ne_one_of_not_commute {a b : X} (hab : Not (Eq (mul a b) (mul b a))) :
    And (Not (Eq a one)) (Not (Eq b one)) :=
  And.intro
    (fun e => hab (Eq.subst (motive := fun z => Eq (mul z b) (mul b z)) e.symm
      ((h.one_mul b).trans (h.mul_one b).symm)))
    (fun e => hab (Eq.subst (motive := fun z => Eq (mul a z) (mul z a)) e.symm
      ((h.mul_one a).trans (h.one_mul a).symm)))

omit h in
private theorem ne_of_not_commute {a b : X} (hab : Not (Eq (mul a b) (mul b a))) :
    Not (Eq a b) :=
  fun e => hab (Eq.subst (motive := fun z => Eq (mul a z) (mul z a)) e rfl)

omit h in
private theorem flip {a b : X} (hab : Not (Eq (mul a b) (mul b a))) :
    Not (Eq (mul b a) (mul a b)) := fun e => hab e.symm

private theorem product_facts {a b : X} (hab : Not (Eq (mul a b) (mul b a))) :
    And (Not (Eq (mul a b) a)) (And (Not (Eq (mul a b) b)) (Not (Eq (mul a b) one))) :=
  have n := h.ne_one_of_not_commute hab
  And.intro (fun e => n.right (h.eq_one_of_mul_right e))
    (And.intro (fun e => n.left (h.eq_one_of_mul_left e))
      (fun e => hab (e.trans (h.mul_eq_one_comm e).symm)))

private theorem square_ne {a b : X} (hab : Not (Eq (mul a b) (mul b a))) :
    Not (Eq (mul a a) b) :=
  fun e => hab (Eq.subst (motive := fun z => Eq (mul a z) (mul z a)) e (h.assoc a a a).symm)

omit h in
private theorem neither {p q : Prop} (hp : Not p) (hq : Not q) : Not (Or p q) :=
  fun e => e.elim hp hq

/-- The products of length at most two of two noncommuting elements, without the squares. -/
def fiveWords (mul : X → X → X) (one a b : X) : Row X :=
  .cons (mul a b) (.cons (mul b a) (.cons a (.cons b (.cons one .nil))))

private theorem five_distinct {a b : X} (hab : Not (Eq (mul a b) (mul b a))) :
    Distinct (fiveWords mul one a b) :=
  have n := h.ne_one_of_not_commute hab
  have p := h.product_facts hab
  have q := h.product_facts (flip hab)
  And.intro (neither hab (neither p.left (neither p.right.left (neither p.right.right
      (fun e => e)))))
    (And.intro (neither q.right.left (neither q.left (neither q.right.right (fun e => e))))
      (And.intro (neither (ne_of_not_commute hab) (neither n.left (fun e => e)))
        (And.intro (neither n.right (fun e => e)) (And.intro (fun e => e) True.intro))))

/-- If `a` is not an involution, `a²` is a sixth element. -/
theorem six_of_square_ne {a b : X} (hab : Not (Eq (mul a b) (mul b a)))
    (ha : Not (Eq (mul a a) one)) :
    Distinct (Row.cons (mul a a) (fiveWords mul one a b)) :=
  have n := h.ne_one_of_not_commute hab
  And.intro (neither (fun e => ne_of_not_commute hab (h.left_cancel e))
    (neither (fun e => ne_of_not_commute hab (h.right_cancel e))
      (neither (fun e => n.left (h.eq_one_of_mul_right e))
        (neither (h.square_ne hab) (neither ha (fun e => e))))))
    (h.five_distinct hab)

/-- If `a` is an involution, `a b a` is a sixth element. -/
theorem six_of_square_eq {a b : X} (hab : Not (Eq (mul a b) (mul b a)))
    (ha : Eq (mul a a) one) :
    Distinct (Row.cons (mul (mul a b) a) (fiveWords mul one a b)) :=
  have n := h.ne_one_of_not_commute hab
  have p := h.product_facts hab
  have undo : ∀ x : X, Eq (mul (mul x a) a) x := fun x =>
    (h.assoc x a a).trans ((congrArg (mul x) ha).trans (h.mul_one x))
  And.intro (neither (fun e => n.left (h.eq_one_of_mul_right e))
    (neither (fun e => p.right.left (h.right_cancel e))
      (neither (fun e => p.right.right (h.eq_one_of_mul_left e))
        (neither (fun e => hab ((undo (mul a b)).symm.trans (congrArg (fun z => mul z a) e)))
          (neither (fun e => p.left ((undo (mul a b)).symm.trans
              ((congrArg (fun z => mul z a) e).trans (h.one_mul a))))
            (fun e => e))))))
    (h.five_distinct hab)

/-- A finite noncommutative group has at least six elements. -/
theorem six_le {n : Nat} (E : Enumeration X n) {a b : X}
    (hab : Not (Eq (mul a b) (mul b a))) :
    Nat.le Nat.zero.succ.succ.succ.succ.succ.succ n :=
  (E.eq_or_ne (mul a a) one).elim
    (fun e => E.length_le _ (h.six_of_square_eq hab e))
    (fun e => E.length_le _ (h.six_of_square_ne hab e))

omit h in
/-- Two noncommuting involutions that satisfy the braid relation. -/
def BraidPair (mul : X → X → X) (one s t : X) : Prop :=
  And (Eq (mul s s) one) (And (Eq (mul t t) one)
    (And (Eq (mul (mul s t) s) (mul (mul t s) t)) (Not (Eq (mul s t) (mul t s)))))

private theorem braid_of_involution {n : Nat} (E : Enumeration X n)
    (small : Nat.le n Nat.zero.succ.succ.succ.succ.succ.succ) {a b : X}
    (hab : Not (Eq (mul a b) (mul b a))) (ha : Eq (mul a a) one) :
    Exists (fun s => Exists (fun t => BraidPair mul one s t)) :=
  let bb := mul b b
  let ab := mul a b
  let ba := mul b a
  have all := E.mem_of_length _ (h.six_of_square_eq hab ha) small
  have n := h.ne_one_of_not_commute hab
  have q := h.product_facts (flip hab)
  have ne := ne_of_not_commute hab
  have undo_left : ∀ x : X, Eq (mul a (mul a x)) x := fun x =>
    (h.assoc a a x).symm.trans ((congrArg (fun z => mul z x) ha).trans (h.one_mul x))
  have undo_right : ∀ x : X, Eq (mul (mul x a) a) x := fun x =>
    (h.assoc x a a).trans ((congrArg (mul x) ha).trans (h.mul_one x))
  (all bb).elim
    (fun e =>
      have middle : Eq (mul a (mul bb a)) b :=
        (congrArg (fun z => mul a (mul z a)) e).trans
          ((congrArg (mul a) (undo_right ab)).trans (undo_left b))
      have fourth : Eq (mul bb bb) b :=
        (Eq.map₂ mul e e).trans ((h.word
          (.node (.node (.node (.leaf a) (.leaf b)) (.leaf a))
            (.node (.node (.leaf a) (.leaf b)) (.leaf a)))
          (.node (.leaf a) (.node (.leaf b) (.node (.leaf a) (.node (.leaf a)
            (.node (.leaf b) (.leaf a)))))) rfl).trans
          ((congrArg (fun z => mul a (mul b z)) (undo_left ba)).trans
            ((congrArg (mul a) (h.assoc b b a).symm).trans middle)))
      have cube : Eq (mul b bb) one :=
        h.eq_one_of_mul_right ((h.assoc b b bb).symm.trans fourth)
      have tt : Eq (mul ab ab) one :=
        (h.assoc ab a b).symm.trans ((congrArg (fun z => mul z b) e.symm).trans
          ((h.assoc b b b).trans cube))
      have sts : Eq (mul (mul a ab) a) ba := congrArg (fun z => mul z a) (undo_left b)
      have tst : Eq (mul (mul ab a) ab) ba :=
        (h.word (.node (.node (.node (.leaf a) (.leaf b)) (.leaf a)) (.node (.leaf a) (.leaf b)))
          (.node (.leaf a) (.node (.leaf b) (.node (.leaf a) (.node (.leaf a) (.leaf b)))))
          rfl).trans
          ((congrArg (fun z => mul a (mul b z)) (undo_left b)).trans
            ((congrArg (mul a) e).trans
              ((congrArg (mul a) (h.assoc a b a)).trans (undo_left ba))))
      Exists.intro a (Exists.intro ab (And.intro ha (And.intro tt (And.intro
        (sts.trans tst.symm) (fun c => n.right (h.eq_one_of_mul_right
          (e.trans (c.symm.trans (undo_left b))))))))))
    (fun rest => rest.elim (fun e => False.elim (ne (h.right_cancel e).symm))
    (fun rest => rest.elim (fun e => False.elim (ne (h.left_cancel e).symm))
    (fun rest => rest.elim (fun e => False.elim (h.square_ne (flip hab) e))
    (fun rest => rest.elim (fun e => False.elim (n.right (h.eq_one_of_mul_right e)))
    (fun rest => rest.elim (fun hb => (all (mul ba b)).elim
      (fun e => Exists.intro a (Exists.intro b (And.intro ha (And.intro hb
        (And.intro e.symm hab)))))
      (fun rest => rest.elim (fun e => False.elim (q.right.left (h.right_cancel e)))
      (fun rest => rest.elim (fun e => False.elim (n.right (h.eq_one_of_mul_right e)))
      (fun rest => rest.elim (fun e => False.elim (hab ((congrArg (fun z => mul z b)
          e.symm).trans ((h.assoc ba b b).trans ((congrArg (mul ba) hb).trans (h.mul_one ba))))))
      (fun rest => rest.elim (fun e => False.elim (q.right.right (h.eq_one_of_mul_left e)))
      (fun rest => rest.elim (fun e => False.elim (q.left
          (((h.assoc ba b b).trans ((congrArg (mul ba) hb).trans (h.mul_one ba))).symm.trans
            ((congrArg (fun z => mul z b) e).trans (h.one_mul b)))))
        False.elim))))))
      False.elim)))))

/-- A noncommutative group with at most six elements contains two noncommuting involutions that
satisfy the braid relation. -/
theorem exists_braidPair {n : Nat} (E : Enumeration X n)
    (small : Nat.le n Nat.zero.succ.succ.succ.succ.succ.succ) {a b : X}
    (hab : Not (Eq (mul a b) (mul b a))) :
    Exists (fun s => Exists (fun t => BraidPair mul one s t)) :=
  let aa := mul a a
  let bb := mul b b
  (E.eq_or_ne aa one).elim (h.braid_of_involution E small hab) (fun ha =>
    have all := E.mem_of_length _ (h.six_of_square_ne hab ha) small
    have n := h.ne_one_of_not_commute hab
    have ne := ne_of_not_commute hab
    (all bb).elim
      (fun e => False.elim ((all (mul aa a)).elim
        (fun g => n.left (h.eq_one_of_mul_right g))
        (fun rest => rest.elim
          (fun g => h.square_ne hab (h.left_cancel ((h.assoc a a a).symm.trans g)))
        (fun rest => rest.elim (fun g => h.square_ne hab (h.right_cancel g))
        (fun rest => rest.elim (fun g => ha (h.eq_one_of_mul_left g))
        (fun rest => rest.elim
          (fun g => hab (Eq.subst (motive := fun z => Eq (mul a z) (mul z a)) g
            (h.word (.node (.leaf a) (.node (.node (.leaf a) (.leaf a)) (.leaf a)))
              (.node (.node (.node (.leaf a) (.leaf a)) (.leaf a)) (.leaf a)) rfl)))
        (fun rest => rest.elim
          (fun g =>
            have a_eq : Eq a (mul bb bb) := (h.one_mul a).symm.trans
              ((congrArg (fun z => mul z a) g.symm).trans ((h.assoc aa a a).trans
                (Eq.map₂ mul e.symm e.symm)))
            hab (Eq.subst (motive := fun z => Eq (mul z b) (mul b z)) a_eq.symm
              (h.word (.node (.node (.node (.leaf b) (.leaf b)) (.node (.leaf b) (.leaf b)))
                  (.leaf b))
                (.node (.leaf b) (.node (.node (.leaf b) (.leaf b)) (.node (.leaf b) (.leaf b))))
                rfl)))
          (fun g => g))))))))
      (fun rest => rest.elim (fun e => False.elim (ne (h.right_cancel e).symm))
      (fun rest => rest.elim (fun e => False.elim (ne (h.left_cancel e).symm))
      (fun rest => rest.elim (fun e => False.elim (h.square_ne (flip hab) e))
      (fun rest => rest.elim (fun e => False.elim (n.right (h.eq_one_of_mul_right e)))
      (fun rest => rest.elim (h.braid_of_involution E small (flip hab)) False.elim))))))

end Omega.FiniteHeap.GroupLaws
