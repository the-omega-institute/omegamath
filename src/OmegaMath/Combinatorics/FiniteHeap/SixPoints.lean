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

variable {X : Type} {G : GroupOps X Eq} (h : G.Laws)
include h

/-- The identity commutes with everything. -/
theorem ne_one_of_not_commute {a b : X} (hab : Not (Eq (G.mul a b) (G.mul b a))) :
    And (Not (Eq a G.one)) (Not (Eq b G.one)) :=
  And.intro
    (fun e => hab (Eq.subst (motive := fun z => Eq (G.mul z b) (G.mul b z)) e.symm
      ((h.one_mul b).trans (h.mul_one b).symm)))
    (fun e => hab (Eq.subst (motive := fun z => Eq (G.mul a z) (G.mul z a)) e.symm
      ((h.mul_one a).trans (h.one_mul a).symm)))

omit h in
private theorem ne_of_not_commute {a b : X} (hab : Not (Eq (G.mul a b) (G.mul b a))) :
    Not (Eq a b) :=
  fun e => hab (Eq.subst (motive := fun z => Eq (G.mul a z) (G.mul z a)) e rfl)

omit h in
private theorem flip {a b : X} (hab : Not (Eq (G.mul a b) (G.mul b a))) :
    Not (Eq (G.mul b a) (G.mul a b)) := fun e => hab e.symm

private theorem product_facts {a b : X} (hab : Not (Eq (G.mul a b) (G.mul b a))) :
    And (Not (Eq (G.mul a b) a)) (And (Not (Eq (G.mul a b) b)) (Not (Eq (G.mul a b) G.one))) :=
  have n := ne_one_of_not_commute h hab
  And.intro (fun e => n.right (eq_one_of_mul_right h e))
    (And.intro (fun e => n.left (eq_one_of_mul_left h e))
      (fun e => hab (e.trans (mul_eq_one_comm h e).symm)))

private theorem square_ne {a b : X} (hab : Not (Eq (G.mul a b) (G.mul b a))) :
    Not (Eq (G.mul a a) b) :=
  fun e => hab (Eq.subst (motive := fun z => Eq (G.mul a z) (G.mul z a)) e (h.mul_assoc a a a).symm)

omit h in
private theorem neither {p q : Prop} (hp : Not p) (hq : Not q) : Not (Or p q) :=
  fun e => e.elim hp hq

/-- The products of length at most two of two noncommuting elements, without the squares. -/
def fiveWords (G : GroupOps X Eq) (a b : X) : Row X :=
  .cons (G.mul a b) (.cons (G.mul b a) (.cons a (.cons b (.cons G.one .nil))))

private theorem five_distinct {a b : X} (hab : Not (Eq (G.mul a b) (G.mul b a))) :
    Distinct (fiveWords G a b) :=
  have n := ne_one_of_not_commute h hab
  have p := product_facts h hab
  have q := product_facts h (flip hab)
  And.intro (neither hab (neither p.left (neither p.right.left (neither p.right.right
      (fun e => e)))))
    (And.intro (neither q.right.left (neither q.left (neither q.right.right (fun e => e))))
      (And.intro (neither (ne_of_not_commute hab) (neither n.left (fun e => e)))
        (And.intro (neither n.right (fun e => e)) (And.intro (fun e => e) True.intro))))

/-- If `a` is not an involution, `a²` is a sixth element. -/
theorem six_of_square_ne {a b : X} (hab : Not (Eq (G.mul a b) (G.mul b a)))
    (ha : Not (Eq (G.mul a a) G.one)) :
    Distinct (Row.cons (G.mul a a) (fiveWords G a b)) :=
  have n := ne_one_of_not_commute h hab
  And.intro (neither (fun e => ne_of_not_commute hab (h.mul_left_cancel e))
    (neither (fun e => ne_of_not_commute hab (right_cancel h e))
      (neither (fun e => n.left (eq_one_of_mul_right h e))
        (neither (square_ne h hab) (neither ha (fun e => e))))))
    (five_distinct h hab)

/-- If `a` is an involution, `a b a` is a sixth element. -/
theorem six_of_square_eq {a b : X} (hab : Not (Eq (G.mul a b) (G.mul b a)))
    (ha : Eq (G.mul a a) G.one) :
    Distinct (Row.cons (G.mul (G.mul a b) a) (fiveWords G a b)) :=
  have n := ne_one_of_not_commute h hab
  have p := product_facts h hab
  have undo : ∀ x : X, Eq (G.mul (G.mul x a) a) x := fun x =>
    (h.mul_assoc x a a).trans ((congrArg (G.mul x) ha).trans (h.mul_one x))
  And.intro (neither (fun e => n.left (eq_one_of_mul_right h e))
    (neither (fun e => p.right.left (right_cancel h e))
      (neither (fun e => p.right.right (eq_one_of_mul_left h e))
        (neither (fun e => hab ((undo (G.mul a b)).symm.trans (congrArg (fun z => G.mul z a) e)))
          (neither (fun e => p.left ((undo (G.mul a b)).symm.trans
              ((congrArg (fun z => G.mul z a) e).trans (h.one_mul a))))
            (fun e => e))))))
    (five_distinct h hab)

/-- A finite noncommutative group has at least six elements. -/
theorem six_le {n : Nat} (E : Enumeration X n) {a b : X}
    (hab : Not (Eq (G.mul a b) (G.mul b a))) :
    Nat.le Nat.zero.succ.succ.succ.succ.succ.succ n :=
  (E.eq_or_ne (G.mul a a) G.one).elim
    (fun e => E.length_le _ (six_of_square_eq h hab e))
    (fun e => E.length_le _ (six_of_square_ne h hab e))

omit h in
/-- Two noncommuting involutions that satisfy the braid relation. -/
def BraidPair (G : GroupOps X Eq) (s t : X) : Prop :=
  And (Eq (G.mul s s) G.one) (And (Eq (G.mul t t) G.one)
    (And (Eq (G.mul (G.mul s t) s) (G.mul (G.mul t s) t)) (Not (Eq (G.mul s t) (G.mul t s)))))

private theorem braid_of_involution {n : Nat} (E : Enumeration X n)
    (small : Nat.le n Nat.zero.succ.succ.succ.succ.succ.succ) {a b : X}
    (hab : Not (Eq (G.mul a b) (G.mul b a))) (ha : Eq (G.mul a a) G.one) :
    Exists (fun s => Exists (fun t => BraidPair G s t)) :=
  let bb := G.mul b b
  let ab := G.mul a b
  let ba := G.mul b a
  have all := E.mem_of_length _ (six_of_square_eq h hab ha) small
  have n := ne_one_of_not_commute h hab
  have q := product_facts h (flip hab)
  have ne := ne_of_not_commute hab
  have undo_left : ∀ x : X, Eq (G.mul a (G.mul a x)) x := fun x =>
    (h.mul_assoc a a x).symm.trans ((congrArg (fun z => G.mul z x) ha).trans (h.one_mul x))
  have undo_right : ∀ x : X, Eq (G.mul (G.mul x a) a) x := fun x =>
    (h.mul_assoc x a a).trans ((congrArg (G.mul x) ha).trans (h.mul_one x))
  (all bb).elim
    (fun e =>
      have middle : Eq (G.mul a (G.mul bb a)) b :=
        (congrArg (fun z => G.mul a (G.mul z a)) e).trans
          ((congrArg (G.mul a) (undo_right ab)).trans (undo_left b))
      have fourth : Eq (G.mul bb bb) b :=
        (Eq.map₂ G.mul e e).trans ((word h
          (.node (.node (.node (.leaf a) (.leaf b)) (.leaf a))
            (.node (.node (.leaf a) (.leaf b)) (.leaf a)))
          (.node (.leaf a) (.node (.leaf b) (.node (.leaf a) (.node (.leaf a)
            (.node (.leaf b) (.leaf a)))))) rfl).trans
          ((congrArg (fun z => G.mul a (G.mul b z)) (undo_left ba)).trans
            ((congrArg (G.mul a) (h.mul_assoc b b a).symm).trans middle)))
      have cube : Eq (G.mul b bb) G.one :=
        eq_one_of_mul_right h ((h.mul_assoc b b bb).symm.trans fourth)
      have tt : Eq (G.mul ab ab) G.one :=
        (h.mul_assoc ab a b).symm.trans ((congrArg (fun z => G.mul z b) e.symm).trans
          ((h.mul_assoc b b b).trans cube))
      have sts : Eq (G.mul (G.mul a ab) a) ba := congrArg (fun z => G.mul z a) (undo_left b)
      have tst : Eq (G.mul (G.mul ab a) ab) ba :=
        (word h (.node (.node (.node (.leaf a) (.leaf b)) (.leaf a)) (.node (.leaf a) (.leaf b)))
          (.node (.leaf a) (.node (.leaf b) (.node (.leaf a) (.node (.leaf a) (.leaf b)))))
          rfl).trans
          ((congrArg (fun z => G.mul a (G.mul b z)) (undo_left b)).trans
            ((congrArg (G.mul a) e).trans
              ((congrArg (G.mul a) (h.mul_assoc a b a)).trans (undo_left ba))))
      Exists.intro a (Exists.intro ab (And.intro ha (And.intro tt (And.intro
        (sts.trans tst.symm) (fun c => n.right (eq_one_of_mul_right h
          (e.trans (c.symm.trans (undo_left b))))))))))
    (fun rest => rest.elim (fun e => False.elim (ne (right_cancel h e).symm))
    (fun rest => rest.elim (fun e => False.elim (ne (h.mul_left_cancel e).symm))
    (fun rest => rest.elim (fun e => False.elim (square_ne h (flip hab) e))
    (fun rest => rest.elim (fun e => False.elim (n.right (eq_one_of_mul_right h e)))
    (fun rest => rest.elim (fun hb => (all (G.mul ba b)).elim
      (fun e => Exists.intro a (Exists.intro b (And.intro ha (And.intro hb
        (And.intro e.symm hab)))))
      (fun rest => rest.elim (fun e => False.elim (q.right.left (right_cancel h e)))
      (fun rest => rest.elim (fun e => False.elim (n.right (eq_one_of_mul_right h e)))
      (fun rest => rest.elim (fun e => False.elim (hab ((congrArg (fun z => G.mul z b)
          e.symm).trans ((h.mul_assoc ba b b).trans
            ((congrArg (G.mul ba) hb).trans (h.mul_one ba))))))
      (fun rest => rest.elim (fun e => False.elim (q.right.right (eq_one_of_mul_left h e)))
      (fun rest => rest.elim (fun e => False.elim (q.left
          (((h.mul_assoc ba b b).trans ((congrArg (G.mul ba) hb).trans (h.mul_one ba))).symm.trans
            ((congrArg (fun z => G.mul z b) e).trans (h.one_mul b)))))
        False.elim))))))
      False.elim)))))

/-- A noncommutative group with at most six elements contains two noncommuting involutions that
satisfy the braid relation. -/
theorem exists_braidPair {n : Nat} (E : Enumeration X n)
    (small : Nat.le n Nat.zero.succ.succ.succ.succ.succ.succ) {a b : X}
    (hab : Not (Eq (G.mul a b) (G.mul b a))) :
    Exists (fun s => Exists (fun t => BraidPair G s t)) :=
  let aa := G.mul a a
  let bb := G.mul b b
  (E.eq_or_ne aa G.one).elim (braid_of_involution h E small hab) (fun ha =>
    have all := E.mem_of_length _ (six_of_square_ne h hab ha) small
    have n := ne_one_of_not_commute h hab
    have ne := ne_of_not_commute hab
    (all bb).elim
      (fun e => False.elim ((all (G.mul aa a)).elim
        (fun g => n.left (eq_one_of_mul_right h g))
        (fun rest => rest.elim
          (fun g => square_ne h hab (h.mul_left_cancel ((h.mul_assoc a a a).symm.trans g)))
        (fun rest => rest.elim (fun g => square_ne h hab (right_cancel h g))
        (fun rest => rest.elim (fun g => ha (eq_one_of_mul_left h g))
        (fun rest => rest.elim
          (fun g => hab (Eq.subst (motive := fun z => Eq (G.mul a z) (G.mul z a)) g
            (word h (.node (.leaf a) (.node (.node (.leaf a) (.leaf a)) (.leaf a)))
              (.node (.node (.node (.leaf a) (.leaf a)) (.leaf a)) (.leaf a)) rfl)))
        (fun rest => rest.elim
          (fun g =>
            have a_eq : Eq a (G.mul bb bb) := (h.one_mul a).symm.trans
              ((congrArg (fun z => G.mul z a) g.symm).trans ((h.mul_assoc aa a a).trans
                (Eq.map₂ G.mul e.symm e.symm)))
            hab (Eq.subst (motive := fun z => Eq (G.mul z b) (G.mul b z)) a_eq.symm
              (word h (.node (.node (.node (.leaf b) (.leaf b)) (.node (.leaf b) (.leaf b)))
                  (.leaf b))
                (.node (.leaf b) (.node (.node (.leaf b) (.leaf b)) (.node (.leaf b) (.leaf b))))
                rfl)))
          (fun g => g))))))))
      (fun rest => rest.elim (fun e => False.elim (ne (right_cancel h e).symm))
      (fun rest => rest.elim (fun e => False.elim (ne (h.mul_left_cancel e).symm))
      (fun rest => rest.elim (fun e => False.elim (square_ne h (flip hab) e))
      (fun rest => rest.elim (fun e => False.elim (n.right (eq_one_of_mul_right h e)))
      (fun rest => rest.elim (braid_of_involution h E small (flip hab)) False.elim))))))

end Omega.FiniteHeap.GroupLaws
