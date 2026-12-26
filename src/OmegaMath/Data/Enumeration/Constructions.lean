/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Data.Enumeration

/-!
Omega original.

Searching a finite type, and the finite types formed by the two bits, by sums and by products of
finite types.
-/

noncomputable section

@[expose] public section

namespace Omega

/-! ## Searching -/

private theorem search_list {I : Type u} (T : EqTest I) (p : I → Bool) (xs : List I) :
    Or (Exists (fun i => Eq (p i) .true))
      (∀ i, Or (Eq (countTrue (T.same i) xs) Nat.zero) (Eq (p i) .false)) :=
  List.rec (motive := fun xs => Or (Exists (fun i => Eq (p i) .true))
      (∀ i, Or (Eq (countTrue (T.same i) xs) Nat.zero) (Eq (p i) .false)))
    (Or.inr (fun _ => Or.inl rfl))
    (fun x xs ih => ih.elim Or.inl (fun h => (bool_cases (p x)).elim
      (fun f => Or.inr (fun i => (bool_cases (T.same i x)).elim
        (fun g => (h i).elim (fun n => Or.inl ((countTrue_cons_false g xs).trans n)) Or.inr)
        (fun t => Or.inr ((congrArg p ((T.same_iff i x).mp t)).trans f))))
      (fun t => Or.inl (Exists.intro x t)))) xs

/-- A test on a finite type succeeds somewhere or fails everywhere. -/
theorem Enumeration.search {I : Type u} (enum : Enumeration I) (p : I → Bool) :
    Or (Exists (fun i => Eq (p i) .true)) (∀ i, Eq (p i) .false) :=
  (search_list enum.test p enum.list).elim Or.inl (fun h => Or.inr (fun i =>
    (h i).elim (fun n => (Nat.noConfusion ((enum.once i).symm.trans n) :)) (fun f => f)))

/-! ## Appending the images of a list -/

/-- The images of the entries of `xs`, followed by the list `rest`. -/
def imagesThen {I : Type u} {K : Type v} (f : I → K) (xs : List I) (rest : List K) : List K :=
  List.rec (motive := fun _ => List K) rest (fun x _ ys => .cons (f x) ys) xs

/-- Counting over images followed by a list adds the two counts. -/
theorem countTrue_imagesThen {I : Type u} {K : Type v} (p : K → Bool) (f : I → K) (xs : List I)
    (rest : List K) : Eq (countTrue p (imagesThen f xs rest))
      ((countTrue p rest).add (countTrue (fun x => p (f x)) xs)) :=
  List.rec (motive := fun xs => Eq (countTrue p (imagesThen f xs rest))
      ((countTrue p rest).add (countTrue (fun x => p (f x)) xs))) rfl
    (fun x xs ih => (bool_cases (p (f x))).elim
      (fun h => (countTrue_cons_false h _).trans (ih.trans
        (congrArg (Nat.add (countTrue p rest))
          (countTrue_cons_false (p := fun x => p (f x)) h xs).symm)))
      (fun h => (countTrue_cons_true h _).trans ((congrArg Nat.succ ih).trans
        (congrArg (Nat.add (countTrue p rest))
          (countTrue_cons_true (p := fun x => p (f x)) h xs).symm)))) xs

/-- A test that fails everywhere counts nothing. -/
theorem countTrue_false {I : Type u} {p : I → Bool} (h : ∀ i, Eq (p i) .false) (xs : List I) :
    Eq (countTrue p xs) Nat.zero :=
  List.rec (motive := fun xs => Eq (countTrue p xs) Nat.zero) rfl
    (fun x xs ih => (countTrue_cons_false (h x) xs).trans ih) xs

/-- A conjunction of two bits is true exactly when both are. -/
theorem bool_and_iff (a b : Bool) :
    Iff (Eq (Bool.and a b) .true) (And (Eq a .true) (Eq b .true)) :=
  Bool.rec (motive := fun a => Iff (Eq (Bool.and a b) .true) (And (Eq a .true) (Eq b .true)))
    (Iff.intro (fun h => (Bool.ne_false_of_eq_true h rfl).elim) (fun h => h.left))
    (Iff.intro (fun h => And.intro rfl h) (fun h => h.right)) a

/-! ## Bits -/

/-- The equality test on bits. -/
def EqTest.bool : EqTest Bool where
  same := Bool.beq
  same_iff := fun a b =>
    Bool.rec (motive := fun b => ∀ a, Iff (Eq (Bool.beq a b) .true) (Eq a b))
      (fun a => Bool.rec (motive := fun a => Iff (Eq (Bool.beq a .false) .true) (Eq a .false))
        (Iff.intro (fun _ => rfl) (fun _ => rfl))
        (Iff.intro (fun h => h.symm) (fun h => h.symm)) a)
      (fun a => Bool.rec (motive := fun a => Iff (Eq (Bool.beq a .true) .true) (Eq a .true))
        (Iff.intro (fun h => h) (fun h => h)) (Iff.intro (fun h => h) (fun h => h)) a) b a

/-- The two bits. -/
def Enumeration.bool : Enumeration Bool where
  test := .bool
  list := .cons .false (.cons .true .nil)
  once := fun i => Bool.rec (motive := fun i =>
    Eq (countTrue (EqTest.bool.same i) (.cons .false (.cons .true .nil))) Nat.zero.succ) rfl rfl i

/-! ## Products -/

/-- The equality test on pairs. -/
def EqTest.prod {I : Type u} {J : Type v} (S : EqTest I) (T : EqTest J) : EqTest (Prod I J) where
  same := fun p q => Bool.and (S.same p.fst q.fst) (T.same p.snd q.snd)
  same_iff := fun p q => (bool_and_iff _ _).trans (Iff.intro
    (fun h => (congrArg (fun i => Prod.mk i p.snd) ((S.same_iff _ _).mp h.left)).trans
      (congrArg (Prod.mk q.fst) ((T.same_iff _ _).mp h.right)))
    (fun h => And.intro ((S.same_iff _ _).mpr (congrArg Prod.fst h))
      ((T.same_iff _ _).mpr (congrArg Prod.snd h))))

/-- The pairs with first entry from one list and second entry from another. -/
def pairs {I : Type u} {J : Type v} (xs : List I) (ys : List J) : List (Prod I J) :=
  List.rec (motive := fun _ => List (Prod I J)) .nil
    (fun x _ rest => imagesThen (Prod.mk x) ys rest) xs

/-- The product of two finite types. -/
def Enumeration.prod {I : Type u} {J : Type v} (S : Enumeration I) (T : Enumeration J) :
    Enumeration (Prod I J) where
  test := S.test.prod T.test
  list := pairs S.list T.list
  once := fun p =>
    (List.rec (motive := fun xs => Eq
        (countTrue ((S.test.prod T.test).same p) (pairs xs T.list))
        (countTrue (S.test.same p.fst) xs)) rfl
      (fun x xs ih =>
        let before := countTrue ((S.test.prod T.test).same p) (pairs xs T.list)
        (countTrue_imagesThen _ _ _ _).trans ((bool_cases (S.test.same p.fst x)).elim
          (fun f => (congrArg (Nat.add before)
              (countTrue_false (fun y => congrArg (fun b => Bool.and b (T.test.same p.snd y)) f)
                T.list)).trans
            (ih.trans (countTrue_cons_false f xs).symm))
          (fun t => (congrArg (Nat.add before)
              ((countTrue_congr (fun y => congrArg (fun b => Bool.and b (T.test.same p.snd y)) t)
                T.list).trans (T.once p.snd))).trans
            ((congrArg Nat.succ ih).trans (countTrue_cons_true t xs).symm)))) S.list).trans
      (S.once p.fst)

/-! ## Sums -/

/-- The comparison of an element of the left part of a disjoint union with any element. -/
def EqTest.sameInl {I : Type u} (S : EqTest I) {J : Type v} (i : I) (q : Sum I J) : Bool :=
  Sum.rec (motive := fun _ => Bool) (S.same i) (fun _ => .false) q

/-- The comparison of an element of the right part of a disjoint union with any element. -/
def EqTest.sameInr {J : Type v} (T : EqTest J) {I : Type u} (j : J) (q : Sum I J) : Bool :=
  Sum.rec (motive := fun _ => Bool) (fun _ => .false) (T.same j) q

/-- The equality test on a disjoint union. -/
def EqTest.sum {I : Type u} {J : Type v} (S : EqTest I) (T : EqTest J) : EqTest (Sum I J) where
  same := fun p q => Sum.rec (motive := fun _ => Bool) (fun i => S.sameInl i q)
    (fun j => T.sameInr j q) p
  same_iff := fun p q => Sum.rec
    (motive := fun p => Iff (Eq (Sum.rec (motive := fun _ => Bool) (fun i => S.sameInl i q)
      (fun j => T.sameInr j q) p) .true) (Eq p q))
    (fun i => Sum.rec (motive := fun q => Iff (Eq (S.sameInl i q) .true) (Eq (Sum.inl i) q))
      (fun k => (S.same_iff i k).trans (Iff.intro (congrArg Sum.inl)
        (fun h => Eq.subst (motive := fun q => Eq i (Sum.rec (motive := fun _ => I)
          (fun k => k) (fun _ => i) q)) h rfl)))
      (fun _ => Iff.intro (fun h => (Bool.ne_false_of_eq_true h rfl).elim)
        (fun h => (Eq.subst (motive := fun q => Eq (Sum.rec (motive := fun _ => Bool)
          (fun _ => .false) (fun _ => .true) q) .false) h rfl).symm)) q)
    (fun j => Sum.rec (motive := fun q => Iff (Eq (T.sameInr j q) .true) (Eq (Sum.inr j) q))
      (fun _ => Iff.intro (fun h => (Bool.ne_false_of_eq_true h rfl).elim)
        (fun h => (Eq.subst (motive := fun q => Eq (Sum.rec (motive := fun _ => Bool)
          (fun _ => .true) (fun _ => .false) q) .false) h rfl).symm))
      (fun k => (T.same_iff j k).trans (Iff.intro (congrArg Sum.inr)
        (fun h => Eq.subst (motive := fun q => Eq j (Sum.rec (motive := fun _ => J)
          (fun _ => j) (fun k => k) q)) h rfl))) q) p

/-- The disjoint union of two finite types. -/
def Enumeration.sum {I : Type u} {J : Type v} (S : Enumeration I) (T : Enumeration J) :
    Enumeration (Sum I J) where
  test := S.test.sum T.test
  list := imagesThen Sum.inl S.list (imagesThen Sum.inr T.list .nil)
  once := fun p =>
    let left (n : Nat) : Nat :=
      n.add (countTrue (fun i => (S.test.sum T.test).same p (.inl i)) S.list)
    (countTrue_imagesThen _ _ _ _).trans
      ((congrArg left (countTrue_imagesThen _ _ _ _)).trans
        (Sum.rec (motive := fun p => Eq
            ((Nat.zero.add (countTrue (fun j => (S.test.sum T.test).same p (.inr j)) T.list)).add
              (countTrue (fun i => (S.test.sum T.test).same p (.inl i)) S.list))
            Nat.zero.succ)
          (fun i => (congrArg (fun n : Nat => (Nat.zero.add n).add
              (countTrue (S.test.same i) S.list))
            (countTrue_false (p := fun _ => Bool.false) (fun _ => rfl) T.list)).trans
              ((Nat.zero_add _).trans (S.once i)))
          (fun j => (congrArg (Nat.add (Nat.zero.add (countTrue (T.test.same j) T.list)))
            (countTrue_false (p := fun _ => Bool.false) (fun _ => rfl) S.list)).trans
              ((Nat.zero_add _).trans (T.once j))) p))

end Omega
