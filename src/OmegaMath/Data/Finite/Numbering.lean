/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Data.Finite.Types
public import OmegaMath.Algebra.BigOperators.Range

/-!
Omega original.

Numberings of the elements that pass a Boolean test, counts read off from such a test, and finite
sums as sums over the range of a numbering.
-/

noncomputable section

@[expose] public section

namespace Omega.FiniteCount

open Omega Omega.FiniteIndex

variable {A : Type u} {B : Type v} {E : A → A → Prop} {F : B → B → Prop}

/-! ### Subtypes -/

/-- Comparing the elements of a subtype in the ambient type is an equivalence relation. -/
theorem withinEquivalence (hE : Equivalence E) (P : A → Prop) : Equivalence (Within E P) :=
  ⟨fun a => hE.refl a.val, fun h => hE.symm h, fun h g => hE.trans h g⟩

/-- A numbering is also one for every equivalent description of the relation. -/
theorem HasNumbering.congr {E' : A → A → Prop} (same : ∀ a b, Iff (E a b) (E' a b)) {n : Nat}
    (h : HasNumbering E n) : HasNumbering E' n :=
  let ⟨enter, back, congr, be, eb⟩ := h
  ⟨enter, back, fun a b e => congr a b ((same a b).mpr e), fun a => (same _ _).mp (be a), eb⟩

/-- If a numbered type has `k` elements with `P`, these can be numbered. -/
theorem HasNumbering.within (hE : Equivalence E) {P : A → Prop} {n k : Nat}
    (h : HasNumbering E n) (count : HasCount E P k) : HasNumbering (Within E P) k :=
  let ⟨_, test, ht⟩ := (hasNumbering_iff hE).mp h
  (hasNumbering_iff (withinEquivalence hE P)).mpr
    ⟨(hasCard_subtype_iff hE).mpr count, fun a b => test a.val b.val, fun a b => ht a.val b.val⟩

/-- **The elements that pass a Boolean test can be numbered**, by at most as many indices. The
test must not tell related elements apart. -/
theorem HasNumbering.subtype (hE : Equivalence E) {n : Nat} (h : HasNumbering E n)
    {T : A → Bool} (hT : ∀ a b, E a b → Eq (T a) (T b)) :
    Exists fun k => And (Nat.le k n) (HasNumbering (Within E (fun a => Eq (T a) .true)) k) :=
  let ⟨k, le, count⟩ := HasCard.count hE (Q := fun a => Eq (T a) .true) (h.hasCard hE)
    (fun a b e t => (hT a b e).symm.trans t)
    (fun a => Bool.rec (motive := fun b => Or (Eq b .true) (Not (Eq b .true)))
      (.inr (fun e => Bool.ne_false_of_eq_true e rfl)) (.inl rfl) (T a))
  ⟨k, le, h.within hE count⟩

/-- Two elements of a subtype with the same value are equal. -/
theorem subtype_ext {P : A → Prop} : (a b : Subtype P) → Eq a.val b.val → Eq a b
  | ⟨x, p⟩, ⟨_, _⟩, e => Eq.rec (motive := fun y _ => ∀ q : P y,
      Eq (Subtype.mk x p) (Subtype.mk y q)) (fun _ => rfl) e _

/-- The same with equality on the type and on the subtype. -/
theorem HasNumbering.subtype_eq {n : Nat} (h : HasNumbering (Eq (α := A)) n) (T : A → Bool) :
    Exists fun k => And (Nat.le k n)
      (HasNumbering (Eq (α := Subtype (fun a => Eq (T a) .true))) k) :=
  let ⟨k, le, number⟩ := HasNumbering.subtype eqEquivalence h (T := T) (fun _ _ e => congrArg T e)
  ⟨k, le, number.congr (fun _ _ => ⟨subtype_ext _ _, congrArg Subtype.val⟩)⟩

/-! ### Counts read off from a test -/

/-- One where the test holds and zero elsewhere. -/
def indicator {A : Type u} (T : A → Bool) (a : A) : Nat :=
  Bool.rec (motive := fun _ => Nat) Nat.zero Nat.zero.succ (T a)

/-- **Counting by a Boolean test.** The sum of the indicator of a test over `P` is the number of
elements with `P` that pass the test. -/
theorem HasSum.count_test (hE : Equivalence E) {P : A → Prop} (hP : Respects E P) {T : A → Bool}
    (hT : ∀ a b, E a b → Eq (T a) (T b)) {s : Nat} (h : HasSum E P (indicator T) s) :
    HasCount E (fun a => And (P a) (Eq (T a) .true)) s :=
  have small {b : Bool} {k : Nat} : Nat.lt k (Bool.rec (motive := fun _ => Nat) Nat.zero
      Nat.zero.succ b) → And (Eq b .true) (Eq k Nat.zero) :=
    Bool.rec (motive := fun b => Nat.lt k (Bool.rec (motive := fun _ => Nat) Nat.zero
        Nat.zero.succ b) → And (Eq b .true) (Eq k Nat.zero))
      (fun l => False.elim (Nat.not_lt_zero k l))
      (fun l => ⟨rfl, Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ l)⟩) b
  have pairs := HasSum.count_pairs hE eqEquivalence (Q := fun a k => Nat.lt k (indicator T a))
    h hP (fun a b k e l => Eq.subst (motive := fun t => Nat.lt k
      (Bool.rec (motive := fun _ => Nat) Nat.zero Nat.zero.succ t)) (hT a b e) l)
    (fun a _ => hasCount_lt (indicator T a))
  HasCount.image hE pairs (fun p => p.fst) (fun _ h => ⟨h.left, (small h.right).left⟩)
    (fun _ _ _ _ e => e.left)
    (fun _ _ h g e => ⟨e, (small h.right).right.trans (small g.right).right.symm⟩)
    (fun a h => ⟨⟨a, Nat.zero⟩, ⟨h.left, Eq.subst (motive := fun t => Nat.lt Nat.zero
      (Bool.rec (motive := fun _ => Nat) Nat.zero Nat.zero.succ t)) h.right.symm
      (Nat.zero_lt_succ _)⟩, hE.refl a⟩)

/-! ### Sums over a range -/

/-- A bijection transports a finite sum: the map `f` carries `P` onto `Q`, preserves and reflects
the relations, and the terms agree along it. -/
theorem HasSum.image (hF : Equivalence F) {P : A → Prop} {Q : B → Prop} {c : A → Nat}
    {d : B → Nat} {s : Nat} (h : HasSum E P c s) (f : A → B) (maps : ∀ a, P a → Q (f a))
    (preserves : ∀ a b, P a → P b → E a b → F (f a) (f b))
    (reflects : ∀ a b, P a → P b → F (f a) (f b) → E a b)
    (onto : ∀ b, Q b → Exists fun a => And (P a) (F b (f a)))
    (terms : ∀ a, P a → Eq (d (f a)) (c a)) : HasSum F Q d s :=
  let ⟨xs, ⟨inP, apart, cover⟩, sum⟩ := h
  ⟨List.map f xs, ⟨fun _ m =>
      let ⟨a, ma, e⟩ := List.mem_map.mp m
      Eq.subst (motive := Q) e (maps a (inP a ma)),
    pairwiseNot_map xs apart (fun a b ha hb => reflects a b (inP a ha) (inP b hb)),
    fun b q =>
      let ⟨a, p, e⟩ := onto b q
      let ⟨c, m, r⟩ := cover a p
      ⟨f c, List.mem_map_of_mem m, hF.trans e (preserves a c p (inP c m) r)⟩⟩,
    (mapped xs (fun a m => terms a (inP a m))).trans sum⟩
where
  /-- The terms along a mapped list. -/
  mapped {A : Type u} {B : Type v} {c : A → Nat} {d : B → Nat} {f : A → B} : (xs : List A) →
      (∀ a, List.Mem a xs → Eq (d (f a)) (c a)) → Eq (sumList d (List.map f xs)) (sumList c xs)
    | .nil, _ => rfl
    | .cons x xs, h => (congrArg (fun t => Nat.add t _) (h x (.head xs))).trans
        (congrArg (Nat.add (c x)) (mapped xs (fun a m => h a (.tail x m))))

/-- The first term of a sum over a range of natural numbers can be split off. -/
theorem sumRange_succ_first (value : Nat → Nat) : (n : Nat) →
    Eq (sumRange Nat.zero Nat.add value n.succ)
      (Nat.add (value Nat.zero) (sumRange Nat.zero Nat.add (fun k => value k.succ) n))
  | .zero => Nat.zero_add _
  | .succ n => (congrArg (fun t => Nat.add t (value n.succ)) (sumRange_succ_first value n)).trans
      (Nat.add_assoc _ _ _)

/-- The sum over all indices below `n` is the sum over the range below `n`. -/
theorem hasSum_index : (n : Nat) → (value : Nat → Nat) →
    HasSum (Eq (α := FiniteIndex n)) (fun _ => True) (fun i => value i.val)
      (sumRange Nat.zero Nat.add value n)
  | .zero, _ => ⟨.nil, ⟨fun _ _ => True.intro, True.intro, fun i _ => False.elim (elimZero i)⟩,
      rfl⟩
  | .succ n, value =>
    let ⟨xs, ⟨_, apart, cover⟩, sum⟩ := hasSum_index n (fun k => value k.succ)
    ⟨.cons .zero (List.map FiniteIndex.succ xs), ⟨fun _ _ => True.intro,
        ⟨fun _ m e => let ⟨j, _, s⟩ := List.mem_map.mp m; zero_ne_succ j (e.trans s.symm),
          pairwiseNot_map xs apart (fun _ _ _ _ e => succ_injective e)⟩,
        all_succ (fun _ => ⟨.zero, .head _, rfl⟩) (fun j _ =>
          let ⟨k, m, e⟩ := cover j True.intro
          ⟨k.succ, .tail _ (List.mem_map_of_mem m), congrArg FiniteIndex.succ e⟩)⟩,
      (congrArg (Nat.add (value Nat.zero))
        ((HasSum.image.mapped (c := fun i : FiniteIndex n => value i.val.succ)
        (d := fun i : FiniteIndex n.succ => value i.val) (f := FiniteIndex.succ) xs
        (fun _ _ => rfl)).trans sum)).trans (sumRange_succ_first value n).symm⟩

/-- **A finite sum is the sum over the range of a numbering.** If `value k` is the term of the
element with number `k`, the sum over the type is the sum of `value` below `n`. The terms of
related elements need not agree. -/
theorem IsNumbering.hasSum (hE : Equivalence E) {n : Nat} {enter : A → FiniteIndex n}
    {back : FiniteIndex n → A} (h : IsNumbering E enter back) {c : A → Nat} {value : Nat → Nat}
    (agree : ∀ i : FiniteIndex n, Eq (value i.val) (c (back i))) :
    HasSum E (fun _ => True) c (sumRange Nat.zero Nat.add value n) :=
  HasSum.image hE (hasSum_index n value) back (fun _ _ => True.intro)
    (fun i _ _ _ e => Eq.subst (motive := fun t => E (back i) (back t)) e (hE.refl _))
    (fun i j _ _ e => (h.right.right i).symm.trans ((h.left _ _ e).trans (h.right.right j)))
    (fun a _ => ⟨enter a, True.intro, hE.symm (h.right.left a)⟩) (fun i _ => (agree i).symm)

/-- If the terms of related elements agree, every value of the sum over the type is the sum over
the range of the numbering. -/
theorem HasSum.eq_sumRange (hE : Equivalence E) {n : Nat} {enter : A → FiniteIndex n}
    {back : FiniteIndex n → A} (h : IsNumbering E enter back) {c : A → Nat}
    (hc : ∀ a b, E a b → Eq (c a) (c b)) {value : Nat → Nat}
    (agree : ∀ i : FiniteIndex n, Eq (value i.val) (c (back i))) {s : Nat}
    (hs : HasSum E (fun _ => True) c s) : Eq s (sumRange Nat.zero Nat.add value n) :=
  HasSum.unique hE hs (h.hasSum hE agree) (fun _ _ _ _ => True.intro) hc

/-- The values of a function on the indices below `n`, continued by `rest`. -/
def alongIndex {A : Type u} (rest : A) (n : Nat) : (FiniteIndex n → A) → Nat → A :=
  Nat.rec (motive := fun n => (FiniteIndex n → A) → Nat → A) (fun _ _ => rest)
    (fun _ along g => Nat.rec (motive := fun _ => A) (g .zero)
      (fun k _ => along (fun i => g i.succ) k)) n

/-- At the position of an index the continued function has the value at that index, so it can
serve as `value` in the two theorems above. -/
theorem alongIndex_val {A : Type u} (rest : A) : (n : Nat) → (g : FiniteIndex n → A) →
    (i : FiniteIndex n) → Eq (alongIndex rest n g i.val) (g i)
  | .zero, _ => fun i => False.elim (elimZero i)
  | .succ n, g => all_succ (p := fun i => Eq (alongIndex rest n.succ g i.val) (g i)) rfl
      (alongIndex_val rest n (fun i => g i.succ))

end Omega.FiniteCount
