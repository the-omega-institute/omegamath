/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Data.Pigeonhole

/-!
Omega original.

Exactly `n` elements up to a relation. A predicate `P` on a type whose elements are compared by
an equivalence relation `E` has count `n` when some list of length `n` enumerates it: every
entry satisfies `P`, no entry is related to a later one, and every element that satisfies `P`
is related to an entry. The list is not part of the data, no equality test is assumed, and the
count is unique. The whole type has `n` elements when the predicate that always holds does.
-/

noncomputable section

@[expose] public section

namespace Omega.FiniteCount

open Omega Omega.Pigeonhole

/-- The list `xs` enumerates `P` modulo `E`: its entries satisfy `P`, no entry is related to a
later one, and every element that satisfies `P` is related to an entry. -/
def Enumerates {A : Type u} (E : A → A → Prop) (P : A → Prop) (xs : List A) : Prop :=
  And (∀ a, List.Mem a xs → P a) (And (PairwiseNot E xs)
    (∀ a, P a → Exists fun b => And (List.Mem b xs) (E a b)))

/-- Exactly `n` elements modulo `E` satisfy `P`. -/
def HasCount {A : Type u} (E : A → A → Prop) (P : A → Prop) (n : Nat) : Prop :=
  Exists fun xs : List A => And (Enumerates E P xs) (Eq xs.length n)

/-- The type has exactly `n` elements modulo `E`. -/
def HasCard {A : Type u} (E : A → A → Prop) (n : Nat) : Prop := HasCount E (fun _ => True) n

/-- At most `n` elements modulo `E` satisfy `P`: a list of length `n`, whose entries need not
satisfy `P` nor differ, has a partner for each of them. -/
def HasAtMost {A : Type u} (E : A → A → Prop) (P : A → Prop) (n : Nat) : Prop :=
  Exists fun xs : List A => And (∀ a, P a → Exists fun b => And (List.Mem b xs) (E a b))
    (Eq xs.length n)

/-- The predicate `P` holds of every element related to one of which it holds. -/
def Respects {A : Type u} (E : A → A → Prop) (P : A → Prop) : Prop :=
  ∀ a b, E a b → P a → P b

/-- Every instance of `P` satisfies `Q` or fails to. -/
def DecidedOn {A : Type u} (P Q : A → Prop) : Prop := ∀ a, P a → Or (Q a) (Not (Q a))

/-- The maps `f` and `g` respect the relations and undo each other up to them: a bijection between
the classes of `E` and those of `F`, with its inverse. -/
def IsBijection {A : Type u} {B : Type v} (E : A → A → Prop) (F : B → B → Prop) (f : A → B)
    (g : B → A) : Prop :=
  And (And (∀ a b, E a b → F (f a) (f b)) (∀ a b, F a b → E (g a) (g b)))
    (And (∀ a, E (g (f a)) a) (∀ b, F (f (g b)) b))

variable {A : Type u} {B : Type v} {E : A → A → Prop} {F : B → B → Prop}

/-- Equality is an equivalence relation. -/
theorem eqEquivalence : Equivalence (Eq (α := A)) := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

/-! ### Lists with pairwise unrelated entries -/

private theorem mem_append_cases {a : A} {xs ys : List A} (h : List.Mem a (List.append xs ys)) :
    Or (List.Mem a xs) (List.Mem a ys) := List.mem_append.mp h

/-- Two lists with pairwise unrelated entries and no relation between them can be joined. -/
theorem pairwiseNot_append {ys : List A} (hy : PairwiseNot E ys) : (xs : List A) →
    PairwiseNot E xs → (∀ a b, List.Mem a xs → List.Mem b ys → Not (E a b)) →
    PairwiseNot E (List.append xs ys)
  | .nil, _, _ => hy
  | .cons x xs, hx, apart => ⟨fun b hb => match mem_append_cases hb with
      | .inl m => hx.left _ m
      | .inr m => apart x b (.head xs) m,
    pairwiseNot_append hy xs hx.right (fun a b ha hb => apart a b (.tail x ha) hb)⟩

/-- A map that reflects the relation on the entries keeps them pairwise unrelated. -/
theorem pairwiseNot_map {f : A → B} : (xs : List A) → PairwiseNot E xs →
    (∀ a b, List.Mem a xs → List.Mem b xs → F (f a) (f b) → E a b) →
    PairwiseNot F (List.map f xs)
  | .nil, _, _ => True.intro
  | .cons x xs, hx, reflect => ⟨fun _ hb =>
      let ⟨a, ha, e⟩ := List.mem_map.mp hb
      fun r => hx.left a ha (reflect x a (.head xs) (.tail x ha)
        (Eq.subst (motive := fun t => F (f x) t) e.symm r)),
    pairwiseNot_map xs hx.right (fun a b ha hb => reflect a b (.tail x ha) (.tail x hb))⟩

/-- Two entries of a list with pairwise unrelated entries are equal or unrelated. -/
theorem eq_or_not_rel (h : Equivalence E) {a b : A} : (xs : List A) → PairwiseNot E xs →
    List.Mem a xs → List.Mem b xs → Or (Eq a b) (Not (E a b))
  | .nil, _, ha, _ => False.elim (List.not_mem_nil ha)
  | .cons _ xs, hx, ha, hb =>
    match List.eq_or_mem_of_mem_cons ha, List.eq_or_mem_of_mem_cons hb with
    | .inl p, .inl q => .inl (p.trans q.symm)
    | .inl p, .inr q => .inr (Eq.subst (motive := fun t => Not (E t b)) p.symm (hx.left b q))
    | .inr p, .inl q => .inr (fun r => hx.left a p
        (Eq.subst (motive := fun t => E t a) q (h.symm r)))
    | .inr p, .inr q => eq_or_not_rel h xs hx.right p q

/-- If every entry satisfies `Q` or `S`, some entry satisfies `Q` or all satisfy `S`. -/
theorem exists_or_forall {Q S : A → Prop} : (xs : List A) →
    (∀ a, List.Mem a xs → Or (Q a) (S a)) →
    Or (Exists fun a => And (List.Mem a xs) (Q a)) (∀ a, List.Mem a xs → S a)
  | .nil, _ => .inr (fun _ h => False.elim (List.not_mem_nil h))
  | .cons x xs, h => match h x (.head xs), exists_or_forall xs (fun a ha => h a (.tail x ha)) with
    | .inl q, _ => .inl ⟨x, .head xs, q⟩
    | .inr _, .inl ⟨a, m, q⟩ => .inl ⟨a, .tail x m, q⟩
    | .inr s, .inr all => .inr (fun a ha => match List.eq_or_mem_of_mem_cons ha with
      | .inl e => Eq.subst (motive := S) e.symm s
      | .inr m => all a m)

/-- A list with pairwise unrelated entries splits along a predicate decided on its entries. -/
private theorem split_list {Q : A → Prop} : (xs : List A) → PairwiseNot E xs →
    (∀ a, List.Mem a xs → Or (Q a) (Not (Q a))) →
    Exists fun ys : List A => Exists fun zs : List A =>
      And (And (PairwiseNot E ys) (∀ a, Iff (List.Mem a ys) (And (List.Mem a xs) (Q a))))
        (And (And (PairwiseNot E zs)
            (∀ a, Iff (List.Mem a zs) (And (List.Mem a xs) (Not (Q a)))))
          (Eq (ys.length.add zs.length) xs.length))
  | .nil, _, _ =>
    let none (S : A → Prop) (a : A) : Iff (List.Mem a .nil) (And (List.Mem a .nil) (S a)) :=
      ⟨fun h => False.elim (List.not_mem_nil h), fun h => h.left⟩
    ⟨.nil, .nil, ⟨True.intro, none Q⟩, ⟨True.intro, none (fun a => Not (Q a))⟩, rfl⟩
  | .cons x xs, hx, dec =>
    let ⟨ys, zs, ⟨py, my⟩, ⟨pz, mz⟩, len⟩ := split_list xs hx.right (fun a ha => dec a (.tail x ha))
    let extend {S : A → Prop} {l : List A} (m : ∀ a, Iff (List.Mem a l) (And (List.Mem a xs) (S a)))
        (s : S x) (a : A) :
        Iff (List.Mem a (.cons x l)) (And (List.Mem a (.cons x xs)) (S a)) :=
      ⟨fun h => match List.eq_or_mem_of_mem_cons h with
        | .inl e => ⟨List.mem_cons.mpr (.inl e), Eq.subst (motive := S) e.symm s⟩
        | .inr h => ⟨.tail x ((m a).mp h).left, ((m a).mp h).right⟩,
      fun h => match List.eq_or_mem_of_mem_cons h.left with
        | .inl e => List.mem_cons.mpr (.inl e)
        | .inr k => .tail x ((m a).mpr ⟨k, h.right⟩)⟩
    let skip {S : A → Prop} {l : List A} (m : ∀ a, Iff (List.Mem a l) (And (List.Mem a xs) (S a)))
        (s : Not (S x)) (a : A) : Iff (List.Mem a l) (And (List.Mem a (.cons x xs)) (S a)) :=
      ⟨fun h => ⟨.tail x ((m a).mp h).left, ((m a).mp h).right⟩,
      fun h => match List.eq_or_mem_of_mem_cons h.left with
        | .inl e => False.elim (s (Eq.subst (motive := S) e h.right))
        | .inr k => (m a).mpr ⟨k, h.right⟩⟩
    match dec x (.head xs) with
    | .inl q => ⟨.cons x ys, zs, ⟨⟨fun b hb => hx.left b ((my b).mp hb).left, py⟩, extend my q⟩,
        ⟨pz, skip mz (fun n => n q)⟩,
        (Nat.succ_add ys.length zs.length).trans (congrArg Nat.succ len)⟩
    | .inr q => ⟨ys, .cons x zs, ⟨py, skip my q⟩,
        ⟨⟨fun b hb => hx.left b ((mz b).mp hb).left, pz⟩, extend mz q⟩, congrArg Nat.succ len⟩

/-! ### The count is unique and monotone -/

/-- **An injection never decreases a count.** If every element with `P` is matched by `R` with
an element with `Q`, and matches of two elements are related only if the elements are, then the
count of `P` is at most any upper bound for `Q`. The matching need not be a function. -/
theorem le_of_matching (hF : Equivalence F) {P : A → Prop} {Q : B → Prop} {m n : Nat}
    (R : A → B → Prop) (total : ∀ a, P a → Exists fun b => And (Q b) (R a b))
    (injective : ∀ a a' b b', P a → P a' → R a b → R a' b' → F b b' → E a a')
    (hP : HasCount E P m) (hQ : HasAtMost F Q n) : Nat.le m n :=
  let ⟨xs, ⟨inP, apart, _⟩, lx⟩ := hP
  let ⟨ys, cover, ly⟩ := hQ
  have bound : Nat.le xs.length ys.length :=
    match Nat.lt_or_ge ys.length xs.length with
    | .inr g => g
    | .inl l =>
      let ⟨i, j, _, lt, _, _, ⟨a, ia, b, rb, fb⟩, ⟨a', ia', b', rb', fb'⟩⟩ :=
        exists_shared ys (fun i c => Exists fun a => And (IsEntry a xs i)
          (Exists fun b => And (R a b) (F b c)))
          (fun i hi =>
            let ⟨a, ma, ia⟩ := exists_isEntry xs i (Nat.lt_of_le_of_lt hi l)
            let ⟨b, qb, rb⟩ := total a (inP a ma)
            let ⟨c, mc, fc⟩ := cover b qb
            ⟨c, mc, a, ia, b, rb, fc⟩)
      False.elim (not_rel_of_pairwiseNot xs apart i j lt ia ia'
        (injective a a' b b' (inP a (mem_of_isEntry xs i ia)) (inP a' (mem_of_isEntry xs j ia'))
          rb rb' (hF.trans fb (hF.symm fb'))))
  Eq.subst (motive := fun t => Nat.le t n) lx (Eq.subst (motive := Nat.le xs.length) ly bound)

/-- A count is an upper bound. -/
theorem HasCount.atMost {P : A → Prop} {n : Nat} (h : HasCount E P n) : HasAtMost E P n :=
  let ⟨xs, ⟨_, _, cover⟩, len⟩ := h
  ⟨xs, cover, len⟩

/-- An upper bound for a predicate bounds every smaller predicate. -/
theorem HasAtMost.mono {P Q : A → Prop} {n : Nat} (hQ : HasAtMost E Q n) (sub : ∀ a, P a → Q a) :
    HasAtMost E P n :=
  let ⟨xs, cover, len⟩ := hQ
  ⟨xs, fun a h => cover a (sub a h), len⟩

/-- Upper bounds for two predicates add up to an upper bound for their union. -/
theorem HasAtMost.union {P Q : A → Prop} {m n : Nat} (hP : HasAtMost E P m)
    (hQ : HasAtMost E Q n) : HasAtMost E (fun a => Or (P a) (Q a)) (Nat.add m n) :=
  let ⟨xs, cx, lx⟩ := hP
  let ⟨ys, cy, ly⟩ := hQ
  ⟨List.append xs ys, fun a h => match h with
    | .inl p => let ⟨b, m, e⟩ := cx a p; ⟨b, List.mem_append.mpr (.inl m), e⟩
    | .inr q => let ⟨b, m, e⟩ := cy a q; ⟨b, List.mem_append.mpr (.inr m), e⟩,
    (List.length_append).trans ((congrArg (fun t => Nat.add t ys.length) lx).trans
      (congrArg (Nat.add m) ly))⟩

/-- A count is at most every upper bound. -/
theorem le_of_atMost (hE : Equivalence E) {P : A → Prop} {m n : Nat} (hP : HasCount E P m)
    (hQ : HasAtMost E P n) : Nat.le m n :=
  le_of_matching hE (Eq (α := A)) (fun a h => ⟨a, h, rfl⟩)
    (fun _ _ _ _ _ _ p q r => Eq.subst (motive := fun t => E t _) p.symm
      (Eq.subst (motive := E _) q.symm r)) hP hQ

/-- The count of a predicate is at most the count of any larger predicate. -/
theorem HasCount.le_of_imp (hE : Equivalence E) {P Q : A → Prop} {m n : Nat}
    (hP : HasCount E P m) (hQ : HasCount E Q n) (sub : ∀ a, P a → Q a) : Nat.le m n :=
  le_of_atMost hE hP (hQ.atMost.mono sub)

/-- **The count does not depend on the enumeration.** -/
theorem HasCount.unique (hE : Equivalence E) {P : A → Prop} {m n : Nat}
    (h : HasCount E P m) (g : HasCount E P n) : Eq m n :=
  Nat.le_antisymm (h.le_of_imp hE g (fun _ p => p)) (g.le_of_imp hE h (fun _ p => p))

/-- **An injection from `m` elements into `n` elements gives `m ≤ n`.** It only has to be
injective up to the relations, on the elements that are counted. -/
theorem HasCount.le_of_injective (hF : Equivalence F) {P : A → Prop} {Q : B → Prop} {m n : Nat}
    (f : A → B) (maps : ∀ a, P a → Q (f a))
    (injective : ∀ a b, P a → P b → F (f a) (f b) → E a b)
    (hP : HasCount E P m) (hQ : HasCount F Q n) : Nat.le m n :=
  le_of_matching hF (fun a b => Eq (f a) b) (fun a h => ⟨f a, maps a h, rfl⟩)
    (fun a b _ _ ha hb p q r => injective a b ha hb
      (Eq.subst (motive := fun t => F t (f b)) p.symm (Eq.subst (motive := F _) q.symm r)))
    hP hQ.atMost

/-! ### Transport -/

/-- Equivalent predicates have the same counts. -/
theorem HasCount.congr {P Q : A → Prop} {n : Nat} (h : HasCount E P n)
    (same : ∀ a, Iff (P a) (Q a)) : HasCount E Q n :=
  let ⟨xs, ⟨inP, apart, cover⟩, len⟩ := h
  ⟨xs, ⟨fun a m => (same a).mp (inP a m), apart, fun a q => cover a ((same a).mpr q)⟩, len⟩

/-- **A bijection transports the count.** The map `f` sends `P` into `Q`, preserves and reflects
the relations on `P`, and reaches every element with `Q` up to its relation. -/
theorem HasCount.image (hF : Equivalence F) {P : A → Prop} {Q : B → Prop} {n : Nat}
    (h : HasCount E P n) (f : A → B) (maps : ∀ a, P a → Q (f a))
    (preserves : ∀ a b, P a → P b → E a b → F (f a) (f b))
    (reflects : ∀ a b, P a → P b → F (f a) (f b) → E a b)
    (onto : ∀ b, Q b → Exists fun a => And (P a) (F b (f a))) : HasCount F Q n :=
  let ⟨xs, ⟨inP, apart, cover⟩, len⟩ := h
  ⟨List.map f xs, ⟨fun _ m =>
      let ⟨a, ma, e⟩ := List.mem_map.mp m
      Eq.subst (motive := Q) e (maps a (inP a ma)),
    pairwiseNot_map xs apart (fun a b ha hb => reflects a b (inP a ha) (inP b hb)),
    fun b q =>
      let ⟨a, p, e⟩ := onto b q
      let ⟨c, m, r⟩ := cover a p
      ⟨f c, List.mem_map_of_mem m, hF.trans e (preserves a c p (inP c m) r)⟩⟩,
    (List.length_map f).trans len⟩

/-- The inverse of a bijection is a bijection. -/
theorem IsBijection.inverse {f : A → B} {g : B → A} (h : IsBijection E F f g) :
    IsBijection F E g f :=
  ⟨⟨h.left.right, h.left.left⟩, h.right.right, h.right.left⟩

/-- A bijection sends only related elements to related ones. -/
theorem IsBijection.reflects (hE : Equivalence E) {f : A → B} {g : B → A}
    (h : IsBijection E F f g) {a b : A} (r : F (f a) (f b)) : E a b :=
  hE.trans (hE.symm (h.right.left a)) (hE.trans (h.left.right _ _ r) (h.right.left b))

/-- A type in bijection with a type of `n` elements has `n` elements. -/
theorem HasCard.of_bijection (hE : Equivalence E) (hF : Equivalence F) {n : Nat}
    (hA : HasCard E n) {f : A → B} {g : B → A} (h : IsBijection E F f g) : HasCard F n :=
  HasCount.image hF hA f (fun _ _ => True.intro) (fun a b _ _ => h.left.left a b)
    (fun _ _ _ _ r => h.reflects hE r) (fun b _ => ⟨g b, True.intro, hF.symm (h.right.right b)⟩)

/-- **Two finite types with a bijection between them have the same number of elements.** -/
theorem HasCard.eq_of_bijection (hE : Equivalence E) (hF : Equivalence F) {m n : Nat}
    (hA : HasCard E m) (hB : HasCard F n) {f : A → B} {g : B → A} (h : IsBijection E F f g) :
    Eq m n :=
  HasCount.unique hF (hA.of_bijection hE hF h) hB

/-! ### Small counts -/

/-- A predicate that never holds has count zero. -/
theorem hasCount_zero {P : A → Prop} (none : ∀ a, Not (P a)) : HasCount E P Nat.zero :=
  ⟨.nil, ⟨fun _ h => False.elim (List.not_mem_nil h), True.intro, fun a h => False.elim (none a h)⟩,
    rfl⟩

/-- A predicate that holds exactly of the elements related to one element has count one. -/
theorem hasCount_one {P : A → Prop} (a : A) (ha : P a) (only : ∀ b, P b → E b a) :
    HasCount E P Nat.zero.succ :=
  ⟨.cons a .nil, ⟨fun _ h => match List.eq_or_mem_of_mem_cons h with
      | .inl e => Eq.subst (motive := P) e.symm ha
      | .inr m => False.elim (List.not_mem_nil m),
    ⟨fun _ h => False.elim (List.not_mem_nil h), True.intro⟩,
    fun b h => ⟨a, .head .nil, only b h⟩⟩, rfl⟩

/-- A predicate has count zero exactly when nothing satisfies it. -/
theorem hasCount_zero_iff {P : A → Prop} : Iff (HasCount E P Nat.zero) (∀ a, Not (P a)) :=
  ⟨fun ⟨_, ⟨_, _, cover⟩, len⟩ a h =>
      let ⟨_, m, _⟩ := cover a h
      List.not_mem_nil (Eq.subst (motive := List.Mem _) (List.eq_nil_of_length_eq_zero len) m),
    hasCount_zero⟩

/-- A predicate with a positive count is satisfied, and conversely. -/
theorem HasCount.pos_iff {P : A → Prop} {n : Nat} (h : HasCount E P n) :
    Iff (Nat.lt Nat.zero n) (Exists P) :=
  let ⟨_, ⟨inP, _, cover⟩, len⟩ := h
  ⟨fun p =>
      let ⟨a, m⟩ := List.length_pos_iff_exists_mem.mp
        (Eq.subst (motive := Nat.lt Nat.zero) len.symm p)
      ⟨a, inP a m⟩,
    fun ⟨a, p⟩ =>
      let ⟨_, m, _⟩ := cover a p
      Eq.subst (motive := Nat.lt Nat.zero) len (List.length_pos_of_mem m)⟩

/-- **Counts of disjoint predicates add.** Disjoint means that no element of the first is
related to an element of the second. -/
theorem HasCount.union {P Q : A → Prop} {m n : Nat} (hP : HasCount E P m) (hQ : HasCount E Q n)
    (disjoint : ∀ a b, P a → Q b → Not (E a b)) :
    HasCount E (fun a => Or (P a) (Q a)) (Nat.add m n) :=
  let ⟨xs, ⟨inP, px, cx⟩, lx⟩ := hP
  let ⟨ys, ⟨inQ, py, cy⟩, ly⟩ := hQ
  let ⟨_, _, _⟩ := HasAtMost.union (E := E) ⟨xs, cx, rfl⟩ ⟨ys, cy, rfl⟩
  ⟨List.append xs ys, ⟨fun a h => match mem_append_cases h with
      | .inl m => .inl (inP a m)
      | .inr m => .inr (inQ a m),
    pairwiseNot_append py xs px (fun a b ha hb => disjoint a b (inP a ha) (inQ b hb)),
    fun a h => match h with
      | .inl p => let ⟨b, m, e⟩ := cx a p; ⟨b, List.mem_append.mpr (.inl m), e⟩
      | .inr q => let ⟨b, m, e⟩ := cy a q; ⟨b, List.mem_append.mpr (.inr m), e⟩⟩,
    (List.length_append).trans ((congrArg (fun t => Nat.add t ys.length) lx).trans
      (congrArg (Nat.add m) ly))⟩

/-! ### Decisions -/

/-- **Finite search.** If a counted predicate `P` is covered by `Q` and `S`, and `S` respects the
relation, then some element with `P` satisfies `Q`, or every element with `P` satisfies `S`. -/
theorem HasCount.exists_or_forall (hE : Equivalence E) {P Q S : A → Prop} {n : Nat}
    (h : HasCount E P n) (hS : Respects E S) (cases : ∀ a, P a → Or (Q a) (S a)) :
    Or (Exists fun a => And (P a) (Q a)) (∀ a, P a → S a) :=
  let ⟨xs, ⟨inP, _, cover⟩, _⟩ := h
  match FiniteCount.exists_or_forall xs (fun a m => cases a (inP a m)) with
  | .inl ⟨a, m, q⟩ => .inl ⟨a, inP a m, q⟩
  | .inr all => .inr (fun a p => let ⟨b, m, e⟩ := cover a p; hS b a (hE.symm e) (all b m))

/-- **A finite count decides the relation.** Two elements that are counted are related or not. -/
theorem HasCount.rel_or_not (hE : Equivalence E) {P : A → Prop} {n : Nat} (h : HasCount E P n)
    {a b : A} (ha : P a) (hb : P b) : Or (E a b) (Not (E a b)) :=
  let ⟨xs, ⟨_, apart, cover⟩, _⟩ := h
  let ⟨_, mc, ec⟩ := cover a ha
  let ⟨_, md, ed⟩ := cover b hb
  match eq_or_not_rel hE xs apart mc md with
  | .inl e => .inl (hE.trans ec (Eq.subst (motive := fun t => E t b) e.symm (hE.symm ed)))
  | .inr no => .inr (fun r => no (hE.trans (hE.symm ec) (hE.trans r ed)))

/-- On a finite type, a predicate that respects the relation and has a count is decided at every
element. -/
theorem HasCount.or_not (hE : Equivalence E) {P : A → Prop} {n k : Nat} (h : HasCount E P n)
    (hA : HasCard E k) (hP : Respects E P) (a : A) : Or (P a) (Not (P a)) :=
  let ⟨xs, ⟨inP, _, cover⟩, _⟩ := h
  match FiniteCount.exists_or_forall (Q := E a) (S := fun b => Not (E a b)) xs
      (fun b _ => HasCount.rel_or_not hE hA (a := a) (b := b) True.intro True.intro) with
  | .inl ⟨b, m, e⟩ => .inl (hP b a (hE.symm e) (inP b m))
  | .inr no => .inr (fun p => let ⟨b, m, e⟩ := cover a p; no b m e)

/-- **A decided predicate splits a count.** The counts of the part where `Q` holds and of the
part where it fails exist and add up to the whole. -/
theorem HasCount.split (hE : Equivalence E) {P Q : A → Prop} {n : Nat} (h : HasCount E P n)
    (hQ : Respects E Q) (decided : DecidedOn P Q) :
    Exists fun j => Exists fun k => And (HasCount E (fun a => And (P a) (Q a)) j)
      (And (HasCount E (fun a => And (P a) (Not (Q a))) k) (Eq (Nat.add j k) n)) :=
  let ⟨xs, ⟨inP, apart, cover⟩, len⟩ := h
  let ⟨ys, zs, ⟨py, my⟩, ⟨pz, mz⟩, sum⟩ := split_list xs apart (fun a m => decided a (inP a m))
  ⟨ys.length, zs.length,
    ⟨ys, ⟨fun a m => let k := (my a).mp m; ⟨inP a k.left, k.right⟩, py, fun a p =>
      let ⟨b, m, e⟩ := cover a p.left
      ⟨b, (my b).mpr ⟨m, hQ a b e p.right⟩, e⟩⟩, rfl⟩,
    ⟨zs, ⟨fun a m => let k := (mz a).mp m; ⟨inP a k.left, k.right⟩, pz, fun a p =>
      let ⟨b, m, e⟩ := cover a p.left
      ⟨b, (mz b).mpr ⟨m, fun q => p.right (hQ b a (hE.symm e) q)⟩, e⟩⟩, rfl⟩,
    sum.trans len⟩

/-- **The subtype cut out by a decided predicate is finite**, with at most as many elements. -/
theorem HasCard.count (hE : Equivalence E) {Q : A → Prop} {n : Nat} (h : HasCard E n)
    (hQ : Respects E Q) (decided : ∀ a, Or (Q a) (Not (Q a))) :
    Exists fun k => And (Nat.le k n) (HasCount E Q k) :=
  let ⟨j, k, hj, _, sum⟩ := HasCount.split hE h hQ (fun a _ => decided a)
  ⟨j, Eq.subst (motive := Nat.le j) sum (Nat.le_add_right j k),
    hj.congr (fun _ => ⟨fun q => q.right, fun q => ⟨True.intro, q⟩⟩)⟩

/-- The counts of a predicate and of its negation add up to the size of the type. -/
theorem HasCard.count_add_count_not (hE : Equivalence E) {Q : A → Prop} {n j k : Nat}
    (h : HasCard E n) (hQ : Respects E Q) (hj : HasCount E Q j)
    (hk : HasCount E (fun a => Not (Q a)) k) : Eq (Nat.add j k) n :=
  HasCount.unique hE (HasCount.congr (hj.union hk (fun a b q nq e => nq (hQ a b e q)))
    (fun a => ⟨fun _ => True.intro, fun _ => hj.or_not hE h hQ a⟩)) h

/-- If the larger of two predicates has an element that the smaller one misses, its count is
larger. -/
theorem HasCount.lt_of_imp (hE : Equivalence E) {P Q : A → Prop} {m n : Nat}
    (hP : HasCount E P m) (hQ : HasCount E Q n) (sub : ∀ a, P a → Q a) (respects : Respects E P)
    {b : A} (qb : Q b) (missed : Not (P b)) : Nat.lt m n :=
  le_of_atMost hE (HasCount.union hP (hasCount_one (E := E) (P := fun a => E a b) b (hE.refl b)
      (fun _ e => e)) (fun a _ p e r => missed (respects a b (hE.trans r e) p)))
    (HasAtMost.mono (Q := fun a => Exists fun c => And (Q c) (E a c))
      (let ⟨xs, ⟨_, _, cover⟩, len⟩ := hQ
      ⟨xs, fun _ ⟨c, q, e⟩ => let ⟨d, m, r⟩ := cover c q; ⟨d, m, hE.trans e r⟩, len⟩)
      (fun a h => match h with
        | .inl p => ⟨a, sub a p, hE.refl a⟩
        | .inr e => ⟨b, qb, e⟩))

/-- A predicate with the same count as a larger one agrees with it. -/
theorem HasCount.imp_of_eq (hE : Equivalence E) {P Q : A → Prop} {n : Nat}
    (hP : HasCount E P n) (hQ : HasCount E Q n) (sub : ∀ a, P a → Q a) (respects : Respects E P)
    {b : A} (qb : Q b) : P b :=
  let ⟨xs, ⟨inP, _, cover⟩, _⟩ := hP
  match FiniteCount.exists_or_forall (Q := E b) (S := fun a => Not (E b a)) xs
      (fun a m => HasCount.rel_or_not hE hQ qb (sub a (inP a m))) with
  | .inl ⟨a, m, e⟩ => respects a b (hE.symm e) (inP a m)
  | .inr no => False.elim (Nat.lt_irrefl n (HasCount.lt_of_imp hE hP hQ sub respects qb
      (fun p => let ⟨a, m, e⟩ := cover b p; no a m e)))

/-- An injection between equally many elements is onto, up to the relation. -/
theorem HasCount.onto_of_injective (hF : Equivalence F) {P : A → Prop}
    {Q : B → Prop} {n : Nat} (f : A → B) (maps : ∀ a, P a → Q (f a))
    (preserves : ∀ a b, P a → P b → E a b → F (f a) (f b))
    (injective : ∀ a b, P a → P b → F (f a) (f b) → E a b) (respects : Respects F Q)
    (hP : HasCount E P n) (hQ : HasCount F Q n) {b : B} (qb : Q b) :
    Exists fun a => And (P a) (F b (f a)) :=
  let reached (b : B) : Prop := Exists fun a => And (P a) (F b (f a))
  have image : HasCount F reached n :=
    HasCount.image hF hP f (fun a p => ⟨a, p, hF.refl _⟩) preserves injective (fun _ h => h)
  HasCount.imp_of_eq hF image hQ (fun _ ⟨a, p, e⟩ => respects _ _ (hF.symm e) (maps a p))
    (fun _ _ e ⟨a, p, r⟩ => ⟨a, p, hF.trans (hF.symm e) r⟩) qb

end Omega.FiniteCount
