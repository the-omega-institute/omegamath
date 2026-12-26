/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Data.Finite.Count

/-!
Omega original.

Sums over finite types and counts of pairs. The number of pairs whose second entry lies in a
fibre over the first is the sum of the sizes of the fibres, so sums do not depend on the
enumeration, counting pairs by rows and by columns gives the same number, and some element is
at most the average.
-/

noncomputable section

@[expose] public section

namespace Omega.FiniteCount

open Omega Omega.Pigeonhole

variable {A : Type u} {B : Type v} {E : A → A → Prop} {F : B → B → Prop}

/-! ### Sums over lists -/

/-- The sum of `c` over the entries of a list. -/
def sumList {A : Type u} (c : A → Nat) : List A → Nat :=
  List.rec (motive := fun _ => Nat) .zero (fun a _ sum => Nat.add (c a) sum)

/-- Summing larger terms gives a larger sum. -/
theorem sumList_le {c d : A → Nat} : (xs : List A) → (∀ a, List.Mem a xs → Nat.le (c a) (d a)) →
    Nat.le (sumList c xs) (sumList d xs)
  | .nil, _ => Nat.le_refl _
  | .cons x xs, h => Nat.add_le_add (h x (.head xs)) (sumList_le xs (fun a m => h a (.tail x m)))

/-- Sums of equal terms are equal. -/
theorem sumList_congr {c d : A → Nat} (xs : List A)
    (h : ∀ a, List.Mem a xs → Eq (c a) (d a)) : Eq (sumList c xs) (sumList d xs) :=
  Nat.le_antisymm
    (sumList_le xs (fun a m => Eq.subst (motive := Nat.le (c a)) (h a m) (Nat.le_refl _)))
    (sumList_le xs (fun a m => Eq.subst (motive := Nat.le (d a)) (h a m).symm (Nat.le_refl _)))

/-- A constant term is added once per entry. -/
theorem sumList_const (k : Nat) : (xs : List A) →
    Eq (sumList (fun _ => k) xs) (Nat.mul xs.length k)
  | .nil => (Nat.zero_mul k).symm
  | .cons _ xs => (congrArg (Nat.add k) (sumList_const k xs)).trans
      ((Nat.add_comm k _).trans (Nat.succ_mul xs.length k).symm)

/-- The sum of termwise sums is the sum of the sums. -/
theorem sumList_add (c d : A → Nat) : (xs : List A) →
    Eq (sumList (fun a => Nat.add (c a) (d a)) xs) (Nat.add (sumList c xs) (sumList d xs))
  | .nil => rfl
  | .cons x xs => (congrArg (Nat.add (Nat.add (c x) (d x))) (sumList_add c d xs)).trans
      (Nat.add_add_add_comm (c x) (d x) (sumList c xs) (sumList d xs))

/-- A common factor can be taken out of a sum. -/
theorem sumList_mul (k : Nat) (c : A → Nat) : (xs : List A) →
    Eq (sumList (fun a => Nat.mul k (c a)) xs) (Nat.mul k (sumList c xs))
  | .nil => rfl
  | .cons x xs => (congrArg (Nat.add (Nat.mul k (c x))) (sumList_mul k c xs)).trans
      (Nat.mul_add k (c x) (sumList c xs)).symm

/-- **The order of two finite summations can be exchanged.** -/
theorem sumList_comm (c : A → B → Nat) (ys : List B) : (xs : List A) →
    Eq (sumList (fun a => sumList (c a) ys) xs) (sumList (fun b => sumList (fun a => c a b) xs) ys)
  | .nil => ((sumList_const Nat.zero ys).trans (Nat.mul_zero ys.length)).symm
  | .cons x xs => (congrArg (Nat.add (sumList (c x) ys)) (sumList_comm c ys xs)).trans
      (sumList_add (c x) (fun b => sumList (fun a => c a b) xs) ys).symm

/-- A nonempty list has an entry at which `c` is smallest. -/
theorem exists_least (c : A → Nat) : (x : A) → (xs : List A) →
    Exists fun a => And (List.Mem a (.cons x xs))
      (∀ b, List.Mem b (.cons x xs) → Nat.le (c a) (c b))
  | x, .nil => ⟨x, .head .nil, fun _ m => match List.eq_or_mem_of_mem_cons m with
      | .inl e => Eq.subst (motive := fun t => Nat.le (c x) (c t)) e.symm (Nat.le_refl _)
      | .inr m => False.elim (List.not_mem_nil m)⟩
  | x, .cons y ys =>
    let ⟨a, m, least⟩ := exists_least c y ys
    match Nat.le_total (c x) (c a) with
    | .inl l => ⟨x, .head _, fun b m => match List.eq_or_mem_of_mem_cons m with
      | .inl e => Eq.subst (motive := fun t => Nat.le (c x) (c t)) e.symm (Nat.le_refl _)
      | .inr m => Nat.le_trans l (least b m)⟩
    | .inr l => ⟨a, .tail x m, fun b m => match List.eq_or_mem_of_mem_cons m with
      | .inl e => Eq.subst (motive := fun t => Nat.le (c a) (c t)) e.symm l
      | .inr m => least b m⟩

/-! ### Pairs -/

/-- Pairs are compared entry by entry. -/
def Both {A : Type u} {B : Type v} (E : A → A → Prop) (F : B → B → Prop) (p q : Prod A B) : Prop :=
  And (E p.fst q.fst) (F p.snd q.snd)

/-- Comparing pairs entry by entry is an equivalence relation. -/
theorem bothEquivalence (hE : Equivalence E) (hF : Equivalence F) : Equivalence (Both E F) :=
  ⟨fun p => ⟨hE.refl p.fst, hF.refl p.snd⟩, fun h => ⟨hE.symm h.left, hF.symm h.right⟩,
    fun h g => ⟨hE.trans h.left g.left, hF.trans h.right g.right⟩⟩

/-- The pairs with first entry related to an entry of `xs` and second entry in the fibre. -/
private def Over {A : Type u} {B : Type v} (E : A → A → Prop) (Q : A → B → Prop) (xs : List A)
    (p : Prod A B) : Prop :=
  And (Exists fun a => And (List.Mem a xs) (E p.fst a)) (Q p.fst p.snd)

private theorem over_nil {Q : A → B → Prop} : HasCount (Both E F) (Over E Q .nil) Nat.zero :=
  hasCount_zero (fun _ ⟨⟨_, m, _⟩, _⟩ => List.not_mem_nil m)

private theorem over_cons (hE : Equivalence E) (hF : Equivalence F) {Q : A → B → Prop}
    (hQ : ∀ a a' b, E a a' → Q a b → Q a' b) {x : A} {xs : List A}
    (apart : ∀ a, List.Mem a xs → Not (E x a)) {m n : Nat} (hx : HasCount F (Q x) m)
    (hxs : HasCount (Both E F) (Over E Q xs) n) :
    HasCount (Both E F) (Over E Q (.cons x xs)) (Nat.add m n) :=
  have fibre : HasCount (Both E F) (fun p => And (E p.fst x) (Q p.fst p.snd)) m :=
    HasCount.image (bothEquivalence hE hF) hx (fun b => ⟨x, b⟩) (fun _ q => ⟨hE.refl x, q⟩)
      (fun _ _ _ _ r => ⟨hE.refl x, r⟩) (fun _ _ _ _ r => r.right)
      (fun p h => ⟨p.snd, hQ _ _ _ h.left h.right, h.left, hF.refl _⟩)
  HasCount.congr (HasCount.union fibre hxs (fun _ _ h ⟨⟨a, m, e⟩, _⟩ r =>
      apart a m (hE.trans (hE.symm h.left) (hE.trans r.left e))))
    (fun _ => ⟨fun h => match h with
        | .inl h => ⟨⟨x, .head xs, h.left⟩, h.right⟩
        | .inr ⟨⟨a, m, e⟩, q⟩ => ⟨⟨a, .tail x m, e⟩, q⟩,
      fun ⟨⟨a, m, e⟩, q⟩ => match List.eq_or_mem_of_mem_cons m with
        | .inl s => .inl ⟨Eq.subst (motive := E _) s e, q⟩
        | .inr m => .inr ⟨⟨a, m, e⟩, q⟩⟩)

private theorem over_sum (hE : Equivalence E) (hF : Equivalence F) {Q : A → B → Prop}
    (hQ : ∀ a a' b, E a a' → Q a b → Q a' b) {c : A → Nat} : (xs : List A) → PairwiseNot E xs →
    (∀ a, List.Mem a xs → HasCount F (Q a) (c a)) →
    HasCount (Both E F) (Over E Q xs) (sumList c xs)
  | .nil, _, _ => over_nil
  | .cons x xs, hx, count => over_cons hE hF hQ hx.left (count x (.head xs))
      (over_sum hE hF hQ xs hx.right (fun a m => count a (.tail x m)))

private theorem over_bound (hE : Equivalence E) (hF : Equivalence F) {Q : A → B → Prop}
    (hQ : ∀ a a' b, E a a' → Q a b → Q a' b) {k low high : Nat} : (xs : List A) →
    PairwiseNot E xs → (∀ a, List.Mem a xs → Exists fun c => And (HasCount F (Q a) c)
      (And (Nat.le low (Nat.mul k c)) (Nat.le (Nat.mul k c) high))) →
    Exists fun n => And (HasCount (Both E F) (Over E Q xs) n)
      (And (Nat.le (Nat.mul xs.length low) (Nat.mul k n))
        (Nat.le (Nat.mul k n) (Nat.mul xs.length high)))
  | .nil, _, _ => ⟨.zero, over_nil,
      Eq.subst (motive := fun t => Nat.le t Nat.zero) (Nat.zero_mul low).symm (Nat.le_refl _),
      Nat.zero_le _⟩
  | .cons x xs, hx, count =>
    let ⟨c, hc, lc, uc⟩ := count x (.head xs)
    let ⟨n, hn, ln, un⟩ := over_bound hE hF hQ xs hx.right (fun a m => count a (.tail x m))
    let swap (t : Nat) : Eq (Nat.mul xs.length.succ t) (Nat.add t (Nat.mul xs.length t)) :=
      (Nat.succ_mul xs.length t).trans (Nat.add_comm _ t)
    ⟨Nat.add c n, over_cons hE hF hQ hx.left hc hn,
      Eq.subst (motive := fun t => Nat.le t _) (swap low).symm
        (Eq.subst (motive := Nat.le _) (Nat.mul_add k c n).symm (Nat.add_le_add lc ln)),
      Eq.subst (motive := Nat.le _) (swap high).symm
        (Eq.subst (motive := fun t => Nat.le t _) (Nat.mul_add k c n).symm
          (Nat.add_le_add uc un))⟩

private theorem over_congr (hE : Equivalence E) (_ : Equivalence F) {P : A → Prop}
    {Q : A → B → Prop} (hP : Respects E P) {xs : List A} (h : Enumerates E P xs) {n : Nat}
    (hn : HasCount (Both E F) (Over E Q xs) n) :
    HasCount (Both E F) (fun p => And (P p.fst) (Q p.fst p.snd)) n :=
  let ⟨inP, _, cover⟩ := h
  hn.congr (fun p => ⟨fun ⟨⟨a, m, e⟩, q⟩ => ⟨hP a p.fst (hE.symm e) (inP a m), q⟩,
    fun ⟨h, q⟩ => ⟨cover p.fst h, q⟩⟩)

/-! ### Sums over finite predicates -/

/-- The sum of `c` over the elements modulo `E` that satisfy `P` is `s`: it is the sum over some
enumeration. -/
def HasSum {A : Type u} (E : A → A → Prop) (P : A → Prop) (c : A → Nat) (s : Nat) : Prop :=
  Exists fun xs : List A => And (Enumerates E P xs) (Eq (sumList c xs) s)

/-- Every function has a sum over a counted predicate. -/
theorem HasCount.exists_sum {P : A → Prop} {n : Nat} (h : HasCount E P n) (c : A → Nat) :
    Exists (HasSum E P c) :=
  let ⟨xs, enum, _⟩ := h
  ⟨sumList c xs, xs, enum, rfl⟩

/-- A predicate that has a sum has a count, namely the sum of ones. -/
theorem HasSum.exists_count {P : A → Prop} {c : A → Nat} {s : Nat} (h : HasSum E P c s) :
    Exists (HasCount E P) :=
  let ⟨xs, enum, _⟩ := h
  ⟨xs.length, xs, enum, rfl⟩

/-- **The number of pairs is the sum of the sizes of the fibres.** -/
theorem HasSum.count_pairs (hE : Equivalence E) (hF : Equivalence F) {P : A → Prop}
    {Q : A → B → Prop} {c : A → Nat} {s : Nat} (h : HasSum E P c s) (hP : Respects E P)
    (hQ : ∀ a a' b, E a a' → Q a b → Q a' b) (fibre : ∀ a, P a → HasCount F (Q a) (c a)) :
    HasCount (Both E F) (fun p => And (P p.fst) (Q p.fst p.snd)) s :=
  let ⟨xs, enum, sum⟩ := h
  Eq.subst (motive := HasCount _ _) sum (over_congr hE hF hP enum
    (over_sum hE hF hQ xs enum.right.left (fun a m => fibre a (enum.left a m))))

/-- **Fibres of bounded size.** If every fibre over the `m` elements of `P` has a count `c` with
`low ≤ k * c ≤ high`, the pairs have a count `n` with `m * low ≤ k * n ≤ m * high`. -/
theorem HasCount.pairs_of_fibres (hE : Equivalence E) (hF : Equivalence F) {P : A → Prop}
    {Q : A → B → Prop} {m k low high : Nat} (h : HasCount E P m) (hP : Respects E P)
    (hQ : ∀ a a' b, E a a' → Q a b → Q a' b)
    (fibre : ∀ a, P a → Exists fun c => And (HasCount F (Q a) c)
      (And (Nat.le low (Nat.mul k c)) (Nat.le (Nat.mul k c) high))) :
    Exists fun n => And (HasCount (Both E F) (fun p => And (P p.fst) (Q p.fst p.snd)) n)
      (And (Nat.le (Nat.mul m low) (Nat.mul k n)) (Nat.le (Nat.mul k n) (Nat.mul m high))) :=
  let ⟨xs, enum, len⟩ := h
  let ⟨n, hn, bounds⟩ := over_bound hE hF hQ (k := k) (low := low) (high := high) xs
    enum.right.left (fun a m => fibre a (enum.left a m))
  ⟨n, over_congr hE hF hP enum hn, Eq.subst (motive := fun t => And (Nat.le (Nat.mul t low) _)
    (Nat.le _ (Nat.mul t high))) len bounds⟩

/-- **The count of a product is the product of the counts.** -/
theorem HasCount.prod (hE : Equivalence E) (hF : Equivalence F) {P : A → Prop} {Q : B → Prop}
    {m n : Nat} (hP : HasCount E P m) (hQ : HasCount F Q n) (respects : Respects E P) :
    HasCount (Both E F) (fun p => And (P p.fst) (Q p.snd)) (Nat.mul m n) :=
  let ⟨xs, enum, len⟩ := hP
  HasSum.count_pairs hE hF (c := fun _ => n) (Q := fun _ b => Q b)
    ⟨xs, enum, (sumList_const n xs).trans (congrArg (fun t => Nat.mul t n) len)⟩ respects
    (fun _ _ _ _ q => q) (fun _ _ => hQ)

/-- The pairs from a type with `m` elements and one with `n` elements are `m * n` in number. -/
theorem HasCard.prod (hE : Equivalence E) (hF : Equivalence F) {m n : Nat} (hA : HasCard E m)
    (hB : HasCard F n) : HasCard (Both E F) (Nat.mul m n) :=
  HasCount.congr (HasCount.prod hE hF hA hB (fun _ _ _ _ => True.intro))
    (fun _ => ⟨fun _ => True.intro, fun _ => ⟨True.intro, True.intro⟩⟩)

/-- Exchanging the entries of pairs does not change their number. -/
theorem HasCount.swap (hE : Equivalence E) (hF : Equivalence F) {P : A → B → Prop} {n : Nat}
    (h : HasCount (Both E F) (fun p => P p.fst p.snd) n) :
    HasCount (Both F E) (fun p => P p.snd p.fst) n :=
  HasCount.image (bothEquivalence hF hE) h (fun p => ⟨p.snd, p.fst⟩) (fun _ h => h)
    (fun _ _ _ _ r => ⟨r.right, r.left⟩) (fun _ _ _ _ r => ⟨r.right, r.left⟩)
    (fun p h => ⟨⟨p.snd, p.fst⟩, h, hF.refl _, hE.refl _⟩)

/-- The numbers below `n` are `n` in number. -/
theorem hasCount_lt (n : Nat) : HasCount (Eq (α := Nat)) (fun k => Nat.lt k n) n :=
  ⟨below n, ⟨fun _ m => mem_below.mp m, distinct n, fun k h => ⟨k, mem_below.mpr h, rfl⟩⟩,
    length_below n⟩
where
  distinct : (n : Nat) → PairwiseNot (Eq (α := Nat)) (below n)
    | .zero => True.intro
    | .succ n => ⟨fun _ m e => Nat.lt_irrefl n
        (Eq.subst (motive := fun t => Nat.lt t n) e.symm (mem_below.mp m)), distinct n⟩

/-- **A finite sum does not depend on the enumeration**, provided related elements have equal
terms. -/
theorem HasSum.unique (hE : Equivalence E) {P : A → Prop} {c : A → Nat} {s t : Nat}
    (hs : HasSum E P c s) (ht : HasSum E P c t) (hP : Respects E P)
    (hc : ∀ a b, E a b → Eq (c a) (c b)) : Eq s t :=
  let count {s : Nat} (h : HasSum E P c s) :=
    HasSum.count_pairs hE eqEquivalence (Q := fun a k => Nat.lt k (c a)) h hP
      (fun a a' _ e l => Eq.subst (motive := Nat.lt _) (hc a a' e) l) (fun a _ => hasCount_lt (c a))
  HasCount.unique (bothEquivalence hE eqEquivalence) (count hs) (count ht)

/-- **Double counting.** Counting the pairs of a relation `T` between two finite predicates by
rows or by columns gives the same number. -/
theorem HasSum.double_count (hE : Equivalence E) (hF : Equivalence F) {P : A → Prop}
    {Q : B → Prop} {T : A → B → Prop} {r : A → Nat} {c : B → Nat} {s t : Nat}
    (hP : Respects E P) (hQ : Respects F Q)
    (hT : ∀ a a' b b', E a a' → F b b' → T a b → T a' b')
    (rows : HasSum E P r s) (row : ∀ a, P a → HasCount F (fun b => And (Q b) (T a b)) (r a))
    (columns : HasSum F Q c t)
    (column : ∀ b, Q b → HasCount E (fun a => And (P a) (T a b)) (c b)) : Eq s t :=
  have byRows : HasCount (Both E F)
      (fun p => And (P p.fst) (And (Q p.snd) (T p.fst p.snd))) s :=
    HasSum.count_pairs hE hF (Q := fun a b => And (Q b) (T a b)) rows hP
      (fun a a' b e h => ⟨h.left, hT a a' b b e (hF.refl b) h.right⟩) row
  have byColumns : HasCount (Both F E)
      (fun p => And (Q p.fst) (And (P p.snd) (T p.snd p.fst))) t :=
    HasSum.count_pairs hF hE (Q := fun b a => And (P a) (T a b)) columns hQ
      (fun b b' a e h => ⟨h.left, hT a a b b' (hE.refl a) e h.right⟩) column
  HasCount.unique (bothEquivalence hF hE)
    (HasCount.congr
      (HasCount.swap hE hF (P := fun a b => And (P a) (And (Q b) (T a b))) byRows)
      (fun _ => ⟨fun h => ⟨h.right.left, h.left, h.right.right⟩,
        fun h => ⟨h.right.left, h.left, h.right.right⟩⟩))
    byColumns

/-- **Some element is at most the average**: among `n ≥ 1` elements whose terms sum to `s`, some
term `c a` satisfies `n * c a ≤ s`. -/
theorem HasSum.exists_le_average (hE : Equivalence E) {P : A → Prop} {c : A → Nat} {n s : Nat}
    (h : HasSum E P c s) (count : HasCount E P n) (some : Exists P) :
    Exists fun a => And (P a) (Nat.le (Nat.mul n (c a)) s) :=
  let ⟨xs, enum, sum⟩ := h
  let least : Exists fun a => And (List.Mem a xs) (∀ b, List.Mem b xs → Nat.le (c a) (c b)) :=
    List.rec (motive := fun xs => (Exists fun a => List.Mem a xs) →
        Exists fun a => And (List.Mem a xs) (∀ b, List.Mem b xs → Nat.le (c a) (c b)))
      (fun ⟨_, m⟩ => False.elim (List.not_mem_nil m)) (fun x xs _ _ => exists_least c x xs) xs
      (let ⟨a, p⟩ := some; let ⟨b, m, _⟩ := enum.right.right a p; ⟨b, m⟩)
  let ⟨a, m, small⟩ := least
  ⟨a, enum.left a m, Eq.subst (motive := fun t => Nat.le (Nat.mul t (c a)) s)
    (HasCount.unique hE ⟨xs, enum, rfl⟩ count)
    (Eq.subst (motive := Nat.le _) sum (Eq.subst (motive := fun t => Nat.le t _)
      (sumList_const (c a) xs) (sumList_le xs small)))⟩

end Omega.FiniteCount
