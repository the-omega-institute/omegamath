/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Data.Finite.Index
public import OmegaMath.Data.Finite.Product
public import OmegaMath.Data.Nat.Binomial

/-!
Omega original.

Counts of functions on a finite type, compared at every argument. The arguments are numbered by
the indices below `n`; such a numbering exists exactly when there are `n` arguments and a
Boolean test tells them apart. There are `m ^ n` functions into `m` values, and
`C(n, r) * a ^ r * b ^ (n - r)` of them take one of `a` marked values at exactly `r` arguments and
one of `b` other values elsewhere.
-/

noncomputable section

@[expose] public section

namespace Omega.FiniteCount

open Omega Omega.FiniteIndex

variable {ι : Type w} {A : Type u} {B : Type v} {E : A → A → Prop} {F : B → B → Prop}

/-! ### Indices -/

/-- There are `n` indices below `n`. -/
theorem hasCard_index : (n : Nat) → HasCard (Eq (α := FiniteIndex n)) n
  | .zero => hasCount_zero (fun i _ => elimZero i)
  | .succ n => HasCount.congr (HasCount.union
      (HasCount.image (Q := fun i => Exists fun j : FiniteIndex n => Eq i j.succ) eqEquivalence
        (hasCard_index n) FiniteIndex.succ (fun j _ => ⟨j, rfl⟩)
        (fun _ _ _ _ e => congrArg _ e) (fun _ _ _ _ e => succ_injective e)
        (fun _ ⟨j, e⟩ => ⟨j, True.intro, e⟩))
      (hasCount_one (P := fun i => Eq i FiniteIndex.zero) .zero rfl (fun _ e => e))
      (fun _ _ ⟨j, e⟩ z r => zero_ne_succ j (z.symm.trans (r.symm.trans e))))
    (all_succ ⟨fun _ => True.intro, fun _ => .inr rfl⟩
      (fun j => ⟨fun _ => True.intro, fun _ => .inl ⟨j, rfl⟩⟩))

/-- If the first index satisfies `S`, the later ones that do are one fewer. -/
theorem hasCount_index_succ {n k : Nat} {S : FiniteIndex n.succ → Prop} (first : S .zero)
    (h : HasCount (Eq (α := FiniteIndex n)) (fun i => S i.succ) k) :
    HasCount (Eq (α := FiniteIndex n.succ)) S k.succ :=
  HasCount.congr (HasCount.union
      (HasCount.image (Q := fun i => Exists fun j : FiniteIndex n => And (S j.succ) (Eq i j.succ))
        eqEquivalence h FiniteIndex.succ (fun j s => ⟨j, s, rfl⟩)
        (fun _ _ _ _ e => congrArg _ e) (fun _ _ _ _ e => succ_injective e)
        (fun _ ⟨j, s, e⟩ => ⟨j, s, e⟩))
      (hasCount_one (P := fun i => Eq i FiniteIndex.zero) .zero rfl (fun _ e => e))
      (fun _ _ ⟨j, _, e⟩ z r => zero_ne_succ j (z.symm.trans (r.symm.trans e))))
    (all_succ ⟨fun _ => first, fun _ => .inr rfl⟩
      (fun j => ⟨fun h => match h with
        | .inl ⟨_, s, e⟩ => Eq.subst (motive := S) e.symm s
        | .inr e => False.elim (zero_ne_succ j e.symm), fun s => .inl ⟨j, s, rfl⟩⟩))

/-- If the first index does not satisfy `S`, only the later ones count. -/
theorem hasCount_index_skip {n k : Nat} {S : FiniteIndex n.succ → Prop} (first : Not (S .zero))
    (h : HasCount (Eq (α := FiniteIndex n)) (fun i => S i.succ) k) :
    HasCount (Eq (α := FiniteIndex n.succ)) S k :=
  HasCount.image eqEquivalence h FiniteIndex.succ (fun _ s => s) (fun _ _ _ _ e => congrArg _ e)
    (fun _ _ _ _ e => succ_injective e)
    (all_succ (fun s => False.elim (first s)) (fun j s => ⟨j, s, rfl⟩))

/-- A count on `n + 1` indices restricts to the later indices, and tells whether the first index
was counted. -/
theorem hasCount_index_tail {n m : Nat} {S : FiniteIndex n.succ → Prop}
    (h : HasCount (Eq (α := FiniteIndex n.succ)) S m) :
    Exists fun k => And (HasCount (Eq (α := FiniteIndex n)) (fun i => S i.succ) k)
      (Or (And (S .zero) (Eq m k.succ)) (And (Not (S .zero)) (Eq m k))) :=
  let respects {n : Nat} (T : FiniteIndex n → Prop) : Respects (Eq (α := FiniteIndex n)) T :=
    fun _ _ e s => Eq.subst (motive := T) e s
  let decided := HasCount.or_not eqEquivalence h (hasCard_index n.succ) (respects S)
  let ⟨k, _, hk⟩ := HasCard.count eqEquivalence (Q := fun i : FiniteIndex n => S i.succ)
    (hasCard_index n) (respects _) (fun i => decided i.succ)
  ⟨k, hk, match decided .zero with
    | .inl s => .inl ⟨s, HasCount.unique eqEquivalence h (hasCount_index_succ s hk)⟩
    | .inr s => .inr ⟨s, HasCount.unique eqEquivalence h (hasCount_index_skip s hk)⟩⟩

/-! ### Functions on indices -/

/-- Functions are compared at every argument. -/
def Pointwise {ι : Type w} {B : Type v} (F : B → B → Prop) (f g : ι → B) : Prop :=
  ∀ i, F (f i) (g i)

/-- Comparing functions at every argument is an equivalence relation. -/
theorem pointwiseEquivalence (hF : Equivalence F) : Equivalence (Pointwise (ι := ι) F) :=
  ⟨fun f i => hF.refl (f i), fun h i => hF.symm (h i), fun h g i => hF.trans (h i) (g i)⟩

/-- **A function on `n + 1` indices is a first value and a function on `n` indices.** -/
theorem HasCount.cons (hF : Equivalence F) {n u v : Nat} {U : B → Prop}
    {V : (FiniteIndex n → B) → Prop} (hU : HasCount F U u) (hV : HasCount (Pointwise F) V v)
    (respects : Respects F U) :
    HasCount (Pointwise F) (fun f : FiniteIndex n.succ → B =>
      And (U (f .zero)) (V (fun i => f i.succ))) (Nat.mul u v) :=
  HasCount.image (pointwiseEquivalence hF)
    (HasCount.prod hF (pointwiseEquivalence hF) hU hV respects)
    (fun p => extend p.fst p.snd) (fun _ h => h)
    (fun p q _ _ r => all_succ (p := fun i => F (extend p.fst p.snd i) (extend q.fst q.snd i))
      r.left r.right)
    (fun _ _ _ _ r => ⟨r .zero, fun i => r i.succ⟩)
    (fun f h => ⟨⟨f .zero, fun i => f i.succ⟩, h,
      all_succ (p := fun i => F (f i) (extend (f .zero) (fun i => f i.succ) i))
        (hF.refl _) (fun _ => hF.refl _)⟩)

/-- The product of the values of `c` at the indices below `n`. -/
def prodIndex : (n : Nat) → (FiniteIndex n → Nat) → Nat :=
  Nat.rec (motive := fun n => (FiniteIndex n → Nat) → Nat) (fun _ => Nat.zero.succ)
    (fun _ product c => Nat.mul (c .zero) (product (fun i => c i.succ)))

/-- A product of `n` equal factors is a power. -/
theorem prodIndex_const (m : Nat) : (n : Nat) → Eq (prodIndex n (fun _ => m)) (Nat.pow m n)
  | .zero => rfl
  | .succ n => (congrArg (Nat.mul m) (prodIndex_const m n)).trans (Nat.mul_comm m _)

private theorem hasCount_empty {P : (FiniteIndex Nat.zero → B) → Prop}
    (h : ∀ f, P f) : HasCount (Pointwise F) P Nat.zero.succ :=
  hasCount_one (fun i => False.elim (elimZero i)) (h _) (fun _ _ i => False.elim (elimZero i))

/-- **The number of dependent choices is the product of the numbers of choices.** If `c i` values
are admitted at the index `i`, there are `c 0 * c 1 * ⋯` admitted functions. -/
theorem hasCount_choices (hF : Equivalence F) : (n : Nat) → {Q : FiniteIndex n → B → Prop} →
    {c : FiniteIndex n → Nat} → (∀ i, Respects F (Q i)) → (∀ i, HasCount F (Q i) (c i)) →
    HasCount (Pointwise F) (fun f : FiniteIndex n → B => ∀ i, Q i (f i)) (prodIndex n c)
  | .zero, _, _, _, _ => hasCount_empty (fun _ i => False.elim (elimZero i))
  | .succ n, _, _, respects, count => HasCount.congr
      (HasCount.cons hF (count .zero)
        (hasCount_choices hF n (fun i => respects i.succ) (fun i => count i.succ)) (respects .zero))
      (fun _ => ⟨fun h => all_succ h.left h.right, fun h => ⟨h .zero, fun i => h i.succ⟩⟩)

/-! ### Functions with a prescribed number of marked values -/

private def weight (a b : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat)
    (Nat.rec (motive := fun _ => Nat) Nat.zero.succ (fun _ _ => Nat.zero))
    (fun _ row => Nat.rec (motive := fun _ => Nat) (Nat.mul b (row .zero))
      (fun r _ => Nat.add (Nat.mul a (row r)) (Nat.mul b (row r.succ))))

private theorem weight_eq (a b : Nat) : (n r : Nat) → Eq (weight a b n r)
    (Nat.mul (Nat.binomial n r) (Nat.mul (Nat.pow a r) (Nat.pow b (Nat.sub n r))))
  | .zero, .zero => rfl
  | .zero, .succ _ => (Nat.zero_mul _).symm
  | .succ n, .zero =>
    let one (k : Nat) : Eq (Nat.mul (Nat.binomial k .zero)
        (Nat.mul (Nat.pow a .zero) (Nat.pow b (Nat.sub k .zero)))) (Nat.pow b k) :=
      (congrArg (fun t => Nat.mul t (Nat.mul (Nat.pow a .zero) (Nat.pow b k)))
        (Nat.binomial_zero_right k)).trans ((Nat.one_mul _).trans (Nat.one_mul _))
    (congrArg (Nat.mul b) ((weight_eq a b n .zero).trans (one n))).trans
      ((Nat.mul_comm b _).trans (one n.succ).symm)
  | .succ n, .succ r =>
    let rest := Nat.mul (Nat.pow a r.succ) (Nat.pow b (Nat.sub n r))
    have left : Eq (Nat.mul a (weight a b n r)) (Nat.mul (Nat.binomial n r) rest) :=
      (congrArg (Nat.mul a) (weight_eq a b n r)).trans ((Nat.mul_left_comm a _ _).trans
        (congrArg (Nat.mul (Nat.binomial n r)) ((Nat.mul_assoc a _ _).symm.trans
          (congrArg (fun t => Nat.mul t _) (Nat.mul_comm a (Nat.pow a r))))))
    have right : Eq (Nat.mul b (weight a b n r.succ)) (Nat.mul (Nat.binomial n r.succ) rest) :=
      (congrArg (Nat.mul b) (weight_eq a b n r.succ)).trans ((Nat.mul_left_comm b _ _).trans
        (match Nat.lt_or_ge r n with
        | .inl l => congrArg (Nat.mul (Nat.binomial n r.succ)) ((Nat.mul_left_comm b _ _).trans
            (congrArg (Nat.mul (Nat.pow a r.succ)) ((Nat.mul_comm b _).trans
              (congrArg (Nat.pow b) (Nat.succ_pred_eq_of_ne_zero
                (fun z => Nat.lt_irrefl _ (Eq.subst (motive := Nat.lt Nat.zero) z
                  (Nat.zero_lt_sub_of_lt l))))))))
        | .inr g =>
          have none := Nat.binomial_eq_zero_of_lt (Nat.lt_succ_of_le g)
          (congrArg (fun t => Nat.mul t _) none).trans ((Nat.zero_mul _).trans
            ((congrArg (fun t => Nat.mul t rest) none).trans (Nat.zero_mul _)).symm)))
    (Eq.trans (congrArg (fun t => Nat.add t _) left) (congrArg (Nat.add _) right)).trans
      ((Nat.add_mul _ _ rest).symm.trans (congrArg (fun k => Nat.mul (Nat.binomial n.succ r.succ)
        (Nat.mul (Nat.pow a r.succ) (Nat.pow b k))) (Nat.succ_sub_succ_eq_sub n r).symm))

private theorem count_weight (hF : Equivalence F) {Q T : B → Prop} (hQ : Respects F Q)
    (hT : Respects F T) (decided : DecidedOn Q T) {a b : Nat}
    (ha : HasCount F (fun x => And (Q x) (T x)) a)
    (hb : HasCount F (fun x => And (Q x) (Not (T x))) b) : (n r : Nat) →
    HasCount (Pointwise F) (fun f : FiniteIndex n → B => And (∀ i, Q (f i))
      (HasCount (Eq (α := FiniteIndex n)) (fun i => T (f i)) r)) (weight a b n r)
  | .zero, .zero => hasCount_empty (fun _ => ⟨fun i => False.elim (elimZero i),
      hasCount_zero (fun i => False.elim (elimZero i))⟩)
  | .zero, .succ r => hasCount_zero (fun _ h =>
      (h.right.pos_iff.mp (Nat.zero_lt_succ r)).elim (fun i _ => elimZero i))
  | .succ n, .zero => HasCount.congr
      (HasCount.cons hF hb (count_weight hF hQ hT decided ha hb n .zero)
        (fun _ _ e h => ⟨hQ _ _ e h.left, fun t => h.right (hT _ _ (hF.symm e) t)⟩))
      (fun _ => ⟨fun h => ⟨all_succ h.left.left h.right.left,
          hasCount_index_skip h.left.right h.right.right⟩,
        fun h => have none := hasCount_zero_iff.mp h.right
          ⟨⟨h.left .zero, none .zero⟩, fun i => h.left i.succ,
            hasCount_zero (fun i => none i.succ)⟩⟩)
  | .succ n, .succ r => HasCount.congr
      (HasCount.union
        (HasCount.cons hF ha (count_weight hF hQ hT decided ha hb n r)
          (fun _ _ e h => ⟨hQ _ _ e h.left, hT _ _ e h.right⟩))
        (HasCount.cons hF hb (count_weight hF hQ hT decided ha hb n r.succ)
          (fun _ _ e h => ⟨hQ _ _ e h.left, fun t => h.right (hT _ _ (hF.symm e) t)⟩))
        (fun _ _ h g e => g.left.right (hT _ _ (e .zero) h.left.right)))
      (fun f => ⟨fun h => match h with
          | .inl h => ⟨all_succ h.left.left h.right.left,
              hasCount_index_succ h.left.right h.right.right⟩
          | .inr h => ⟨all_succ h.left.left h.right.left,
              hasCount_index_skip h.left.right h.right.right⟩,
        fun h =>
          let ⟨_, tail, first⟩ := hasCount_index_tail h.right
          let rest {k : Nat} (tail : HasCount (Eq (α := FiniteIndex n)) (fun i => T (f i.succ)) k)
              {m : Nat} (e : Eq m k) := (⟨fun i => h.left i.succ,
                Eq.subst (motive := HasCount (Eq (α := FiniteIndex n)) (fun i => T (f i.succ)))
                  e.symm tail⟩ : And (∀ i : FiniteIndex n, Q (f i.succ))
                    (HasCount (Eq (α := FiniteIndex n)) (fun i => T (f i.succ)) m))
          match first with
          | .inl ⟨t, e⟩ => .inl ⟨⟨h.left .zero, t⟩, rest tail (Nat.succ.inj e)⟩
          | .inr ⟨t, e⟩ => .inr ⟨⟨h.left .zero, t⟩, rest tail e⟩⟩)

/-- **Binomial count on indices.** Let `a` admitted values be marked and `b` not. Then
`C(n, r) * (a ^ r * b ^ (n - r))` functions on `n` indices take admitted values everywhere and
marked ones at exactly `r` indices. -/
theorem hasCount_index_rank (hF : Equivalence F) {Q T : B → Prop} (hQ : Respects F Q)
    (hT : Respects F T) (decided : DecidedOn Q T) {a b : Nat}
    (ha : HasCount F (fun x => And (Q x) (T x)) a)
    (hb : HasCount F (fun x => And (Q x) (Not (T x))) b) (n r : Nat) :
    HasCount (Pointwise F) (fun f : FiniteIndex n → B => And (∀ i, Q (f i))
      (HasCount (Eq (α := FiniteIndex n)) (fun i => T (f i)) r))
      (Nat.mul (Nat.binomial n r) (Nat.mul (Nat.pow a r) (Nat.pow b (Nat.sub n r)))) :=
  Eq.subst (motive := HasCount _ _) (weight_eq a b n r)
    (count_weight hF hQ hT decided ha hb n r)

/-! ### Numberings -/

/-- The maps `enter` and `back` number the elements modulo `E` by the indices below `n`: related
elements get the same index, and the maps undo each other up to `E`. -/
def IsNumbering {A : Type u} (E : A → A → Prop) {n : Nat} (enter : A → FiniteIndex n)
    (back : FiniteIndex n → A) : Prop :=
  And (∀ a b, E a b → Eq (enter a) (enter b))
    (And (∀ a, E (back (enter a)) a) (∀ i, Eq (enter (back i)) i))

/-- The elements modulo `E` can be numbered by the indices below `n`. -/
def HasNumbering {A : Type u} (E : A → A → Prop) (n : Nat) : Prop :=
  Exists fun enter : A → FiniteIndex n => Exists fun back => IsNumbering E enter back

/-- A Boolean function that tells related elements from unrelated ones. -/
def IsTest {A : Type u} (E : A → A → Prop) (test : A → A → Bool) : Prop :=
  ∀ a b, Iff (Eq (test a b) .true) (E a b)

/-- The indices below `n` are numbered by themselves. -/
theorem hasNumbering_index (n : Nat) : HasNumbering (Eq (α := FiniteIndex n)) n :=
  ⟨fun i => i, fun i => i, fun _ _ e => e, fun _ => rfl, fun _ => rfl⟩

/-- A numbered type has as many elements as there are indices. -/
theorem HasNumbering.hasCard (hE : Equivalence E) {n : Nat} (h : HasNumbering E n) : HasCard E n :=
  let ⟨enter, back, congr, be, eb⟩ := h
  HasCount.image hE (hasCard_index n) back (fun _ _ => True.intro)
    (fun i _ _ _ e => Eq.subst (motive := fun t => E (back i) (back t)) e (hE.refl _))
    (fun i j _ _ e => (eb i).symm.trans ((congr _ _ e).trans (eb j)))
    (fun a _ => ⟨enter a, True.intro, hE.symm (be a)⟩)

private theorem some_injective {C : Type u} {a b : C} (h : Eq (Option.some a) (Option.some b)) :
    Eq a b :=
  congrArg (fun o : Option C => Option.rec (motive := fun _ => C) a (fun x => x) o) h

private theorem none_ne_some {C : Type u} {a : C} : Not (Eq Option.none (Option.some a)) :=
  fun h => Eq.subst (motive := Option.rec (motive := fun _ => Prop) True (fun _ => False)) h
    True.intro

/-- The partial numbering along a list: the first entry related to an element gives its index. -/
private def Partial {A : Type u} (E : A → A → Prop) (xs : List A)
    (enter : A → Option (FiniteIndex xs.length)) (back : FiniteIndex xs.length → A) : Prop :=
  And (And (∀ a b, E a b → Eq (enter a) (enter b)) (∀ i, List.Mem (back i) xs))
    (And (∀ i, Eq (enter (back i)) (.some i))
      (∀ a, (Exists fun b => And (List.Mem b xs) (E a b)) →
        Exists fun i => And (Eq (enter a) (.some i)) (E (back i) a)))

private theorem exists_partial (hE : Equivalence E) {test : A → A → Bool} (ht : IsTest E test) :
    (xs : List A) → Pigeonhole.PairwiseNot E xs → Exists fun enter => Exists (Partial E xs enter)
  | .nil, _ => ⟨fun _ => .none, fun i => False.elim (elimZero i),
      ⟨fun _ _ _ => rfl, fun i => False.elim (elimZero i)⟩, fun i => False.elim (elimZero i),
      fun _ ⟨_, m, _⟩ => False.elim (List.not_mem_nil m)⟩
  | .cons x xs, hx =>
    let ⟨enter, back, ⟨congr, mem⟩, eb, be⟩ := exists_partial hE ht xs hx.right
    let pick (b : Bool) (o : Option (FiniteIndex xs.length)) :
        Option (FiniteIndex xs.length.succ) :=
      Bool.rec (motive := fun _ => Option (FiniteIndex xs.length.succ))
        (Option.map FiniteIndex.succ o) (.some .zero) b
    have hit {a : A} (e : E a x) (o) : Eq (pick (test a x) o) (.some .zero) :=
      congrArg (fun b => pick b o) ((ht a x).mpr e)
    have miss {a : A} (e : Not (E a x)) (o) :
        Eq (pick (test a x) o) (Option.map FiniteIndex.succ o) :=
      congrArg (fun b => pick b o) (Bool.eq_false_of_ne_true (fun t => e ((ht a x).mp t)))
    have dec (a : A) : Or (E a x) (Not (E a x)) :=
      Bool.rec (motive := fun b => Eq (test a x) b → Or (E a x) (Not (E a x)))
        (fun f => .inr (fun e => Bool.ne_false_of_eq_true ((ht a x).mpr e) f))
        (fun t => .inl ((ht a x).mp t)) (test a x) rfl
    ⟨fun a => pick (test a x) (enter a), extend x back,
      ⟨fun a b e => match dec a with
        | .inl p => (hit p _).trans (hit (hE.trans (hE.symm e) p) _).symm
        | .inr q => (miss q _).trans ((congrArg (Option.map FiniteIndex.succ) (congr a b e)).trans
            (miss (fun p => q (hE.trans e p)) _).symm),
        all_succ (p := fun i => List.Mem (extend x back i) (.cons x xs)) (.head xs)
          (fun i => .tail x (mem i))⟩,
      all_succ (p := fun i => Eq (pick (test (extend x back i) x) (enter (extend x back i)))
          (.some i)) (hit (hE.refl x) _)
        (fun i => (miss (fun p => hx.left _ (mem i) (hE.symm p)) _).trans
          (congrArg (Option.map FiniteIndex.succ) (eb i))),
      fun a ⟨b, m, e⟩ => match dec a with
        | .inl p => ⟨.zero, hit p _, hE.symm p⟩
        | .inr q =>
          let ⟨i, s, r⟩ := be a ⟨b, match List.eq_or_mem_of_mem_cons m with
            | .inl s => False.elim (q (Eq.subst (motive := E a) s e))
            | .inr m => m, e⟩
          ⟨i.succ, (miss q _).trans (congrArg (Option.map FiniteIndex.succ) s), r⟩⟩

/-- **A type can be numbered exactly when it is finite and has a Boolean test.** The elements
modulo `E` can be numbered by the indices below `n` if and only if there are `n` of them and a
Boolean function tells related elements from unrelated ones. -/
theorem hasNumbering_iff (hE : Equivalence E) {n : Nat} :
    Iff (HasNumbering E n) (And (HasCard E n) (Exists (IsTest E))) :=
  ⟨fun h => ⟨h.hasCard hE,
      let ⟨enter, back, congr, be, _⟩ := h
      ⟨fun a b => Nat.beq (enter a).val (enter b).val, fun a b =>
        ⟨fun t => hE.trans (hE.symm (be a)) (Eq.subst (motive := fun i => E (back i) b)
            (val_injective _ _ (Nat.eq_of_beq_eq_true t)).symm (be b)),
          fun e => Eq.subst (motive := fun i => Eq (Nat.beq (enter a).val i.val) .true)
            (congr a b e) (Nat.beq_refl _)⟩⟩⟩,
    fun ⟨⟨xs, ⟨_, apart, cover⟩, len⟩, _, ht⟩ =>
      let ⟨enter, back, ⟨congr, _⟩, eb, be⟩ := exists_partial hE ht xs apart
      let read (o : Option (FiniteIndex xs.length)) :
          (Exists fun i => Eq o (.some i)) → FiniteIndex xs.length :=
        Option.rec (motive := fun o => (Exists fun i => Eq o (.some i)) → FiniteIndex xs.length)
          (fun h => False.elim (h.elim (fun _ e => none_ne_some e))) (fun i _ => i) o
      have read_eq (o : Option (FiniteIndex xs.length)) (i) (e : Eq o (.some i)) (h) :
          Eq (read o h) i :=
        Option.rec (motive := fun o => Eq o (.some i) → ∀ h, Eq (read o h) i)
          (fun e => False.elim (none_ne_some e)) (fun _ e _ => some_injective e) o e h
      have found (a : A) : Exists fun i => Eq (enter a) (.some i) :=
        let ⟨i, e, _⟩ := be a (cover a True.intro)
        ⟨i, e⟩
      have numbered : HasNumbering E xs.length :=
        ⟨fun a => read (enter a) (found a), back,
          fun a b e =>
            let ⟨i, s⟩ := found b
            (read_eq _ i ((congr a b e).trans s) _).trans (read_eq _ i s _).symm,
          fun a =>
            let ⟨i, s, r⟩ := be a (cover a True.intro)
            Eq.subst (motive := fun i => E (back i) a) (read_eq _ i s _).symm r,
          fun i => read_eq _ i (eb i) _⟩
      Eq.subst (motive := HasNumbering E) len numbered⟩

/-! ### Functions on a finite type -/

/-- Counts of functions on the indices carry over to functions on a numbered type that respect
its relation. -/
theorem HasCount.of_index {G : ι → ι → Prop} (hF : Equivalence F) {n m : Nat}
    {enter : ι → FiniteIndex n} {back : FiniteIndex n → ι} (number : IsNumbering G enter back)
    {P : (ι → B) → Prop} {P' : (FiniteIndex n → B) → Prop} (h : HasCount (Pointwise F) P' m)
    (maps : ∀ g, P' g → P (fun i => g (enter i)))
    (restricts : ∀ f, P f → And (∀ i j, G i j → F (f i) (f j)) (P' (fun k => f (back k)))) :
    HasCount (Pointwise F) P m :=
  HasCount.image (pointwiseEquivalence hF) h (fun g i => g (enter i)) maps
    (fun _ _ _ _ r i => r (enter i))
    (fun f g _ _ r k => Eq.subst (motive := fun k => F (f k) (g k)) (number.right.right k)
      (r (back k)))
    (fun f p => ⟨fun k => f (back k), (restricts f p).right, fun i =>
      hF.symm ((restricts f p).left _ _ (number.right.left i))⟩)

/-- **There are `m ^ n` functions from `n` arguments into `m` admitted values.** The arguments may
be compared by a relation `G`; the functions counted are those that respect it. -/
theorem HasCount.functions {G : ι → ι → Prop} (_ : Equivalence G) (hF : Equivalence F)
    {n m : Nat} (hι : HasNumbering G n) {Q : B → Prop} (hQ : HasCount F Q m)
    (respects : Respects F Q) :
    HasCount (Pointwise F) (fun f : ι → B => And (∀ i j, G i j → F (f i) (f j)) (∀ i, Q (f i)))
      (Nat.pow m n) :=
  let ⟨enter, _, number⟩ := hι
  HasCount.of_index hF number
    (Eq.subst (motive := HasCount _ _) (prodIndex_const m n)
      (hasCount_choices hF n (Q := fun _ => Q) (fun _ => respects) (fun _ => hQ)))
    (fun g h => ⟨fun i j e => Eq.subst (motive := fun k => F (g (enter i)) (g k))
      (number.left i j e) (hF.refl _), fun i => h (enter i)⟩)
    (fun _ h => ⟨h.left, fun _ => h.right _⟩)

/-- Arguments compared by equality impose no condition: there are `m ^ n` functions into `m`
admitted values. -/
theorem HasCount.functions_eq (hF : Equivalence F) {n m : Nat}
    (hι : HasNumbering (Eq (α := ι)) n) {Q : B → Prop} (hQ : HasCount F Q m)
    (respects : Respects F Q) :
    HasCount (Pointwise F) (fun f : ι → B => ∀ i, Q (f i)) (Nat.pow m n) :=
  HasCount.congr (HasCount.functions eqEquivalence hF hι hQ respects)
    (fun f => ⟨fun h => h.right, fun h =>
      ⟨fun i _ e => Eq.subst (motive := fun j => F (f i) (f j)) e (hF.refl _), h⟩⟩)

/-- **The functions from a type with `n` elements into one with `m` elements are `m ^ n` in
number**, compared at every argument. -/
theorem HasCard.functions (hF : Equivalence F) {n m : Nat} (hι : HasNumbering (Eq (α := ι)) n)
    (hB : HasCard F m) : HasCard (Pointwise (ι := ι) F) (Nat.pow m n) :=
  HasCount.congr (HasCount.functions_eq hF hι hB (fun _ _ _ _ => True.intro))
    (fun _ => ⟨fun _ => True.intro, fun _ _ => True.intro⟩)

/-- There are two Booleans. -/
theorem hasCard_bool : HasCard (Eq (α := Bool)) Nat.zero.succ.succ :=
  HasCount.congr (HasCount.union (E := Eq)
      (hasCount_one (P := fun b : Bool => Eq b .false) .false rfl (fun _ e => e))
      (hasCount_one (P := fun b : Bool => Eq b .true) .true rfl (fun _ e => e))
      (fun _ _ p q r => Bool.ne_false_of_eq_true q (r.symm.trans p)))
    (fun b => ⟨fun _ => True.intro, fun _ => Bool.rec
      (motive := fun b => Or (Eq b .false) (Eq b .true)) (.inl rfl) (.inr rfl) b⟩)

/-- **A set with `n` elements has `2 ^ n` subsets**, given by their Boolean membership functions. -/
theorem hasCard_subsets {n : Nat} (hι : HasNumbering (Eq (α := ι)) n) :
    HasCard (Pointwise (ι := ι) (Eq (α := Bool))) (Nat.pow Nat.zero.succ.succ n) :=
  HasCard.functions eqEquivalence hι hasCard_bool

/-- **Binomial count.** Let `a` admitted values be marked and `b` not. Then
`C(n, r) * (a ^ r * b ^ (n - r))` functions on `n` arguments take admitted values everywhere and
marked ones at exactly `r` arguments. -/
theorem HasCount.functions_of_rank (hF : Equivalence F) {n : Nat}
    (hι : HasNumbering (Eq (α := ι)) n) {Q T : B → Prop} (hQ : Respects F Q)
    (hT : Respects F T) (decided : DecidedOn Q T) {a b : Nat}
    (ha : HasCount F (fun x => And (Q x) (T x)) a)
    (hb : HasCount F (fun x => And (Q x) (Not (T x))) b) (r : Nat) :
    HasCount (Pointwise F) (fun f : ι → B => And (∀ i, Q (f i))
      (HasCount (Eq (α := ι)) (fun i => T (f i)) r))
      (Nat.mul (Nat.binomial n r) (Nat.mul (Nat.pow a r) (Nat.pow b (Nat.sub n r)))) :=
  let ⟨enter, back, number⟩ := hι
  HasCount.of_index hF number (hasCount_index_rank hF hQ hT decided ha hb n r)
    (fun g h => ⟨fun i => h.left (enter i),
      HasCount.image eqEquivalence h.right back
        (fun k t => Eq.subst (motive := fun k => T (g k)) (number.right.right k).symm t)
        (fun _ _ _ _ e => congrArg back e)
        (fun i j _ _ e => (number.right.right i).symm.trans
          ((congrArg enter e).trans (number.right.right j)))
        (fun i t => ⟨enter i, t, (number.right.left i).symm⟩)⟩)
    (fun f h => ⟨fun i _ e => Eq.subst (motive := fun j => F (f i) (f j)) e (hF.refl _),
      fun k => h.left (back k),
      HasCount.image eqEquivalence h.right enter
        (fun i t => Eq.subst (motive := fun i => T (f i)) (number.right.left i).symm t)
        (fun _ _ _ _ e => congrArg enter e)
        (fun i j _ _ e => (number.right.left i).symm.trans
          ((congrArg back e).trans (number.right.left j)))
        (fun k t => ⟨back k, t, (number.right.right k).symm⟩)⟩)

end Omega.FiniteCount
