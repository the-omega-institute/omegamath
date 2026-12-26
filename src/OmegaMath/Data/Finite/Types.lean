/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Data.Finite.Functions

/-!
Omega original.

Counts of sums and subtypes, and numberings of products.
-/

noncomputable section

@[expose] public section

namespace Omega.FiniteCount

open Omega

variable {A : Type u} {B : Type v} {E : A → A → Prop} {F : B → B → Prop}

/-! ### Disjoint sums -/

/-- Elements of a sum are related when they come from the same side and are related there. -/
def Either {A : Type u} {B : Type v} (E : A → A → Prop) (F : B → B → Prop) :
    Sum A B → Sum A B → Prop :=
  Sum.rec (motive := fun _ => Sum A B → Prop)
    (fun a => Sum.rec (motive := fun _ => Prop) (E a) (fun _ => False))
    (fun b => Sum.rec (motive := fun _ => Prop) (fun _ => False) (F b))

/-- Comparing the elements of a sum side by side is an equivalence relation. -/
theorem eitherEquivalence (hE : Equivalence E) (hF : Equivalence F) :
    Equivalence (Either E F) :=
  ⟨fun s => Sum.rec (motive := fun s => Either E F s s) hE.refl hF.refl s,
    fun {s t} => Sum.rec (motive := fun s => ∀ t, Either E F s t → Either E F t s)
      (fun a => Sum.rec (motive := fun t => Either E F (.inl a) t → Either E F t (.inl a))
        (fun _ h => hE.symm h) (fun _ h => h))
      (fun b => Sum.rec (motive := fun t => Either E F (.inr b) t → Either E F t (.inr b))
        (fun _ h => h) (fun _ h => hF.symm h)) s t,
    fun {s t w} => Sum.rec
      (motive := fun s => ∀ t w, Either E F s t → Either E F t w → Either E F s w)
      (fun a => Sum.rec
        (motive := fun t => ∀ w, Either E F (.inl a) t → Either E F t w → Either E F (.inl a) w)
        (fun _ => Sum.rec (fun _ h g => hE.trans h g) (fun _ _ g => g))
        (fun _ _ h _ => False.elim h))
      (fun b => Sum.rec
        (motive := fun t => ∀ w, Either E F (.inr b) t → Either E F t w → Either E F (.inr b) w)
        (fun _ _ h _ => False.elim h)
        (fun _ => Sum.rec (fun _ _ g => g) (fun _ h g => hF.trans h g))) s t w⟩

/-- **The count of a disjoint sum is the sum of the counts.** -/
theorem HasCard.sum (hE : Equivalence E) (hF : Equivalence F) {m n : Nat} (hA : HasCard E m)
    (hB : HasCard F n) : HasCard (Either E F) (Nat.add m n) :=
  let left (s : Sum A B) : Prop := Sum.rec (motive := fun _ => Prop) (fun _ => True)
    (fun _ => False) s
  let right (s : Sum A B) : Prop := Sum.rec (motive := fun _ => Prop) (fun _ => False)
    (fun _ => True) s
  HasCount.congr (HasCount.union
      (HasCount.image (Q := left) (eitherEquivalence hE hF) hA Sum.inl (fun _ _ => True.intro)
        (fun _ _ _ _ e => e) (fun _ _ _ _ e => e)
        (Sum.rec (fun a _ => ⟨a, True.intro, hE.refl a⟩) (fun _ h => False.elim h)))
      (HasCount.image (Q := right) (eitherEquivalence hE hF) hB Sum.inr (fun _ _ => True.intro)
        (fun _ _ _ _ e => e) (fun _ _ _ _ e => e)
        (Sum.rec (fun _ h => False.elim h) (fun b _ => ⟨b, True.intro, hF.refl b⟩)))
      (Sum.rec (fun _ => Sum.rec (fun _ _ h _ => h) (fun _ _ _ e => e))
        (fun _ _ h _ _ => h)))
    (Sum.rec (fun _ => ⟨fun _ => True.intro, fun _ => .inl True.intro⟩)
      (fun _ => ⟨fun _ => True.intro, fun _ => .inr True.intro⟩))

/-! ### Subtypes -/

/-- Elements of a subtype are compared in the ambient type. -/
def Within {A : Type u} (E : A → A → Prop) (P : A → Prop) (a b : Subtype P) : Prop :=
  E a.val b.val

/-- **The subtype cut out by `P` has `n` elements exactly when `P` has count `n`.** -/
theorem hasCard_subtype_iff (hE : Equivalence E) {P : A → Prop} {n : Nat} :
    Iff (HasCard (Within E P) n) (HasCount E P n) :=
  ⟨fun h => HasCount.image hE h (fun a => a.val) (fun a _ => a.property) (fun _ _ _ _ e => e)
      (fun _ _ _ _ e => e) (fun a p => ⟨⟨a, p⟩, True.intro, hE.refl a⟩),
    fun ⟨xs, ⟨inP, apart, cover⟩, len⟩ =>
      let ⟨ys, ⟨same, _⟩, apart, length⟩ := lift xs inP apart
      ⟨ys, ⟨fun _ _ => True.intro, apart, fun a _ =>
        let ⟨b, m, e⟩ := cover a.val a.property
        let ⟨c, mc, s⟩ := same b m
        ⟨c, mc, Eq.subst (motive := E a.val) s.symm e⟩⟩, length.trans len⟩⟩
where
  /-- A list of elements that satisfy `P` is a list of elements of the subtype. -/
  lift : (xs : List A) → (∀ a, List.Mem a xs → P a) → Pigeonhole.PairwiseNot E xs →
      Exists fun ys : List (Subtype P) =>
        And (And (∀ a, List.Mem a xs → Exists fun b => And (List.Mem b ys) (Eq b.val a))
            (∀ b, List.Mem b ys → List.Mem b.val xs))
          (And (Pigeonhole.PairwiseNot (Within E P) ys) (Eq ys.length xs.length))
    | .nil, _, _ => ⟨.nil, ⟨fun _ m => False.elim (List.not_mem_nil m),
        fun _ m => False.elim (List.not_mem_nil m)⟩, True.intro, rfl⟩
    | .cons x xs, inP, apart =>
      let ⟨ys, ⟨same, back⟩, apart', length⟩ := lift xs (fun a m => inP a (.tail x m)) apart.right
      ⟨.cons ⟨x, inP x (.head xs)⟩ ys, ⟨fun a m => match List.eq_or_mem_of_mem_cons m with
          | .inl e => ⟨⟨x, inP x (.head xs)⟩, .head ys, e.symm⟩
          | .inr m => let ⟨b, mb, s⟩ := same a m; ⟨b, .tail _ mb, s⟩,
        fun b m => match List.eq_or_mem_of_mem_cons m with
          | .inl e => Eq.subst (motive := fun b : Subtype P => List.Mem b.val (.cons x xs)) e.symm
              (.head xs)
          | .inr m => .tail x (back b m)⟩,
        ⟨fun b m => apart.left b.val (back b m), apart'⟩, congrArg Nat.succ length⟩

/-! ### Numberings of products -/

/-- A product of two numbered types can be numbered. -/
theorem HasNumbering.prod (hE : Equivalence E) (hF : Equivalence F) {m n : Nat}
    (hA : HasNumbering E m) (hB : HasNumbering F n) : HasNumbering (Both E F) (Nat.mul m n) :=
  let ⟨cA, s, hs⟩ := (hasNumbering_iff hE).mp hA
  let ⟨cB, t, ht⟩ := (hasNumbering_iff hF).mp hB
  (hasNumbering_iff (bothEquivalence hE hF)).mpr ⟨HasCard.prod hE hF cA cB,
    fun p q => Bool.and (s p.fst q.fst) (t p.snd q.snd), fun _ _ =>
      have both {a b : Bool} : Iff (Eq (Bool.and a b) .true) (And (Eq a .true) (Eq b .true)) :=
        Bool.rec (motive := fun a => Iff (Eq (Bool.and a b) .true) (And (Eq a .true) (Eq b .true)))
          ⟨fun h => False.elim (Bool.ne_false_of_eq_true h rfl), fun h => h.left⟩
          ⟨fun h => ⟨rfl, h⟩, fun h => h.right⟩ a
      Iff.trans both ⟨fun h => ⟨(hs _ _).mp h.left, (ht _ _).mp h.right⟩,
        fun h => ⟨(hs _ _).mpr h.left, (ht _ _).mpr h.right⟩⟩⟩

/-- A type in bijection with a numbered type can be numbered by the same indices. -/
theorem HasNumbering.of_bijection (hE : Equivalence E) {n : Nat} (hB : HasNumbering F n)
    (f : A → B) (g : B → A) (f_congr : ∀ a b, E a b → F (f a) (f b))
    (g_congr : ∀ a b, F a b → E (g a) (g b)) (gf : ∀ a, E (g (f a)) a)
    (fg : ∀ b, F (f (g b)) b) : HasNumbering E n :=
  let ⟨enter, back, congr, be, eb⟩ := hB
  ⟨fun a => enter (f a), fun i => g (back i), fun a b e => congr _ _ (f_congr a b e),
    fun a => hE.trans (g_congr _ _ (be (f a))) (gf a), fun i => (congr _ _ (fg (back i))).trans
      (eb i)⟩

end Omega.FiniteCount
