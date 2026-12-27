/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Data.Finite.Product

/-!
Omega original.

Counting by classes: a coarser relation with `m` classes of `k` elements each gives `m * k`
elements. The classes of "same value under a map" are counted by the values that the map takes.
-/

noncomputable section

@[expose] public section

namespace Omega.FiniteCount

open Omega Omega.Pigeonhole

variable {A : Type u} {B : Type v} {E K : A → A → Prop} {F : B → B → Prop}

/-- **Classes of equal size.** Let `K` be coarser than `E`, let `P` consist of whole classes of
`K`, `m` in number, and let each of these have `k` elements modulo `E`. Then `P` has `m * k`
elements modulo `E`. -/
theorem HasCount.of_classes (hE : Equivalence E) (hK : Equivalence K)
    (finer : ∀ a b, E a b → K a b) {P : A → Prop} (hP : Respects K P) {m k : Nat}
    (h : HasCount K P m) (size : ∀ a, P a → HasCount E (K a) k) : HasCount E P (Nat.mul m k) :=
  let ⟨xs, enum, len⟩ := h
  HasCount.image hE (HasSum.count_pairs hK hE (c := fun _ => k) (Q := K)
      ⟨xs, enum, (sumList_const k xs).trans (congrArg (fun t => Nat.mul t k) len)⟩ hP
      (fun _ _ _ e q => hK.trans (hK.symm e) q) size)
    (fun p => p.snd) (fun _ h => hP _ _ h.right h.left) (fun _ _ _ _ e => e.right)
    (fun _ _ h g e => ⟨hK.trans h.right (hK.trans (finer _ _ e) (hK.symm g.right)), e⟩)
    (fun b p => ⟨⟨b, b⟩, ⟨p, hK.refl b⟩, hE.refl b⟩)

/-- A type that falls into `m` classes of `k` elements each has `m * k` elements. -/
theorem HasCard.of_classes (hE : Equivalence E) (hK : Equivalence K)
    (finer : ∀ a b, E a b → K a b) {m k : Nat} (h : HasCard K m)
    (size : ∀ a, HasCount E (K a) k) : HasCard E (Nat.mul m k) :=
  HasCount.of_classes hE hK finer (fun _ _ _ _ => True.intro) h (fun a _ => size a)

private theorem exists_representatives (hK : Equivalence K) : (xs : List A) →
    (∀ a b, List.Mem a xs → List.Mem b xs → Or (K a b) (Not (K a b))) →
    Exists fun ys : List A => And (PairwiseNot K ys) (And (∀ b, List.Mem b ys → List.Mem b xs)
      (And (∀ a, List.Mem a xs → Exists fun b => And (List.Mem b ys) (K a b))
        (Nat.le ys.length xs.length)))
  | .nil, _ => ⟨.nil, True.intro, fun _ m => m, fun _ m => False.elim (List.not_mem_nil m),
      Nat.le_refl _⟩
  | .cons x xs, dec =>
    let ⟨ys, apart, sub, cover, len⟩ := exists_representatives hK xs
      (fun a b ma mb => dec a b (.tail x ma) (.tail x mb))
    match FiniteCount.exists_or_forall (Q := K x) (S := fun b => Not (K x b)) ys
        (fun b m => dec x b (.head xs) (.tail x (sub b m))) with
    | .inl ⟨b, m, e⟩ => ⟨ys, apart, fun b m => .tail x (sub b m), fun a ma =>
        match List.eq_or_mem_of_mem_cons ma with
        | .inl s => ⟨b, m, Eq.subst (motive := fun t => K t b) s.symm e⟩
        | .inr ma => cover a ma, Nat.le_trans len (Nat.le_succ _)⟩
    | .inr no => ⟨.cons x ys, ⟨no, apart⟩, fun b m => match List.eq_or_mem_of_mem_cons m with
          | .inl s => Eq.subst (motive := fun t => List.Mem t (.cons x xs)) s.symm (.head xs)
          | .inr m => .tail x (sub b m),
        fun a ma => match List.eq_or_mem_of_mem_cons ma with
          | .inl s => ⟨x, .head ys, Eq.subst (motive := fun t => K t x) s.symm (hK.refl x)⟩
          | .inr ma => let ⟨b, m, e⟩ := cover a ma; ⟨b, .tail x m, e⟩, Nat.succ_le_succ len⟩

/-- **A decided coarser relation has a finite number of classes**, at most the number of
elements. -/
theorem HasCount.exists_classes (hK : Equivalence K) (finer : ∀ a b, E a b → K a b)
    {P : A → Prop} {n : Nat} (h : HasCount E P n)
    (decided : ∀ a b, P a → P b → Or (K a b) (Not (K a b))) :
    Exists fun m => And (Nat.le m n) (HasCount K P m) :=
  let ⟨xs, ⟨inP, _, cover⟩, len⟩ := h
  let ⟨ys, apart, sub, cover', less⟩ := exists_representatives hK xs
    (fun a b ma mb => decided a b (inP a ma) (inP b mb))
  ⟨ys.length, Eq.subst (motive := Nat.le _) len less, ys,
    ⟨fun b m => inP b (sub b m), apart, fun a p =>
      let ⟨b, m, e⟩ := cover a p
      let ⟨c, mc, r⟩ := cover' b m
      ⟨c, mc, hK.trans (finer _ _ e) r⟩⟩, rfl⟩

/-! ### The values of a map -/

/-- Having the same value under a map is an equivalence relation. -/
theorem sameValueEquivalence (hF : Equivalence F) (f : A → B) :
    Equivalence (fun a b => F (f a) (f b)) :=
  ⟨fun a => hF.refl (f a), fun h => hF.symm h, fun h g => hF.trans h g⟩

private theorem exists_sources {f : A → B} : (ys : List B) →
    (∀ b, List.Mem b ys → Exists fun a => F (f a) b) →
    Exists fun xs : List A => And (Eq xs.length ys.length)
      (And (∀ a, List.Mem a xs → Exists fun b => And (List.Mem b ys) (F (f a) b))
        (And (∀ b, List.Mem b ys → Exists fun a => And (List.Mem a xs) (F (f a) b))
          (Equivalence F → PairwiseNot F ys → PairwiseNot (fun a b => F (f a) (f b)) xs)))
  | .nil, _ => ⟨.nil, rfl, fun _ m => False.elim (List.not_mem_nil m),
      fun _ m => False.elim (List.not_mem_nil m), fun _ _ => True.intro⟩
  | .cons y ys, hit =>
    let ⟨a, e⟩ := hit y (.head ys)
    let ⟨xs, len, toY, toX, apart⟩ := exists_sources ys (fun b m => hit b (.tail y m))
    ⟨.cons a xs, congrArg Nat.succ len,
      fun c m => match List.eq_or_mem_of_mem_cons m with
        | .inl s => ⟨y, .head ys, Eq.subst (motive := fun t => F (f t) y) s.symm e⟩
        | .inr m => let ⟨b, mb, r⟩ := toY c m; ⟨b, .tail y mb, r⟩,
      fun b m => match List.eq_or_mem_of_mem_cons m with
        | .inl s => ⟨a, .head xs, Eq.subst (motive := F (f a)) s.symm e⟩
        | .inr m => let ⟨c, mc, r⟩ := toX b m; ⟨c, .tail a mc, r⟩,
      fun hF hy => ⟨fun c m r =>
        let ⟨b, mb, s⟩ := toY c m
        hy.left b mb (hF.trans (hF.symm e) (hF.trans r s)), apart hF hy.right⟩⟩

/-- **Two ways to count the image of a map agree**: the elements of the target that are values,
and the elements of the source up to having the same value. -/
theorem hasCount_range_iff (hF : Equivalence F) (f : A → B) {m : Nat} :
    Iff (HasCount F (fun b => Exists fun a => F (f a) b) m)
      (HasCard (fun a b => F (f a) (f b)) m) :=
  ⟨fun ⟨ys, ⟨hit, apart, cover⟩, len⟩ =>
      let ⟨xs, len', _, toX, apart'⟩ := exists_sources ys hit
      ⟨xs, ⟨fun _ _ => True.intro, apart' hF apart, fun a _ =>
        let ⟨b, m, e⟩ := cover (f a) ⟨a, hF.refl _⟩
        let ⟨c, mc, r⟩ := toX b m
        ⟨c, mc, hF.trans e (hF.symm r)⟩⟩, len'.trans len⟩,
    fun h => HasCount.image hF h f (fun a _ => ⟨a, hF.refl _⟩) (fun _ _ _ _ e => e)
      (fun _ _ _ _ e => e) (fun _ ⟨a, e⟩ => ⟨a, True.intro, hF.symm e⟩)⟩

end Omega.FiniteCount
