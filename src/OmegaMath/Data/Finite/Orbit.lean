/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Arithmetic.Euclidean.Prime
public import OmegaMath.Data.Finite.Count

/-!
Omega original.

Counts modulo a number. If every class of a decided equivalence has a count divisible by `k`, so
has the whole. Applied to the orbits of a map whose `l`-th iterate is the identity, for a prime
`l`, this shows that a finite set and its fixed points have the same number of elements
modulo `l`.
-/

noncomputable section

@[expose] public section

namespace Omega.FiniteCount

open Omega Omega.Pigeonhole Omega.Arithmetic

variable {A : Type u} {E : A → A → Prop}

/-! ### Classes of divisible size -/

/-- A list can be thinned out to entries unrelated by a decided relation that still reach all. -/
private theorem exists_representatives {P : A → Prop} {K : A → A → Prop}
    (refl : ∀ a, K a a) (symm : ∀ a b, P a → P b → K a b → K b a)
    (decided : ∀ a b, P a → P b → Or (K a b) (Not (K a b))) : (xs : List A) →
    (∀ a, List.Mem a xs → P a) → Exists fun ys : List A =>
      And (And (∀ a, List.Mem a ys → P a) (PairwiseNot K ys))
        (∀ a, List.Mem a xs → Exists fun b => And (List.Mem b ys) (K b a))
  | .nil, _ => ⟨.nil, ⟨fun _ m => False.elim (List.not_mem_nil m), True.intro⟩,
      fun _ m => False.elim (List.not_mem_nil m)⟩
  | .cons x xs, inP =>
    let ⟨ys, ⟨inP', apart⟩, cover⟩ := exists_representatives refl symm decided xs
      (fun a m => inP a (.tail x m))
    have px := inP x (.head xs)
    match exists_or_forall (Q := fun y => K x y) (S := fun y => Not (K x y)) ys
        (fun y m => decided x y px (inP' y m)) with
    | .inl ⟨y, m, k⟩ => ⟨ys, ⟨inP', apart⟩, fun a ha => match List.eq_or_mem_of_mem_cons ha with
        | .inl e => ⟨y, m, Eq.subst (motive := K y) e.symm (symm x y px (inP' y m) k)⟩
        | .inr ha => cover a ha⟩
    | .inr no => ⟨.cons x ys, ⟨fun a ha => match List.eq_or_mem_of_mem_cons ha with
          | .inl e => Eq.subst (motive := P) e.symm px
          | .inr ha => inP' a ha, no, apart⟩,
        fun a ha => match List.eq_or_mem_of_mem_cons ha with
          | .inl e => ⟨x, .head ys, Eq.subst (motive := K x) e.symm (refl x)⟩
          | .inr ha => let ⟨b, m, k⟩ := cover a ha; ⟨b, .tail x m, k⟩⟩

private theorem dvd_of_representatives {P : A → Prop} {K : A → A → Prop}
    (finer : ∀ a b, E a b → K a b) (symm : ∀ a b, P a → P b → K a b → K b a)
    (trans : ∀ a b c, P a → P b → P c → K a b → K b c → K a c) (hP : Respects E P) {k : Nat}
    (size : ∀ a, P a → Exists fun c => HasCount E (fun b => And (P b) (K a b)) (Nat.mul k c)) :
    (ys : List A) → (∀ a, List.Mem a ys → P a) → PairwiseNot K ys → Exists fun c =>
      HasCount E (fun b => And (P b) (Exists fun a => And (List.Mem a ys) (K a b))) (Nat.mul k c)
  | .nil, _, _ => ⟨.zero, hasCount_zero (fun _ ⟨_, _, m, _⟩ => List.not_mem_nil m)⟩
  | .cons y ys, inP, apart =>
    let ⟨c, hc⟩ := size y (inP y (.head ys))
    let ⟨d, hd⟩ := dvd_of_representatives finer symm trans hP size ys
      (fun a m => inP a (.tail y m)) apart.right
    ⟨Nat.add c d, Eq.subst (motive := HasCount E _) (Nat.mul_add k c d).symm
      (HasCount.congr (HasCount.union hc hd
        (fun a b ⟨pa, ka⟩ ⟨pb, z, m, kb⟩ e => apart.left z m
          (have py := inP y (.head ys)
          have pz := inP z (.tail y m)
          trans y b z py pb pz (trans y a b py pa pb ka (finer a b e))
            (symm z b pz pb kb))))
        (fun _ => ⟨fun h => match h with
            | .inl ⟨p, k⟩ => ⟨p, y, .head ys, k⟩
            | .inr ⟨p, z, m, k⟩ => ⟨p, z, .tail y m, k⟩,
          fun ⟨p, z, m, k⟩ => match List.eq_or_mem_of_mem_cons m with
            | .inl e => .inl ⟨p, Eq.subst (motive := fun t => K t _) e k⟩
            | .inr m => .inr ⟨p, z, m, k⟩⟩))⟩

/-- **Classes of divisible size.** Let `K` be a decided relation, coarser than `E`, that is
symmetric and transitive on the elements with `P`. If the number of elements in each of its classes
is divisible by `k`, so is the number of all elements with `P`. -/
theorem HasCount.dvd_of_classes {P : A → Prop} {K : A → A → Prop}
    (hE : Equivalence E) (hP : Respects E P) (finer : ∀ a b, E a b → K a b)
    (symm : ∀ a b, P a → P b → K a b → K b a)
    (trans : ∀ a b c, P a → P b → P c → K a b → K b c → K a c)
    (decided : ∀ a b, P a → P b → Or (K a b) (Not (K a b))) {k n : Nat} (h : HasCount E P n)
    (size : ∀ a, P a → Exists fun c => HasCount E (fun b => And (P b) (K a b)) (Nat.mul k c)) :
    Arithmetic.Dvd k n :=
  let ⟨xs, ⟨inP, _, cover⟩, _⟩ := h
  let ⟨ys, ⟨inP', apart⟩, reach⟩ := exists_representatives
    (fun a => finer a a (hE.refl a)) symm decided xs inP
  let ⟨c, hc⟩ := dvd_of_representatives finer symm trans hP size ys inP' apart
  ⟨c, HasCount.unique hE h (hc.congr (fun a => ⟨fun q => q.left, fun p =>
    let ⟨b, m, e⟩ := cover a p
    let ⟨d, md, kd⟩ := reach b m
    ⟨p, d, md, trans d b a (inP' d md) (inP b m) p kd (finer b a (hE.symm e))⟩⟩))⟩

/-! ### Iterates -/

/-- The `n`-th iterate of a map. -/
def iterate {A : Type u} (s : A → A) (n : Nat) (a : A) : A :=
  Nat.rec (motive := fun _ => A) a (fun _ b => s b) n

/-- Iterates compose by adding their numbers of steps. -/
theorem iterate_add (s : A → A) (m : Nat) (a : A) : (n : Nat) →
    Eq (iterate s (Nat.add m n) a) (iterate s n (iterate s m a))
  | .zero => rfl
  | .succ n => congrArg s (iterate_add s m a n)

/-- One step may be taken first instead of last. -/
theorem iterate_succ_start (s : A → A) (a : A) : (n : Nat) →
    Eq (iterate s n (s a)) (iterate s n.succ a)
  | .zero => rfl
  | .succ n => congrArg s (iterate_succ_start s a n)

section

variable {s : A → A} (hE : Equivalence E) (congr : ∀ a b, E a b → E (s a) (s b))
include congr

/-- Iterates of a map that respects a relation respect it. -/
theorem iterate_congr {a b : A} (e : E a b) : (n : Nat) → E (iterate s n a) (iterate s n b)
  | .zero => e
  | .succ n => congr _ _ (iterate_congr e n)

include hE

private theorem period_cancel {a : A} {j k : Nat} (hj : E (iterate s j a) a)
    (h : E (iterate s (Nat.add j k) a) a) : E (iterate s k a) a :=
  hE.trans (hE.symm (iterate_congr congr hj k))
    (Eq.subst (motive := fun t => E t a) (iterate_add s j a k) h)

private theorem period_mul {a : A} {j : Nat} (hj : E (iterate s j a) a) : (n : Nat) →
    E (iterate s (Nat.mul j n) a) a
  | .zero => hE.refl a
  | .succ n => Eq.subst (motive := fun t => E t a) (iterate_add s (Nat.mul j n) a j).symm
      (hE.trans (iterate_congr congr (period_mul hj n) j) hj)

private theorem period_mod {a : A} {j : Nat} (hj : E (iterate s j a) a) (n : Nat) :
    E (iterate s n a) (iterate s (Nat.mod n j) a) :=
  Eq.subst (motive := fun t => E (iterate s t a) (iterate s (Nat.mod n j) a)) (Nat.div_add_mod n j)
    (Eq.subst (motive := fun t => E t (iterate s (Nat.mod n j) a))
      (iterate_add s (Nat.mul j (Nat.div n j)) a (Nat.mod n j)).symm
      (iterate_congr congr (period_mul hE congr hj (Nat.div n j)) (Nat.mod n j)))

/-- A point that returns after a prime number `l` of steps, and after a smaller positive number
of steps, is fixed. -/
private theorem fixed_of_periods {a : A} {l : Nat} (prime : IsPrime l) (hl : E (iterate s l a) a) :
    (bound j : Nat) → Nat.lt j bound → Nat.lt .zero j → Nat.lt j l → E (iterate s j a) a →
      E (s a) a
  | .zero, _, b, _, _, _ => False.elim (Nat.not_lt_zero _ b)
  | .succ bound, j, b, pos, small, hj =>
    let r := Nat.mod l j
    have back : Eq (Nat.add (Nat.mul j (Nat.div l j)) r) l := Nat.div_add_mod l j
    have hr : E (iterate s r a) a := hE.trans (hE.symm (period_mod hE congr hj l)) hl
    have less : Nat.lt r j := Nat.mod_lt l pos
    match Nat.eq_zero_or_pos r with
    | .inl z =>
      match prime.right j ⟨Nat.div l j, back.symm.trans (congrArg (Nat.add _) z)⟩ with
      | .inl one => Eq.subst (motive := fun t => E (iterate s t a) a) one hj
      | .inr e => False.elim (Nat.lt_irrefl l (Eq.subst (motive := fun t => Nat.lt t l) e small))
    | .inr p => fixed_of_periods prime hl bound r
        (Nat.lt_of_lt_of_le less (Nat.le_of_lt_succ b)) p (Nat.lt_trans less small) hr

end

/-! ### Orbits of a map of prime order -/

/-- The first `n` points `a`, `s a`, `s (s a)`, … of an orbit. -/
private def orbit {A : Type u} (s : A → A) (n : Nat) : A → List A :=
  Nat.rec (motive := fun _ => A → List A) (fun _ => .nil) (fun _ rest a => .cons a (rest (s a))) n

private theorem length_orbit (s : A → A) : (n : Nat) → (a : A) → Eq (orbit s n a).length n
  | .zero, _ => rfl
  | .succ n, a => congrArg Nat.succ (length_orbit s n (s a))

private theorem mem_orbit {s : A → A} {b : A} : (n : Nat) → (a : A) →
    Iff (List.Mem b (orbit s n a)) (Exists fun i => And (Nat.lt i n) (Eq b (iterate s i a)))
  | .zero, _ => ⟨fun m => False.elim (List.not_mem_nil m),
      fun ⟨i, l, _⟩ => False.elim (Nat.not_lt_zero i l)⟩
  | .succ n, a => ⟨fun m => match List.eq_or_mem_of_mem_cons m with
      | .inl e => ⟨.zero, Nat.zero_lt_succ n, e⟩
      | .inr m =>
        let ⟨i, l, e⟩ := (mem_orbit n (s a)).mp m
        ⟨i.succ, Nat.succ_lt_succ l, e.trans (iterate_succ_start s a i)⟩,
    fun h => match h with
      | ⟨.zero, _, e⟩ => List.mem_cons.mpr (.inl e)
      | ⟨.succ i, l, e⟩ => .tail a ((mem_orbit n (s a)).mpr
          ⟨i, Nat.lt_of_succ_lt_succ l, e.trans (iterate_succ_start s a i).symm⟩)⟩

/-- **Fixed points modulo a prime.** Let `s` be a map of a finite set to itself, and let its `l`-th
iterate be the identity for a prime `l`. Then the number of elements and the number of
fixed points differ by a multiple of `l`. -/
theorem HasCount.fixed_points (hE : Equivalence E) {P : A → Prop} (hP : Respects E P) {s : A → A}
    (congr : ∀ a b, E a b → E (s a) (s b)) (closed : ∀ a, P a → P (s a)) {l : Nat}
    (prime : IsPrime l) (period : ∀ a, P a → E (iterate s l a) a) {n f : Nat}
    (h : HasCount E P n) (hf : HasCount E (fun a => And (P a) (E (s a) a)) f) :
    Exists fun c => Eq n (Nat.add f (Nat.mul l c)) :=
  let Moved (a : A) : Prop := And (P a) (Not (E (s a) a))
  let K (a b : A) : Prop := Exists fun i => E (iterate s i a) b
  have fixRespects : Respects E (fun a => E (s a) a) := fun a b e r =>
    hE.trans (hE.symm (congr a b e)) (hE.trans r e)
  let ⟨_, k, hj, hk, sum⟩ := HasCount.split hE h (Q := fun a => E (s a) a) fixRespects
    (fun a p => HasCount.rel_or_not hE h (closed a p) p)
  have posl : Nat.lt .zero l := Nat.lt_trans (Nat.zero_lt_succ .zero) prime.left
  have movedNext {a : A} (h : Moved a) : Moved (s a) :=
    ⟨closed a h.left, fun r =>
      h.right (hE.trans (hE.symm (period (s a) (closed a h.left)))
        (match (generalizing := false) l, posl, period a h.left with
        | .zero, p, _ => False.elim (Nat.lt_irrefl _ p)
        | .succ m, _, back => hE.trans (Eq.subst (motive := fun t => E t (iterate s m.succ a))
            (iterate_succ_start s (s a) m) (Eq.subst (motive := fun t =>
              E (iterate s m (s (s a))) t) (iterate_succ_start s a m) (iterate_congr congr r m)))
            back))⟩
  have reduce {a b : A} (p : P a) (h : K a b) : Exists fun i =>
      And (Nat.lt i l) (E (iterate s i a) b) :=
    let ⟨i, e⟩ := h
    ⟨Nat.mod i l, Nat.mod_lt i posl, hE.trans (hE.symm (period_mod hE congr (period a p) i)) e⟩
  have apart : (m : Nat) → (a : A) → Nat.le m l → Moved a → PairwiseNot E (orbit s m a) :=
    Nat.rec (motive := fun m => (a : A) → Nat.le m l → Moved a → PairwiseNot E (orbit s m a))
      (fun _ _ _ => True.intro) (fun m ih a le h =>
        ⟨fun _ mb e =>
          let ⟨i, li, eb⟩ := (mem_orbit m (s a)).mp mb
          h.right (fixed_of_periods hE congr prime (period a h.left) i.succ.succ i.succ
            (Nat.lt_succ_self _) (Nat.zero_lt_succ i)
            (Nat.lt_of_lt_of_le (Nat.succ_lt_succ li) le)
            (Eq.subst (motive := fun t => E t a) (eb.trans (iterate_succ_start s a i))
              (hE.symm e))),
        ih (s a) (Nat.le_trans (Nat.le_succ m) le) (movedNext h)⟩)
  have movedIterate {a : A} (h : Moved a) (i : Nat) : Moved (iterate s i a) :=
    Nat.rec (motive := fun i => Moved (iterate s i a)) h (fun _ ih => movedNext ih) i
  have movedRespects : Respects E Moved := fun a b e h =>
    ⟨hP a b e h.left, fun r => h.right (fixRespects b a (hE.symm e) r)⟩
  let ⟨c, hc⟩ : Arithmetic.Dvd l k := HasCount.dvd_of_classes (K := K) hE movedRespects
    (fun _ _ e => ⟨.zero, e⟩)
    (fun a _ ha _ r =>
      let ⟨i, li, e⟩ := reduce ha.left r
      ⟨Nat.sub l i, hE.trans (iterate_congr congr (hE.symm e) _)
        (Eq.subst (motive := fun t => E t a) (iterate_add s i a (Nat.sub l i))
          (Eq.subst (motive := fun t => E (iterate s t a) a)
            (Nat.add_sub_of_le (Nat.le_of_lt li)).symm (period a ha.left)))⟩)
    (fun a _ _ _ _ _ ⟨i, e⟩ ⟨j, e'⟩ => ⟨Nat.add i j,
      hE.trans (Eq.subst (motive := fun t => E t (iterate s j _)) (iterate_add s i a j).symm
        (iterate_congr congr e j)) e'⟩)
    (fun a b ha hb => match FiniteCount.exists_or_forall (Q := fun x => E x b)
          (S := fun x => Not (E x b)) (orbit s l a) (fun _ m =>
            let ⟨i, _, e⟩ := (mem_orbit l a).mp m
            HasCount.rel_or_not hE h (Eq.subst (motive := P) e.symm (movedIterate ha i).left)
              hb.left) with
      | .inl ⟨_, m, e⟩ =>
        let ⟨i, _, ex⟩ := (mem_orbit l a).mp m
        .inl ⟨i, Eq.subst (motive := fun t => E t b) ex e⟩
      | .inr no => .inr (fun r =>
        let ⟨i, li, e⟩ := reduce ha.left r
        no _ ((mem_orbit l a).mpr ⟨i, li, rfl⟩) e))
    hk
    (fun a ha => ⟨Nat.zero.succ, orbit s l a, ⟨fun _ m =>
        let ⟨i, _, e⟩ := (mem_orbit l a).mp m
        ⟨Eq.subst (motive := Moved) e.symm (movedIterate ha i), i,
          Eq.subst (motive := E _) e.symm (hE.refl _)⟩,
      apart l a (Nat.le_refl l) ha,
      fun _ ⟨_, r⟩ =>
        let ⟨i, li, e⟩ := reduce ha.left r
        ⟨_, (mem_orbit l a).mpr ⟨i, li, rfl⟩, hE.symm e⟩⟩,
      (length_orbit s l a).trans (Nat.mul_one l).symm⟩)
  ⟨c, sum.symm.trans (Eq.trans (congrArg (fun t => Nat.add t k) (HasCount.unique hE hj hf))
    (congrArg (Nat.add f) hc))⟩

end Omega.FiniteCount
