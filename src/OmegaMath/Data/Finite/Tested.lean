/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Data.Finite.Functions

/-!
Omega original.

Predicates with a Boolean test. They are closed under conjunction and under quantifiers over a
numbered type, and functions from finitely many indices into a numbered type can be numbered.
-/

noncomputable section

@[expose] public section

namespace Omega.FiniteCount

open Omega Omega.FiniteIndex

variable {X : Type w} {A : Type u} {E : A → A → Prop}

/-- Some Boolean function tells the elements with `P` from the others. -/
def Tested {X : Type w} (P : X → Prop) : Prop :=
  Exists fun m : X → Bool => ∀ x, Iff (Eq (m x) .true) (P x)

namespace Tested

/-- A predicate equivalent to a tested one is tested. -/
theorem congr {P Q : X → Prop} (h : Tested P) (same : ∀ x, Iff (P x) (Q x)) : Tested Q :=
  let ⟨m, hm⟩ := h
  ⟨m, fun x => Iff.trans (hm x) (same x)⟩

/-- A tested predicate holds or fails at every element. -/
theorem or_not {P : X → Prop} (h : Tested P) (x : X) : Or (P x) (Not (P x)) :=
  let ⟨m, hm⟩ := h
  Bool.rec (motive := fun b => Eq (m x) b → Or (P x) (Not (P x)))
    (fun f => .inr (fun p => Bool.ne_false_of_eq_true ((hm x).mpr p) f))
    (fun t => .inl ((hm x).mp t)) (m x) rfl

/-- The conjunction of two tested predicates is tested. -/
theorem and {P Q : X → Prop} (hP : Tested P) (hQ : Tested Q) : Tested (fun x => And (P x) (Q x)) :=
  let ⟨m, hm⟩ := hP
  let ⟨n, hn⟩ := hQ
  ⟨fun x => Bool.rec (motive := fun _ => Bool) .false (n x) (m x), fun x =>
    Bool.rec (motive := fun b => Eq (m x) b →
        Iff (Eq (Bool.rec (motive := fun _ => Bool) .false (n x) b) .true) (And (P x) (Q x)))
      (fun f => ⟨fun e => False.elim (Bool.ne_false_of_eq_true e rfl),
        fun h => False.elim (Bool.ne_false_of_eq_true ((hm x).mpr h.left) f)⟩)
      (fun t => ⟨fun e => ⟨(hm x).mp t, (hn x).mp e⟩, fun h => (hn x).mpr h.right⟩) (m x) rfl⟩

/-- The negation of a tested predicate is tested. -/
theorem not {P : X → Prop} (h : Tested P) : Tested (fun x => Not (P x)) :=
  let ⟨m, hm⟩ := h
  ⟨fun x => Bool.rec (motive := fun _ => Bool) .true .false (m x), fun x =>
    Bool.rec (motive := fun b => Eq (m x) b →
        Iff (Eq (Bool.rec (motive := fun _ => Bool) .true .false b) .true) (Not (P x)))
      (fun f => ⟨fun _ p => Bool.ne_false_of_eq_true ((hm x).mpr p) f, fun _ => rfl⟩)
      (fun t => ⟨fun e => False.elim (Bool.ne_false_of_eq_true e rfl),
        fun n => False.elim (n ((hm x).mp t))⟩) (m x) rfl⟩

/-- A tested predicate stays tested when a map is applied first. -/
theorem comp {Y : Type v} {P : X → Prop} (h : Tested P) (f : Y → X) : Tested (fun y => P (f y)) :=
  let ⟨m, hm⟩ := h
  ⟨fun y => m (f y), fun y => hm (f y)⟩

/-- Holding at every index is tested if it is tested at each index. -/
theorem all_index : (n : Nat) → {Q : X → FiniteIndex n → Prop} →
    (∀ i, Tested (fun x => Q x i)) → Tested (fun x => ∀ i, Q x i)
  | .zero, _, _ => ⟨fun _ => .true, fun _ => ⟨fun _ i => False.elim (elimZero i), fun _ => rfl⟩⟩
  | .succ n, _, h => ((h .zero).and (all_index n (fun i => h i.succ))).congr
      (fun _ => ⟨fun h => all_succ h.left h.right, fun h => ⟨h .zero, fun i => h i.succ⟩⟩)

/-- Holding at some element of a numbered type is tested if it is tested at each element. -/
theorem exists_of_numbering (hE : Equivalence E) {n : Nat} (hA : HasNumbering E n)
    {Q : X → A → Prop} (respects : ∀ x, Respects E (Q x)) (h : ∀ a, Tested (fun x => Q x a)) :
    Tested (fun x => Exists (Q x)) :=
  let ⟨enter, back, _, be, _⟩ := hA
  (not (all_index n (fun i => not (h (back i))))).congr (fun x =>
    ⟨fun no => match HasCount.exists_or_forall eqEquivalence (hasCard_index n)
          (Q := fun i => Q x (back i)) (S := fun i => Not (Q x (back i)))
          (fun _ _ e p => Eq.subst (motive := fun i => Not (Q x (back i))) e p)
          (fun i _ => (h (back i)).or_not x) with
        | .inl ⟨i, _, q⟩ => ⟨back i, q⟩
        | .inr never => False.elim (no (fun i => never i True.intro)),
      fun ⟨a, q⟩ no => no (enter a) (respects x _ _
        (hE.symm (be a)) q)⟩)

/-- A predicate that does not depend on the element is tested if it is decided. -/
theorem const {p : Prop} (h : Or p (Not p)) : Tested (fun _ : X => p) :=
  match h with
  | .inl h => ⟨fun _ => .true, fun _ => ⟨fun _ => h, fun _ => rfl⟩⟩
  | .inr n => ⟨fun _ => .false, fun _ => ⟨fun e => False.elim (Bool.ne_false_of_eq_true e rfl),
      fun h => False.elim (n h)⟩⟩

/-- An implication between tested predicates is tested. -/
theorem imp {P Q : X → Prop} (hP : Tested P) (hQ : Tested Q) : Tested (fun x => P x → Q x) :=
  (not (hP.and (not hQ))).congr (fun x => ⟨fun no p => match hQ.or_not x with
      | .inl q => q
      | .inr n => False.elim (no ⟨p, n⟩),
    fun h ⟨p, n⟩ => n (h p)⟩)

/-- Holding at every element of a numbered type is tested if it is tested at each element. -/
theorem forall_of_numbering (hE : Equivalence E) {n : Nat} (hA : HasNumbering E n)
    {Q : X → A → Prop} (respects : ∀ x, Respects E (Q x)) (h : ∀ a, Tested (fun x => Q x a)) :
    Tested (fun x => ∀ a, Q x a) :=
  (not (exists_of_numbering hE hA (Q := fun x a => Not (Q x a))
    (fun x _ _ e no q => no (respects x _ _ (hE.symm e) q)) (fun a => not (h a)))).congr
    (fun x => ⟨fun no a => match (h a).or_not x with
        | .inl q => q
        | .inr n => False.elim (no ⟨a, n⟩),
      fun all ⟨a, n⟩ => n (all a)⟩)

end Tested

/-- A numbered type has a Boolean equality test. -/
theorem HasNumbering.tested (hE : Equivalence E) {n : Nat} (h : HasNumbering E n) (b : A) :
    Tested (fun a => E a b) :=
  let ⟨_, m, hm⟩ := (hasNumbering_iff hE).mp h
  ⟨fun a => m a b, fun a => hm a b⟩

/-- **Functions can be numbered.** The functions from `n` indices into a type numbered by `m`
indices can be numbered by `m ^ n` indices. -/
theorem HasNumbering.functions (hE : Equivalence E) {m : Nat} (h : HasNumbering E m) (n : Nat) :
    HasNumbering (Pointwise (ι := FiniteIndex n) E) (Nat.pow m n) :=
  let ⟨card, test, ht⟩ := (hasNumbering_iff hE).mp h
  let ⟨all, hall⟩ := Tested.all_index (X := Prod (FiniteIndex n → A) (FiniteIndex n → A)) n
    (Q := fun p i => E (p.fst i) (p.snd i))
    (fun i => ⟨fun p => test (p.fst i) (p.snd i), fun p => ht (p.fst i) (p.snd i)⟩)
  (hasNumbering_iff (pointwiseEquivalence hE)).mpr
    ⟨HasCard.functions hE (hasNumbering_index n) card, fun f g => all ⟨f, g⟩,
      fun f g => hall ⟨f, g⟩⟩

end Omega.FiniteCount
