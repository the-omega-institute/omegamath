/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Computability.Recursive.List
public import OmegaMath.Computability.Recursive.Search

/-!
Omega original.

Every natural number read as a program for a primitive recursive function, and the function that
evaluates all programs. The programs describe exactly the primitive recursive functions. Their
evaluation is total recursive, by a search for a finite table of values in which every entry follows
from earlier ones, and it is not primitive recursive.
-/

noncomputable section

@[expose] public section

namespace Omega.Computability

open Omega Pairing
open Coding (nat)

namespace Program

/-! ### Programs and their values -/

/-- One of six values, chosen by a number; every number from five on chooses the last one. -/
def byTag {Y : Type u} (y₀ y₁ y₂ y₃ y₄ y₅ : Y) (t : Nat) : Y :=
  Nat.rec (motive := fun _ => Y) y₀ (fun t _ =>
    Nat.rec (motive := fun _ => Y) y₁ (fun t _ =>
      Nat.rec (motive := fun _ => Y) y₂ (fun t _ =>
        Nat.rec (motive := fun _ => Y) y₃ (fun t _ =>
          Nat.rec (motive := fun _ => Y) y₄ (fun _ _ => y₅) t) t) t) t) t

/-- A statement about all six values and one tag may be checked tag by tag. -/
theorem byTag_elim (P : Nat → Prop) (h₀ : P 0) (h₁ : P 1) (h₂ : P 2) (h₃ : P 3)
    (h₄ : P 4) (h₅ : ∀ t : Nat, P t.succ.succ.succ.succ.succ) (t : Nat) : P t :=
  Nat.rec (motive := P) h₀ (fun t _ =>
    Nat.rec (motive := fun t => P t.succ) h₁ (fun t _ =>
      Nat.rec (motive := fun t => P t.succ.succ) h₂ (fun t _ =>
        Nat.rec (motive := fun t => P t.succ.succ.succ) h₃ (fun t _ =>
          Nat.rec (motive := fun t => P t.succ.succ.succ.succ) h₄ (fun t _ => h₅ t) t) t) t) t) t

/-- The value at `x` of the program `m + 1`, where `m` is the number of a tag and of two programs
with the value functions `f` and `g`: the successor, the two components, a pair, a composition or a
recursion. -/
def combine (f g : Nat → Nat) (t x : Nat) : Nat :=
  byTag x.succ (left x) (right x) (pair (f x) (g x)) (f (g x)) (recursion f g x) t

/-- The value at `x` of the program `e`, if `e` is at most the given bound. -/
def valueTo (bound : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ _ => Nat.zero)
    (fun _ value e x => Nat.rec (motive := fun _ => Nat) Nat.zero
      (fun m _ => combine (value (left (right m))) (value (right (right m))) (left m) x) e) bound

/-- The value at `x` of the program with the number `e`. The program zero has the value zero. -/
def value (e x : Nat) : Nat := valueTo e e x

/-- Recursions with pointwise equal data are equal. -/
private theorem recursion_congr {f f' g g' : Nat → Nat} (hf : ∀ x, Eq (f x) (f' x))
    (hg : ∀ x, Eq (g x) (g' x)) (x : Nat) : Eq (recursion f g x) (recursion f' g' x) :=
  Nat.rec (motive := fun n => Eq
      (Nat.rec (motive := fun _ => Nat) (f (left x))
        (fun k y => g (pair (left x) (pair k y))) n)
      (Nat.rec (motive := fun _ => Nat) (f' (left x))
        (fun k y => g' (pair (left x) (pair k y))) n)) (hf (left x))
    (fun k ih => (congrArg (fun y => g (pair (left x) (pair k y))) ih).trans (hg _)) (right x)

/-- The combination depends only on the values of the two parts. -/
private theorem combine_congr {f f' g g' : Nat → Nat} (hf : ∀ x, Eq (f x) (f' x))
    (hg : ∀ x, Eq (g x) (g' x)) (t x : Nat) : Eq (combine f g t x) (combine f' g' t x) :=
  byTag_elim (fun t => Eq (combine f g t x) (combine f' g' t x)) rfl rfl rfl
    (Eq.map₂ pair (hf x) (hg x)) ((congrArg f (hg x)).trans (hf (g' x)))
    (fun _ => recursion_congr hf hg x) t

/-- The bound does not matter as soon as it is at least the number of the program. -/
private theorem valueTo_eq (s : Nat) : ∀ s' e, Nat.le e s → Nat.le e s' →
    ∀ x, Eq (valueTo s e x) (valueTo s' e x) :=
  have zero : ∀ s x, Eq (valueTo s Nat.zero x) Nat.zero := fun s _ =>
    Nat.rec (motive := fun s => Eq (valueTo s Nat.zero _) Nat.zero) rfl (fun _ _ => rfl) s
  Nat.rec (motive := fun s => ∀ s' e, Nat.le e s → Nat.le e s' →
      ∀ x, Eq (valueTo s e x) (valueTo s' e x))
    (fun s' e le _ x => Eq.subst (motive := fun e => Eq (valueTo Nat.zero e x) (valueTo s' e x))
      (Nat.le_antisymm le (Nat.zero_le e)).symm (zero s' x).symm)
    (fun s ih s' e => Nat.rec (motive := fun e => Nat.le e s.succ → Nat.le e s' →
        ∀ x, Eq (valueTo s.succ e x) (valueTo s' e x))
      (fun _ _ x => (zero s' x).symm)
      (fun m _ le => Nat.rec (motive := fun s' => Nat.le m.succ s' →
          ∀ x, Eq (valueTo s.succ m.succ x) (valueTo s' m.succ x))
        (fun le' => False.elim (Nat.not_succ_le_zero m le'))
        (fun t _ le' x =>
          have inner := components_le (right m)
          have part : ∀ {a}, Nat.le a (right m) → ∀ x, Eq (valueTo s a x) (valueTo t a x) :=
            fun l =>
              have below := Nat.le_trans l (components_le m).right
              ih t _ (Nat.le_trans below (Nat.le_of_succ_le_succ le))
                (Nat.le_trans below (Nat.le_of_succ_le_succ le'))
          combine_congr (part inner.left) (part inner.right) (left m) x) s') e) s

/-- The value of a composed program is the combination of the values of its two parts. -/
theorem value_succ (m x : Nat) : Eq (value m.succ x)
    (combine (value (left (right m))) (value (right (right m))) (left m) x) :=
  have inner := components_le (right m)
  have part : ∀ {a}, Nat.le a (right m) → ∀ x, Eq (valueTo m a x) (value a x) := fun l =>
    valueTo_eq m _ _ (Nat.le_trans l (components_le m).right) (Nat.le_refl _)
  combine_congr (part inner.left) (part inner.right) (left m) x

/-- The number of the program with a given tag and two given parts. -/
def compose (t a b : Nat) : Nat := (pair t (pair a b)).succ

/-- The value of the program with a given tag and two given parts. -/
theorem value_compose (t a b x : Nat) :
    Eq (value (compose t a b) x) (combine (value a) (value b) t x) :=
  have inner := right_pair t (pair a b)
  (value_succ (pair t (pair a b)) x).trans
    ((congrArg (fun m => combine (value (left m)) (value (right m)) (left (pair t (pair a b))) x)
      inner).trans ((congrArg (fun t' => combine (value (left (pair a b)))
        (value (right (pair a b))) t' x) (left_pair t (pair a b))).trans
      (Eq.map₂ (fun u v => combine (value u) (value v) t x) (left_pair a b) (right_pair a b))))

/-- Every primitive recursive function has a program. -/
theorem exists_program {f : Nat → Nat} (h : PrimitiveRecursive f) :
    Exists (fun e => ∀ x, Eq (value e x) (f x)) :=
  have two : ∀ (t : Nat) {f g k : Nat → Nat}, Exists (fun e => ∀ x, Eq (value e x) (f x)) →
      Exists (fun e => ∀ x, Eq (value e x) (g x)) → (∀ x, Eq (combine f g t x) (k x)) →
      Exists (fun e => ∀ x, Eq (value e x) (k x)) := fun t _ _ _ hf hg hk =>
    hf.elim (fun a ha => hg.elim (fun b hb => Exists.intro (compose t a b) (fun x =>
      (value_compose t a b x).trans ((combine_congr ha hb t x).trans (hk x)))))
  have none : Exists (fun e => ∀ x, Eq (value e x) Nat.zero) := Exists.intro Nat.zero (fun _ => rfl)
  PrimitiveRecursive.rec (motive := fun f _ => Exists (fun e => ∀ x, Eq (value e x) (f x))) none
    (two 0 none none (fun _ => rfl)) (two 1 none none (fun _ => rfl))
    (two 2 none none (fun _ => rfl)) (fun _ _ hf hg => two 3 hf hg (fun _ => rfl))
    (fun _ _ hf hg => two 4 hf hg (fun _ => rfl)) (fun _ _ hf hg => two 5 hf hg (fun _ => rfl))
    (fun _ e ih => ih.elim (fun a ha => Exists.intro a (fun x => (ha x).trans (e x)))) h

/-- Every program describes a primitive recursive function. -/
theorem primitiveRecursive_value (e : Nat) : PrimitiveRecursive (value e) :=
  have general : ∀ s e, PrimitiveRecursive (valueTo s e) := fun s =>
    Nat.rec (motive := fun s => ∀ e, PrimitiveRecursive (valueTo s e)) (fun _ => .zero)
      (fun s ih e => Nat.rec (motive := fun e => PrimitiveRecursive (valueTo s.succ e)) .zero
        (fun m _ => byTag_elim (fun t => PrimitiveRecursive
            (combine (valueTo s (left (right m))) (valueTo s (right (right m))) t))
          .succ .left .right (.pair (ih _) (ih _))
          (.comp (f := valueTo s (left (right m))) (g := valueTo s (right (right m))) (ih _) (ih _))
          (fun _ => .recursion (ih _) (ih _)) (left m)) e) s
  general e e

/-- **The programs describe exactly the primitive recursive functions.** -/
theorem primitiveRecursive_iff_exists_program (f : Nat → Nat) :
    Iff (PrimitiveRecursive f) (Exists (fun e => ∀ x, Eq (value e x) (f x))) :=
  Iff.intro exists_program
    (fun h => h.elim (fun e he => (primitiveRecursive_value e).congr he))

/-- **Evaluation is not primitive recursive**: no primitive recursive function evaluates all
programs at all arguments. -/
theorem not_primitiveRecursive_value :
    Not (PrimitiveRecursive (fun n => value (left n) (right n))) := fun h =>
  have twice := PrimitiveRecursive.pair primitiveRecursive_closed.id primitiveRecursive_closed.id
  (exists_program (PrimitiveRecursive.comp .succ (.comp h twice))).elim (fun e he =>
    have same : Eq (value (left (pair e e)) (right (pair e e))) (value e e) :=
      Eq.map₂ value (left_pair e e) (right_pair e e)
    Nat.lt_irrefl (value e e) (Nat.le_of_eq ((congrArg Nat.succ same).symm.trans (he e).symm)))

end Program

end Omega.Computability
