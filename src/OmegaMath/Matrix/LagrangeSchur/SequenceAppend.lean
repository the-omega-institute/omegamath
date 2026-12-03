/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Data.Nat.Lemmas
public import OmegaMath.Matrix.LagrangeSchur.Sequence

/-!
Omega original.

Append for the existing finite Sequence, with precisely the sum and All interfaces
needed by finite unit-product coefficient sequences. Natural counts remain sums.
No length, subset, coefficient, or degree carrier is introduced.
-/

noncomputable section
@[expose] public section

namespace Omega.LagrangeSchur.Sequence

variable {α β : Type}

/-- Preserve the stored head function and place all positions of xs before ys. -/
def append (xs ys : Sequence α) : Sequence α :=
  Sequence.rec ys (fun head _ rest => .consFn head rest) xs

/-- Unit-product predicates pass to append without inspecting or identifying values. -/
theorem all_append (p : α → Prop) (xs ys : Sequence α) :
    All p xs → All p ys → All p (append xs ys) :=
  Sequence.rec (motive := fun xs => All p xs → All p ys → All p (append xs ys))
    (fun _ hy => hy)
    (fun _ _ ih hx hy => And.intro hx.left (ih hx.right hy)) xs

/-- The coefficient consumer maps multiplication by one more unit across term sequences. -/
theorem all_map (p : α → Prop) (q : β → Prop) (f : α → β)
    (h : ∀ x, p x → q (f x)) (xs : Sequence α) :
    All p xs → All q (map f xs) :=
  Sequence.rec (motive := fun xs => All p xs → All q (map f xs))
    (fun _ => True.intro)
    (fun x _ ih hx => And.intro (h (x .false) hx.left) (ih hx.right)) xs

/-- Mapping changes values, not the fold tree. In particular this transports natural counts. -/
theorem sum_map_eq {C : Type} (zero : C) (add : C → C → C)
    (f : α → β) (g : β → C) (xs : Sequence α) :
    Eq (sum zero add g (map f xs)) (sum zero add (fun x => g (f x)) xs) :=
  Sequence.rec (motive := fun xs =>
    Eq (sum zero add g (map f xs)) (sum zero add (fun x => g (f x)) xs))
    rfl
    (fun x _ ih => congrArg (fun rest => add (g (f (x .false))) rest) ih) xs

/-- Natural counting is a specialization of the existing sum, not a new length API. -/
theorem sum_append_nat (f : α → Nat) (xs ys : Sequence α) :
    Eq (sum Nat.zero Nat.add f (append xs ys))
      ((sum Nat.zero Nat.add f xs).add (sum Nat.zero Nat.add f ys)) :=
  Sequence.rec (motive := fun xs =>
    Eq (sum Nat.zero Nat.add f (append xs ys))
      ((sum Nat.zero Nat.add f xs).add (sum Nat.zero Nat.add f ys)))
    (Nat.zero_add (sum Nat.zero Nat.add f ys)).symm
    (fun x tail ih =>
      (congrArg (fun count : Nat => (f (x .false)).add count) ih).trans
        (Nat.add_assoc (f (x .false)) (sum Nat.zero Nat.add f tail)
          (sum Nat.zero Nat.add f ys)).symm) xs

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)
variable (law : r.Laws)
include law

/-- Ring-valued coefficient sums split across append, up to the actual ring congruence. -/
theorem sum_append (f : α → A) (xs ys : Sequence α) :
    r.eqv (sum r.zero r.add f (append xs ys))
      (r.add (sum r.zero r.add f xs) (sum r.zero r.add f ys)) :=
  Sequence.rec (motive := fun xs =>
    r.eqv (sum r.zero r.add f (append xs ys))
      (r.add (sum r.zero r.add f xs) (sum r.zero r.add f ys)))
    (law.symm (law.zero_add (sum r.zero r.add f ys)))
    (fun x tail ih =>
      law.trans (law.add_congr (law.refl (f (x .false))) ih)
        (law.symm (law.add_assoc (f (x .false)) (sum r.zero r.add f tail)
          (sum r.zero r.add f ys)))) xs

end Omega.LagrangeSchur.Sequence
