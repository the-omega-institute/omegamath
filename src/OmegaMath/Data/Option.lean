/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaInit.Prelude

/-!
Omega original.

Case distinction on an option, and the entry of an option that is not `none`.
-/

noncomputable section

@[expose] public section

namespace Omega.OptionCases

open Omega

/-- A present option is not `none`. -/
theorem some_ne_none {A : Type u} {a : A} (h : Eq (Option.some a) Option.none) : False :=
  Eq.mp (congrArg (fun o => Option.rec (motive := fun _ => Prop) False (fun _ => True) o) h)
    True.intro

/-- An option is `none` or has an entry. -/
theorem option_cases {A : Type u} (x : Option A) :
    Or (Eq x Option.none) (Exists (fun a => Eq x (Option.some a))) :=
  Option.rec (motive := fun x => Or (Eq x Option.none) (Exists (fun a => Eq x (Option.some a))))
    (Or.inl rfl) (fun a => Or.inr (Exists.intro a rfl)) x

/-- The entry of an option that is not `none`. -/
def valueOf {A : Type u} (x : Option A) : Not (Eq x Option.none) → A :=
  Option.rec (motive := fun x => Not (Eq x Option.none) → A) (fun h => False.elim (h rfl))
    (fun a _ => a) x

/-- An option that is not `none` consists of its entry. -/
theorem some_valueOf {A : Type u} (x : Option A) :
    ∀ h : Not (Eq x Option.none), Eq x (Option.some (valueOf x h)) :=
  Option.rec (motive := fun x => ∀ h : Not (Eq x Option.none), Eq x (Option.some (valueOf x h)))
    (fun h => False.elim (h rfl)) (fun _ _ => rfl) x

end Omega.OptionCases
