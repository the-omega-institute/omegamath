/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaInit.Core

/-!
Omega original.

The entry of an option that is not `none`.
-/

noncomputable section

@[expose] public section

namespace Omega.OptionCases

open Omega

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
