/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus Himmel
-/
module
prelude
public import OmegaInit.Data.Function
import OmegaInit.Data.Option.Lemmas

namespace Omega.Option

public theorem map_injective {α : Type u} {β : Type v} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Option.map f) := fun {a b} =>
  Option.casesOn (motive := fun a => ∀ b, Eq (Option.map f a) (Option.map f b) → Eq a b) a
    (fun b => Option.casesOn (motive := fun b => Eq none (Option.map f b) → Eq none b) b
      (fun _ => Omega.rfl) (fun y e => False.elim (Option.some_ne_none (f y) e.symm)))
    (fun x b => Option.casesOn (motive := fun b => Eq (some (f x)) (Option.map f b) → Eq (some x) b) b
      (fun e => False.elim (Option.some_ne_none (f x) e))
      (fun _ e => congrArg Option.some (hf (Option.some.inj e)))) b

end Omega.Option
