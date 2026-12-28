/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julia Markus Himmel
-/
module
prelude
public import OmegaInit.Data.String.Iter.Intercalate
public import OmegaInit.Data.String.Slice
public import OmegaInit.Data.Iterators.Consumers.Collect
import all OmegaInit.Data.String.Iter.Intercalate

namespace Omega.Std.Iter

@[simp] public theorem joinString_eq {α β : Type} [Iterator α Id β] [Iterators.Finite α Id]
    [ToString β] {it : Iter (α := α) β} :
    Eq (_finiteJoinString it) (String.join (List.map ToString.toString (Iter.Total.toList ⟨it⟩))) := Eq.refl _

@[simp] public theorem intercalateString_eq {α β : Type} [Iterator α Id β] [Iterators.Finite α Id]
    [ToString β] {s : String.Slice} {it : Iter (α := α) β} :
    Eq (_finiteIntercalateString s it)
      (String.intercalate (String.Slice.copy s) (List.map ToString.toString (Iter.Total.toList ⟨it⟩))) := Eq.refl _

end Omega.Std.Iter
