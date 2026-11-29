/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Iterators.Combinators.Monadic.FlatMap
import OmegaInit.Data.Iterators.Combinators.FilterMap

namespace Omega

@[irreducible] public def Std.Iter.flatMapAfterM {α β α₂ γ : Type w} {m : Type w → Type w'}
    [Monad m] [MonadAttach m] [Std.Iterator α Id β] [Std.Iterator α₂ m γ]
    (f : β → m (Std.IterM (α := α₂) m γ)) (it₁ : Std.Iter (α := α) β)
    (it₂ : Option (Std.IterM (α := α₂) m γ)) :=
  letI : MonadLift Id m := ⟨Pure.pure⟩
  Std.IterM.flatMapAfterM f (Std.IterM.mapWithPostcondition (n := m) Pure.pure it₁.toIterM) it₂

end Omega

port_definition Std.Iter.flatMapM with_native_code with_pinned_visibility
port_definition Std.Iter.flatMapAfter with_native_code with_pinned_visibility
port_definition Std.Iter.flatMap with_native_code with_pinned_visibility

attribute [inline] Omega.Std.Iter.flatMap Omega.Std.Iter.flatMapAfter Omega.Std.Iter.flatMapM Omega.Std.Iter.flatMapAfterM
