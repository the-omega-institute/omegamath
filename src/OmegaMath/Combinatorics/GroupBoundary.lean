/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
Adapted from https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Nc/Plus/Interface.lean
The namespace and proofs use the Lean Init interface.
-/
module
prelude

public import Init
import OmegaBuild.Commands

compile_only_with_mathlib

/-! Omega original.

An item crosses a group boundary when exactly one of its two holders belongs to that group.
-/

set_option autoImplicit false
@[expose] public section

namespace Omega.GroupBoundary

/-- The unit has exactly one holder in the group `g`. -/
def OneIn {A mm : Nat} {U : Type} (h0 h1 : U → Fin A) (a : Fin A → Fin mm) (g : Fin mm) (id : U) : Prop :=
  (a (h0 id) = g ∧ a (h1 id) ≠ g) ∨ (a (h0 id) ≠ g ∧ a (h1 id) = g)

instance {A mm : Nat} {U : Type} (h0 h1 : U → Fin A) (a : Fin A → Fin mm) (g : Fin mm) (id : U) :
    Decidable (OneIn h0 h1 a g id) := by unfold OneIn; infer_instance

end Omega.GroupBoundary
