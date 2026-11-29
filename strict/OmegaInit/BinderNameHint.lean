/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joachim Breitner
-/
module
prelude
public import OmegaInit.Prelude

public section

-- Lean's rewriting tactics locate the hint by its literal constant name.
set_option linter.unusedVariables false in
abbrev binderNameHint {α : Sort u} {β : Sort v} {γ : Sort w} (v : α) (binder : β) (e : γ) : γ := e

set_option allowUnsafeReducibility true in
attribute [implicit_reducible] binderNameHint
port_simp_pre binderNameHint

namespace Omega
export _root_ (binderNameHint binderNameHint.eq_1)
end Omega
