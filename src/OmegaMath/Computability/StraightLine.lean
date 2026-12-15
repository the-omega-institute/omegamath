/-
vp-vnp: a Lean 4 formalization of "VP != VNP over every field"
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
Adapted from https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Nc/Cut/Slp.lean
Changes include the namespace, imports and proofs for Lean Init.
-/
module
prelude

public import Init
import OmegaBuild.Commands

compile_only_with_mathlib

/-! Omega original.

Straight-line programs on a finite alphabet with arbitrary binary gates.
-/

set_option autoImplicit false

@[expose] public section

namespace Omega.StraightLine

variable {Inp ι : Type} {D : Nat}

/-- One step of a straight-line program with input coordinates `inp`. -/
def IsSlpStep (inp : ι → Inp → Fin D) (fn : Nat → Inp → Fin D) (k : Nat) : Prop :=
  (∃ i, fn k = inp i) ∨ (∃ c, fn k = fun _ => c) ∨
    ∃ i < k, ∃ j < k, ∃ φ : Fin D → Fin D → Fin D, ∀ x, fn k x = φ (fn i x) (fn j x)

end Omega.StraightLine
