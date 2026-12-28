/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module
prelude
public import OmegaInit.Control.Lawful.Basic
public import OmegaInit.Classical
public import OmegaInit.Ext

/- On the reader monad, cancellation of the map forgetting a graph value recovers
function extensionality. TransformerLaws verifies this implication from each full type:
  map_inj_of_left_inverse — fromMapInjectiveLeftInverse
  map_inj_right_of_nonempty — fromMapInjectiveNonempty
  map_inj_right — fromMapInjectiveMonad
Their zero-axiom implementations remain open.

Exists.choose.congr_simp contains the selector Exists.choose in its public equation.
ChoiceOperands checks its occurrence and choiceFromExistsChoose recovers Classical.choice
by applying that selector to a nonempty type with the constant true predicate. -/
