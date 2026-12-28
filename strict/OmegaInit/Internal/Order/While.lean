/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Graf
-/
module
prelude
public import OmegaInit.While
public import OmegaInit.Internal.Order.MonadTail

port_definition Lean.Loop.forIn_eq_of_monadTail.match_1 with_native_code

/- The pinned types of repeatM.Internal.eq_of_monadTail and repeatM.congr_simp
contain repeatM. A fixed-point implementation satisfying its public equation
yields choice by InitBoundaries.choiceFromRepeatM. Lean.Loop.forIn_eq_of_monadTail
and Lean.Loop.forIn.eq_1 require the full loop. InitBoundaries.WhileChoice.choiceFromLoop
recovers choice from its public behavior on the exception monad. -/
