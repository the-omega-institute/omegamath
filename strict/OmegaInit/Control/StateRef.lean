/-
Copyright (c) 2020 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Sebastian Ullrich

The State monad transformer using IO references.
-/
module
prelude
public import OmegaInit.System.ST
public import OmegaInit.Control.Reader

port_definition StateRefT' with_native_code

port_state_runner StateRefT'.run
port_state_runner StateRefT'.run'
attribute [always_inline, inline] Omega.StateRefT'.run Omega.StateRefT'.run'

port_definition StateRefT'.lift with_native_code with_pinned_visibility
attribute [always_inline, inline] Omega.StateRefT'.lift
port_definition StateRefT'.instMonad._aux_1 with_native_code with_pinned_visibility
port_definition StateRefT'.instMonad._aux_3 with_native_code with_pinned_visibility
port_definition StateRefT'.instMonad._aux_5 with_native_code with_pinned_visibility
port_definition StateRefT'.instMonad._aux_7 with_native_code with_pinned_visibility
port_definition StateRefT'.instMonad._aux_9 with_native_code with_pinned_visibility
port_definition StateRefT'.instMonad with_native_code with_pinned_visibility
attribute [instance] Omega.StateRefT'.instMonad
port_definition StateRefT'.instMonadLift with_native_code with_pinned_visibility
attribute [instance] Omega.StateRefT'.instMonadLift
port_definition StateRefT'.instMonadFunctor._aux_1 with_native_code with_pinned_visibility
port_definition StateRefT'.instMonadFunctor with_native_code with_pinned_visibility
attribute [instance] Omega.StateRefT'.instMonadFunctor
port_definition StateRefT'.instAlternativeOfMonad with_native_code with_pinned_visibility
attribute [instance] Omega.StateRefT'.instAlternativeOfMonad
port_definition StateRefT'.instMonadAttachOfMonad._aux_1 with_native_code with_pinned_visibility
port_definition StateRefT'.instMonadAttachOfMonad with_native_code with_pinned_visibility
attribute [instance] Omega.StateRefT'.instMonadAttachOfMonad

/- Open: StateRefT'.get at ST Unit reads a cell whose public handle is shared across
payload types. Pairing that handle with h : Nonempty σ would select an element of σ. -/
port_definition StateRefT'.set with_native_code with_pinned_visibility
attribute [inline] Omega.StateRefT'.set
/- Open: StateRefT'.modifyGet returns a selected element for the callback a ↦ (a, a).
The get field of StateRefT'.instMonadStateOfOfMonadLiftTST gives the same selector. -/

port_definition StateRefT'.instMonadExceptOf with_native_code with_pinned_visibility
attribute [instance] Omega.StateRefT'.instMonadExceptOf
attribute [always_inline] Omega.StateRefT'.instMonadExceptOf
port_definition instMonadControlStateRefT'._aux_1 with_native_code with_pinned_visibility
port_definition instMonadControlStateRefT'._aux_3 with_native_code with_pinned_visibility
port_definition instMonadControlStateRefT' with_native_code with_pinned_visibility
attribute [instance] Omega.instMonadControlStateRefT'
port_definition instMonadFinallyStateRefT'._aux_1 with_native_code with_pinned_visibility
port_definition instMonadFinallyStateRefT' with_native_code with_pinned_visibility
attribute [instance] Omega.instMonadFinallyStateRefT'
