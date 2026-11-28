/-
Copyright (c) 2016 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Sebastian Ullrich
-/
module
prelude
public import OmegaInit.Control.Except

port_definition StateT with_native_code
port_definition StateT.mk with_native_code
port_definition StateT.run with_native_code
port_definition StateT.run' with_native_code
port_definition StateT.pure with_native_code
port_definition StateT.bind.match_1 with_native_code
port_definition StateT.map with_native_code
port_definition StateT.bind with_native_code
port_definition StateT.get with_native_code
port_definition StateT.set with_native_code
port_definition StateT.modifyGet with_native_code
port_definition StateM with_native_code
port_definition instMonadAttachStateTOfMonad.match_1 with_native_code
port_proof instMonadAttachStateTOfMonad._proof_1
port_definition instMonadAttachStateTOfMonad with_native_code
port_definition instMonadStateOfStateTOfMonad with_native_code
port_private_declaration ForM.forIn.match_1
port_private_declaration ForM.forIn.match_3
port_definition ForM.forIn with_native_code
port_definition StateT.failure with_native_code
port_definition StateT.instMonad with_native_code
port_definition StateT.orElse with_native_code
port_definition StateT.instAlternative with_native_code
port_definition StateT.lift with_native_code
port_definition StateT.instMonadExceptOf with_native_code
port_definition StateT.instMonadFunctor with_native_code
port_definition StateT.instMonadLift with_native_code
port_definition StateT.monadControl with_native_code
port_definition StateT.tryFinally.match_1 with_native_code
port_definition StateT.tryFinally.match_3 with_native_code
port_definition StateT.tryFinally with_native_code

attribute [instance] Omega.StateT.instMonad
attribute [instance] Omega.StateT.instAlternative
attribute [instance] Omega.StateT.instMonadLift
attribute [instance] Omega.StateT.instMonadFunctor
attribute [instance] Omega.StateT.instMonadExceptOf
attribute [instance] Omega.instMonadStateOfStateTOfMonad
attribute [instance] Omega.StateT.monadControl
attribute [instance] Omega.StateT.tryFinally
attribute [instance] Omega.instMonadAttachStateTOfMonad

/- instSubsingletonStateM requires two state computations to be equal as functions.
SubsingletonState.iffState in OmegaChecks.InitInventory.TransformerLaws proves
equivalence to function extensionality over a subsingleton domain. This restricted
extensionality principle remains open. -/
