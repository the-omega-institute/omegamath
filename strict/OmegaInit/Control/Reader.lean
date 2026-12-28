/-
Copyright (c) 2017 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Ullrich
-/
module
prelude
public import OmegaInit.Control.Except

noncomputable section

@[expose] public section

namespace Omega

abbrev ReaderM (ρ : Type u) := ReaderT ρ Id

end Omega

port_definition instMonadAttachReaderTOfMonad.match_1 with_native_code
port_proof instMonadAttachReaderTOfMonad._proof_1
port_definition instMonadAttachReaderTOfMonad with_native_code
port_definition instMonadControlReaderT with_native_code
port_definition ReaderT.failure with_native_code
port_definition ReaderT.orElse with_native_code
port_definition ReaderT.instAlternativeOfMonad with_native_code
port_definition ReaderT.tryFinally with_native_code

attribute [instance] Omega.ReaderT.instAlternativeOfMonad
attribute [instance] Omega.instMonadControlReaderT
attribute [instance] Omega.ReaderT.tryFinally
attribute [instance] Omega.instMonadAttachReaderTOfMonad
