/-
Copyright (c) 2017 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Sebastian Ullrich
-/
module
prelude
public import OmegaInit.Data.Option.Basic
public import OmegaInit.Control.MonadAttach

port_definition OptionT with_native_code
port_definition OptionT.mk with_native_code
port_definition OptionT.lift with_native_code
port_definition OptionT.instMonadLift with_native_code
port_definition OptionT.run with_native_code
port_definition instMonadControlOptionTOfMonad with_native_code
port_definition instToBoolOption with_native_code
port_definition OptionT.bind.match_1 with_native_code
port_definition OptionT.bind with_native_code
port_definition OptionT.fail with_native_code
port_definition OptionT.pure with_native_code
port_definition OptionT.instMonad with_native_code
port_definition OptionT.orElse.match_1 with_native_code
port_definition OptionT.orElse with_native_code
port_definition OptionT.instAlternative with_native_code
port_definition OptionT.instInhabitedOfPure with_native_code
port_definition OptionT.instMonadAttach.match_1 with_native_code
port_definition OptionT.instMonadAttach with_native_code
port_definition OptionT.instMonadExceptOf with_native_code
port_definition OptionT.tryCatch with_native_code
port_definition OptionT.instMonadExceptOfPUnit with_native_code
port_definition OptionT.instMonadFunctor with_native_code

attribute [instance] Omega.instToBoolOption
attribute [instance] Omega.OptionT.instMonad
attribute [instance] Omega.OptionT.instInhabitedOfPure
attribute [instance] Omega.OptionT.instAlternative
attribute [instance] Omega.OptionT.instMonadLift
attribute [instance] Omega.OptionT.instMonadFunctor
attribute [instance] Omega.OptionT.instMonadExceptOfPUnit
attribute [instance] Omega.OptionT.instMonadExceptOf
attribute [instance] Omega.OptionT.instMonadAttach
attribute [instance] Omega.instMonadControlOptionTOfMonad
