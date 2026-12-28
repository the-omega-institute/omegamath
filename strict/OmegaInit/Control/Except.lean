/-
Copyright (c) 2017 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jared Roesch, Sebastian Ullrich
-/
module
prelude
public import OmegaInit.Control.Basic
public import OmegaInit.Control.Id

port_definition Except.pure with_native_code
port_definition Except.map.match_1 with_native_code
port_definition Except.map with_native_code
port_proof Except.map.eq_1 by_reflexivity
port_proof Except.map.eq_2 by_reflexivity
port_definition Except.mapError with_native_code
port_definition Except.bind with_native_code
port_definition Except.toBool.match_1 with_native_code
port_definition Except.toBool with_native_code
port_definition Except.isOk with_native_code
port_definition Except.toOption with_native_code
port_definition Except.tryCatch with_native_code
port_definition Except.orElseLazy with_native_code
port_definition Except.instMonad with_native_code

/- Except.map_id identifies two functions. The two constructor equations above prove
equality at each input. The function equality remains open. -/

port_definition ExceptT with_native_code
port_definition ExceptT.mk with_native_code
port_definition ExceptT.run with_native_code
port_definition ExceptT.runK with_native_code
port_definition ExceptT.runCatch with_native_code
port_definition ExceptT.pure with_native_code
port_definition ExceptT.bindCont.match_1 with_native_code
port_definition ExceptT.bindCont with_native_code
port_definition ExceptT.bind with_native_code
port_definition ExceptT.map with_native_code
port_definition ExceptT.lift with_native_code
port_definition ExceptT.instMonadLiftExcept with_native_code
port_definition ExceptT.instMonadLift with_native_code
port_definition ExceptT.tryCatch with_native_code
port_definition ExceptT.instMonadFunctor with_native_code
port_definition ExceptT.instMonad with_native_code
port_definition ExceptT.adapt with_native_code

port_definition instMonadExceptOfExceptT with_native_code
port_definition instMonadExceptOfExceptTOfMonad with_native_code
port_definition instInhabitedExceptTOfMonad with_native_code
port_definition instMonadExceptOfExcept with_native_code
port_definition MonadExcept.orelse' with_native_code
port_definition observing with_native_code
port_definition liftExcept with_native_code
port_definition instMonadControlExceptTOfMonad with_native_code

port_native_records MonadFinally
public section
namespace Omega
export MonadFinally (tryFinally')
end Omega
end

port_definition MonadFinally.ctorIdx with_native_code
port_definition MonadFinally.noConfusionType with_native_code
port_definition MonadFinally.noConfusion with_native_code
port_definition MonadFinally.mk.noConfusion with_native_code
port_definition tryFinally with_native_code
port_definition Id.finally with_native_code
port_definition ExceptT.finally.match_1 with_native_code
port_definition ExceptT.finally.match_3 with_native_code
port_definition ExceptT.finally with_native_code

port_proof instMonadAttachExcept._proof_1
port_definition instMonadAttachExcept with_native_code
port_definition instMonadAttachExceptTOfMonad.match_3 with_native_code
port_definition instMonadAttachExceptTOfMonad.match_1 with_native_code
port_definition instMonadAttachExceptTOfMonad with_native_code

attribute [instance] Omega.Except.instMonad
attribute [instance] Omega.ExceptT.instMonadLiftExcept
attribute [instance] Omega.ExceptT.instMonadLift
attribute [instance] Omega.ExceptT.instMonadFunctor
attribute [instance] Omega.ExceptT.instMonad
attribute [instance] Omega.instMonadExceptOfExceptT
attribute [instance] Omega.instMonadExceptOfExceptTOfMonad
attribute [instance] Omega.instInhabitedExceptTOfMonad
attribute [instance] Omega.instMonadExceptOfExcept
attribute [instance] Omega.instMonadControlExceptTOfMonad
attribute [instance] Omega.Id.finally
attribute [instance] Omega.ExceptT.finally
attribute [instance] Omega.instMonadAttachExcept
attribute [instance] Omega.instMonadAttachExceptTOfMonad
