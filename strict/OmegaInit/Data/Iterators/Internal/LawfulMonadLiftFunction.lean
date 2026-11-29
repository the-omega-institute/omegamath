/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Control.Lawful.MonadLift

port_native_records Std.Internal.LawfulMonadLiftBindFunction, Std.Internal.LawfulMonadLiftFunction
port_alternative_proof Std.Internal.instLawfulMonadLiftFunctionId from OmegaChecks.InitPort.Alternatives.Monad
port_proof Std.Internal.instLawfulMonadLiftFunctionMonadLiftOfLawfulMonadLiftT
port_alternative_proof Std.Internal.LawfulMonadLiftFunction.lift_seqRight from OmegaChecks.InitPort.Alternatives.Monad
port_definition Std.Internal.idToMonad with_native_code
port_alternative_proof Std.Internal.LawfulMonadLiftFunction.idToMonad from OmegaChecks.InitPort.Alternatives.Monad
port_proof Std.Internal.instLawfulMonadLiftOfLawfulMonadLiftFunction
port_alternative_proof Std.Internal.instLawfulMonadLiftFunctionOfLawfulMonadLiftBindFunctionBindOfLawfulMonad from OmegaChecks.InitPort.Alternatives.Monad
port_alternative_proof Std.Internal.LawfulMonadLiftBindFunction.id from OmegaChecks.InitPort.Alternatives.Monad
port_alternative_proof Std.Internal.instLawfulMonadLiftBindFunctionBindMonadLiftOfLawfulMonadLiftTOfLawfulMonad from OmegaChecks.InitPort.Alternatives.Monad
port_proof Std.Internal.instLawfulMonadLiftBindFunctionIdRunOfLawfulMonad using Omega.Std.Internal.LawfulMonadLiftBindFunction.id
port_alternative_proof Std.Internal.instLawfulMonadLiftBindFunctionFlipForallBindOfLawfulMonad from OmegaChecks.InitPort.Alternatives.Monad

attribute [instance] Omega.Std.Internal.instLawfulMonadLiftFunctionId
  Omega.Std.Internal.instLawfulMonadLiftFunctionMonadLiftOfLawfulMonadLiftT
  Omega.Std.Internal.instLawfulMonadLiftOfLawfulMonadLiftFunction
  Omega.Std.Internal.instLawfulMonadLiftFunctionOfLawfulMonadLiftBindFunctionBindOfLawfulMonad
  Omega.Std.Internal.instLawfulMonadLiftBindFunctionBindMonadLiftOfLawfulMonadLiftTOfLawfulMonad
  Omega.Std.Internal.instLawfulMonadLiftBindFunctionIdRunOfLawfulMonad
  Omega.Std.Internal.instLawfulMonadLiftBindFunctionFlipForallBindOfLawfulMonad

/- Std.Internal.LawfulMonadLiftFunction.lift_map remains open. Rewriting map
as bind and pure gives continuations equal at each input by lift_pure.
MonadLift.mapOfBindCongr proves the equation when bind accepts pointwise
equality. The original type quantifies over arbitrary lawful target monads.
Std.Internal.LawfulMonadLiftFunction.lift_seq remains open at the corresponding
bind of a function-valued action, where the pointwise equation is lift_map.
Std.Internal.LawfulMonadLiftFunction.lift_seqLeft remains open at the map and
sequential application in the pinned seqLeft_eq law. MonadLift.seqOfBindCongr
and MonadLift.seqLeftOfBindCongr prove these laws under the same condition. -/
