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

/- The three remaining statements reduce to Std.Internal.LawfulMonadLiftFunction.lift_seq.
At the pinned types, MonadLift.mapOfSeq specializes its function action to a pure
function to obtain Std.Internal.LawfulMonadLiftFunction.lift_map. Applying both
equations to the pinned seqLeft_eq gives Std.Internal.LawfulMonadLiftFunction.lift_seqLeft
in MonadLift.seqLeftOfSeq. The remaining lift_seq compares continuations under the
target bind. MonadLift.seqOfBindCongr supplies it when that bind respects pointwise
equality. The original quantifiers range over all lawful target monads. -/
