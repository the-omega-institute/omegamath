/-
Copyright (c) 2025 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module
prelude
public import OmegaInit.Control.Lawful.Basic
public import OmegaInit.Control.Lawful.MonadLift.Basic

port_proof liftM_bind by_constructive_casts
port_proof liftM_pure by_constructive_casts
port_alternative_proof monadLift_seqRight from OmegaChecks.InitPort.Alternatives.Monad
port_proof liftM_seqRight by_constructive_casts

/- instMonadLiftTOfMonadLift_instMonadLiftTOfPure compares the entire polymorphic pure
operations of two monads. At equal output universes its exact type is equivalent to
PureLift.OperationExtensionality by PureLift.iffLift. The realization of this equality
in the strict kernel remains open.

ReturnImage.mapConstant proves liftM_map and monadLift_map for every constant map.
ReturnImage.mapOfPureFunction handles every map into a type where the lift preserves
the pure function as a function. The unrestricted original types remain open.
  liftM_map
  liftM_seq
  liftM_seqLeft
  monadLift_map
  monadLift_seq
  monadLift_seqLeft -/
