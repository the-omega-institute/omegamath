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

/- Open in the strict source at the original type:
  instMonadLiftTOfMonadLift_instMonadLiftTOfPure
  liftM_map
  liftM_seq
  liftM_seqLeft
  monadLift_map
  monadLift_seq
  monadLift_seqLeft -/
