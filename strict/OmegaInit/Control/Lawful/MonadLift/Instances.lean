/-
Copyright (c) 2025 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Paul Reichert
-/
module
prelude
public import OmegaInit.Control.ExceptCps
public import OmegaInit.Control.StateCps
public import OmegaInit.Control.Lawful.MonadLift.Basic
public import OmegaInit.Control.Option
public import OmegaInit.Control.State
public import OmegaInit.Control.StateRef
import all OmegaInit.Control.StateRef
public import OmegaInit.Control.Reader
import OmegaInit.Control.Lawful.MonadLift.Lemmas
import OmegaInit.Control.Lawful.Instances

port_proof instLawfulMonadLiftT by_constructive_casts
port_proof instLawfulMonadLiftTOfLawfulMonadLift by_constructive_casts
port_proof ExceptT.instLawfulMonadLiftExcept by_constructive_casts
port_proof StateRefT'.instLawfulMonadLift by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Id.instLawfulMonadLiftTOfLawfulMonad by_constructive_casts
port_proof ReaderT.instLawfulMonadLift by_constructive_casts
port_proof Except.bind.eq_1 by_reflexivity
port_proof Except.bind.eq_2 by_reflexivity
port_proof Except.pure.eq_1 by_reflexivity

attribute [instance] Omega.instLawfulMonadLiftTOfLawfulMonadLift
attribute [instance] Omega.instLawfulMonadLiftT
attribute [instance] Omega.ReaderT.instLawfulMonadLift
attribute [instance] Omega.ExceptT.instLawfulMonadLiftExcept
attribute [instance] Omega.StateRefT'.instLawfulMonadLift
attribute [instance] Omega.Id.instLawfulMonadLiftTOfLawfulMonad

/- The inventory checks the following implications from the original types or their operands.
  ExceptCpsT.instLawfulMonadLiftOfLawfulMonad — TransformerLaws.fromExceptCpsLift
  ExceptT.instLawfulMonadLift — TransformerLaws.MapAfterBind.funextFromExceptLift
  ExceptT.lift_bind — TransformerLaws.MapAfterBind.funextFromExceptLiftBind
  StateCpsT.instLawfulMonadLiftOfLawfulMonad — TransformerLaws.fromStateCpsLift
Open in the strict source at the original type:
  OptionT.instLawfulMonadLift
  OptionT.lift_bind
  StateT.instLawfulMonadLift -/
