/-
Copyright (c) 2021 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Ullrich, Leonardo de Moura, Mario Carneiro
-/
module
prelude
public import OmegaInit.Control.Lawful.Basic
public import OmegaInit.Control.Option
public import OmegaInit.Data.Option.Basic
import all OmegaInit.Control.State
import all OmegaInit.Control.Option
import all OmegaInit.Control.Except
public import OmegaInit.Control.Reader
public import OmegaInit.Control.State
public import OmegaInit.Ext

port_proof ReaderT.run_mk by_reflexivity
port_proof Option.elim.eq_1 by_reflexivity
port_proof Option.elim.eq_2 by_reflexivity
port_proof Option.map.eq_1 by_reflexivity
port_proof Option.map.eq_2 by_reflexivity

port_alternative_proof instLawfulMonadExcept from OmegaChecks.InitPort.Alternatives.Monad
port_proof instLawfulApplicativeExcept by_constructive_casts
port_alternative_proof instLawfulMonadOption from OmegaChecks.InitPort.Alternatives.Monad
port_proof instLawfulApplicativeOption by_constructive_casts
port_proof instLawfulFunctorExcept by_constructive_casts
port_proof instLawfulFunctorOption by_constructive_casts
port_proof monadMap_refl by_constructive_casts
port_definition EStateM.run_bind.match_1 with_native_code
port_proof EStateM.run_adaptExcept by_constructive_casts
port_proof EStateM.run_bind by_constructive_casts
port_proof EStateM.run_get by_constructive_casts
port_proof EStateM.run_modify by_constructive_casts
port_proof EStateM.run_modifyGet by_constructive_casts
port_proof EStateM.run_pure by_constructive_casts
port_proof EStateM.run_set by_constructive_casts
port_proof EStateM.run_throw by_constructive_casts
port_proof ExceptT.bind_pure_comp by_constructive_casts
port_proof ExceptT.bind_throw by_constructive_casts
port_proof ExceptT.ext by_constructive_casts
port_proof ExceptT.ext_iff by_constructive_casts
port_proof ExceptT.lift_pure by_constructive_casts
port_proof ExceptT.map_throw by_constructive_casts
port_proof ExceptT.run_adapt by_constructive_casts
port_definition ExceptT.run_bind.match_1 with_native_code
port_proof ExceptT.run_bind by_constructive_casts
port_proof ExceptT.run_lift by_constructive_casts
port_proof ExceptT.run_liftM by_constructive_casts
port_proof ExceptT.run_liftWith by_constructive_casts
port_proof ExceptT.run_mk by_constructive_casts
port_proof ExceptT.run_monadMap by_constructive_casts
port_proof ExceptT.run_tryCatch by_constructive_casts
port_proof ExceptT.run_orElse by_constructive_casts
port_proof ExceptT.run_pure by_constructive_casts
port_proof ExceptT.run_restoreM by_constructive_casts
port_proof ExceptT.run_throw by_constructive_casts
port_proof ExceptT.seq_eq by_constructive_casts
port_proof ExceptT.stM_eq by_constructive_casts
port_proof OptionT.bind_pure_comp by_constructive_casts
port_proof OptionT.bind_throw by_constructive_casts
port_proof OptionT.ext by_constructive_casts
port_proof OptionT.ext_iff by_constructive_casts
port_proof OptionT.lift_pure by_constructive_casts
port_proof OptionT.map_failure by_constructive_casts
port_proof OptionT.run_bind by_reflexivity
port_proof OptionT.run_failure by_constructive_casts
port_proof OptionT.run_lift by_constructive_casts
port_proof OptionT.run_liftWith by_constructive_casts
port_proof OptionT.run_mk by_constructive_casts
port_proof OptionT.run_monadMap by_constructive_casts
port_proof OptionT.run_orElse by_reflexivity
port_proof OptionT.run_pure by_constructive_casts
port_proof OptionT.run_restoreM by_constructive_casts
port_proof OptionT.run_seqRight by_reflexivity
port_proof OptionT.run_throw by_constructive_casts
port_proof OptionT.seq_eq by_constructive_casts
port_proof ReaderT.run_bind by_constructive_casts
port_proof ReaderT.run_controlAt by_constructive_casts
port_proof ReaderT.run_control by_constructive_casts
port_proof ReaderT.run_liftWith by_constructive_casts
port_proof ReaderT.run_map by_constructive_casts
port_proof ReaderT.run_mapConst by_constructive_casts
port_proof ReaderT.run_monadLift by_constructive_casts
port_proof ReaderT.run_monadMap by_constructive_casts
port_proof ReaderT.run_pure by_constructive_casts
port_proof ReaderT.run_read by_constructive_casts
port_proof ReaderT.run_restoreM by_constructive_casts
port_proof ReaderT.run_seq by_constructive_casts
port_proof ReaderT.run_seqLeft by_constructive_casts
port_proof ReaderT.run_seqRight by_constructive_casts
port_proof StateT.run'_eq by_constructive_casts
port_proof StateT.run_bind by_constructive_casts
port_proof StateT.run_get by_constructive_casts
port_proof StateT.run_lift by_constructive_casts
port_alternative_proof StateT.run_liftWith from OmegaChecks.InitPort.Alternatives.Monad
port_proof StateT.run_map by_constructive_casts
port_proof StateT.run_mk by_constructive_casts
port_proof StateT.run_modify by_constructive_casts
port_proof StateT.run_modifyGet by_constructive_casts
port_proof StateT.run_monadLift by_constructive_casts
port_proof StateT.run_monadMap by_constructive_casts
port_proof StateT.run_pure by_constructive_casts
port_proof StateT.run_seqLeft by_constructive_casts
port_proof StateT.run_seqRight by_constructive_casts
port_alternative_proof StateT.run_restoreM from OmegaChecks.InitPort.Alternatives.Monad
port_proof StateT.run_set by_constructive_casts
port_proof controlAt.eq_1 by_reflexivity
port_proof EStateM.adaptExcept.eq_1 by_reflexivity
port_proof EStateM.bind.eq_1 by_reflexivity
port_proof EStateM.map.eq_1 by_reflexivity
port_proof EStateM.run.eq_1 by_reflexivity exposing_proof
port_proof ExceptT.bind.eq_1 by_reflexivity
port_proof ExceptT.bindCont.eq_1 by_reflexivity
port_proof ExceptT.bindCont.eq_2 by_reflexivity
port_proof ExceptT.lift.eq_1 by_reflexivity
port_proof ExceptT.map.eq_1 by_reflexivity exposing_proof
port_proof ExceptT.mk.eq_1 by_reflexivity exposing_proof
port_proof ExceptT.pure.eq_1 by_reflexivity
port_proof ExceptT.run.eq_1 by_reflexivity
port_proof ExceptT.tryCatch.eq_1 by_reflexivity
port_proof MonadExcept.orElse.eq_1 by_reflexivity
port_proof Option.elimM.eq_1 by_reflexivity
port_proof OptionT.bind.eq_1 by_reflexivity
port_proof OptionT.fail.eq_1 by_reflexivity
port_proof OptionT.lift.eq_1 by_reflexivity
port_proof OptionT.mk.eq_1 by_reflexivity
port_proof OptionT.pure.eq_1 by_reflexivity
port_proof OptionT.run.eq_1 by_reflexivity
port_proof ReaderT.run.eq_1 by_reflexivity exposing_proof

attribute [instance] Omega.instLawfulMonadExcept
attribute [instance] Omega.instLawfulApplicativeExcept
attribute [instance] Omega.instLawfulFunctorExcept
attribute [instance] Omega.instLawfulMonadOption
attribute [instance] Omega.instLawfulApplicativeOption
attribute [instance] Omega.instLawfulFunctorOption

/- The inventory checks the following implications from the original types or their operands.
  ReaderT.ext — funextFromReaderExt
  ReaderT.ext_iff — funextFromReaderExtIff
  ReaderT.instLawfulApplicative — TransformerLaws.fromReaderTApplicative
  ReaderT.instLawfulFunctor — TransformerLaws.fromReaderTFunctor
  ReaderT.instLawfulMonad — TransformerLaws.fromReaderTMonad
  StateT.ext — funextFromStateExt
  StateT.ext_iff — funextFromStateExtIff
  StateT.instLawfulMonad — TransformerLaws.fromStateTMonad
  StateT.run_seq — TransformerLaws.MapAfterBind.funextFromStateRunSeq
  StateT.seqLeft_eq — TransformerLaws.fromStateSeqLeft
  StateT.seqRight_eq — TransformerLaws.fromStateSeqRight
TransformerControl.exceptIff and exceptControl reduce both exception controls to
ExceptRoundTrip. optionIff and optionControl reduce the option controls to
OptionRoundTrip. stateIff and stateControl reduce the state controls to
StateRoundTrip. The three run_bind_lift laws follow from bind_map_left. For
exceptions and options these lift laws also imply the control round trips.
For state, stateRestoreIff identifies the remaining restoration under bind.

TransformerLaws.stateRefIff reduces instLawfulMonadStateRefT' in both directions
to equality of pointwise equal functions ST.Ref ω σ → A for ω, σ, A : Type.

Open in the strict source at the original type:
  instLawfulMonadStateRefT'
  EStateM.instLawfulMonad
  ExceptT.instLawfulMonad
  ExceptT.run_bind_lift
  ExceptT.run_control
  ExceptT.run_controlAt
  ExceptT.run_map
  ExceptT.seqLeft_eq
  ExceptT.seqRight_eq
  OptionT.instLawfulMonad
  OptionT.run_bind_lift
  OptionT.run_control
  OptionT.run_controlAt
  OptionT.run_map
  OptionT.run_seq
  OptionT.run_seqLeft
  OptionT.seqLeft_eq
  OptionT.seqRight_eq
  StateT.run_bind_lift
  StateT.run_control
  StateT.run_controlAt -/
