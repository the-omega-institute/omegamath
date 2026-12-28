/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
import OmegaInit.Control.Lawful.MonadAttach.Lemmas
public import OmegaInit.Control.Lawful.Basic
public import OmegaInit.Control.State
public import OmegaInit.Control.Reader
public import OmegaInit.Control.EState
public import OmegaInit.Ext

port_proof instWeaklyLawfulMonadAttachExcept by_constructive_casts
port_alternative_proof instLawfulMonadAttachExcept from OmegaChecks.InitPort.Alternatives.Monad
port_alternative_proof instWeaklyLawfulMonadAttachOfLawfulMonad from OmegaChecks.InitPort.Alternatives.Monad
port_proof StateT.eq_1 by_reflexivity
port_proof EStateM.map.eq_1 by_reflexivity
port_proof EStateM.run.eq_1 by_reflexivity
port_proof ExceptT.map.eq_1 by_reflexivity
port_proof ExceptT.mk.eq_1 by_reflexivity
port_proof ReaderT.run.eq_1 by_reflexivity
port_proof StateT.map.eq_1 by_reflexivity
port_proof StateT.run.eq_1 by_reflexivity

attribute [instance] Omega.instWeaklyLawfulMonadAttachExcept
attribute [instance] Omega.instLawfulMonadAttachExcept
attribute [instance] Omega.instWeaklyLawfulMonadAttachOfLawfulMonad

/- The inventory checks the following implications from the original types or their operands.
  instLawfulMonadAttachReaderTOfLawfulMonad — TransformerLaws.fromReaderTAttach
  instLawfulMonadAttachStateTOfLawfulMonad — TransformerLaws.fromStateTAttach
  instWeaklyLawfulMonadAttachReaderTOfLawfulMonad — TransformerLaws.fromReaderTWeakAttach
  instWeaklyLawfulMonadAttachStateTOfLawfulMonad — TransformerLaws.fromStateTWeakAttach
Open in the strict source at the original type:
  ExceptTAttachment.weakOfCongruent and strongOfCongruent construct
  instWeaklyLawfulMonadAttachExceptTOfLawfulMonad and instLawfulMonadAttachExceptTOfLawfulMonad
  when the base bind respects pointwise equal continuations. Both full laws
  hold for ExceptT over Option and over a second Except at any exception type.

  For instLawfulMonadAttachEStateM and instWeaklyLawfulMonadAttachEStateM,
  EStateAttachment.projectAt recovers the original result and final state at each
  input. The whole-function equation computes for known-success and known-error
  runners. EStateAttachment.returnValue identifies the original subtype return at
  the same input and output states, so the two instance signatures are equivalent
  (strongIffWeak). The whole-function equation for a general runner remains open.

  instWeaklyLawfulMonadAttachStateRefT'OfLawfulMonad and instLawfulMonadAttachStateRefT'OfLawfulMonad
  are each equivalent to function extensionality on ST.Ref inputs with an arbitrary
  result type in Type. TransformerLaws.weakRefAttachIff and strongRefAttachIff
  construct the instances under precisely this principle. -/
