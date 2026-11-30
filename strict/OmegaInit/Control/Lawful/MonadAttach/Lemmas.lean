/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Classical
public import OmegaInit.Control.Lawful.Basic
public import OmegaInit.Control.Lawful.MonadLift.Basic

port_proof LawfulMonadAttach.eq_of_canReturn_pure by_constructive_casts
port_alternative_proof LawfulMonadAttach.canReturn_map_imp' from OmegaChecks.InitPort.Alternatives.Monad
port_proof MonadAttach.attach_bind_eq_pbind by_constructive_casts

/- The inventory checks the following implications from the original types or their operands.
  LawfulMonadAttach.canReturn_bind_imp' — TransformerLaws.ReturnImage.bindRule
  LawfulMonadAttach.canReturn_liftM_imp' — TransformerLaws.ReturnImage.liftRule
  WeaklyLawfulMonadAttach.bind_attach_of_nonempty — AttachDecision.decideFromBranch
  Classical.ofNonempty.congr_simp — choiceFromOfNonempty
Open in the strict source at the original type:
  WeaklyLawfulMonadAttach.attach_bind_val
  WeaklyLawfulMonadAttach.pbind_eq_bind
  WeaklyLawfulMonadAttach.pbind_eq_bind' -/

/- ReturnImage.canReturnUnit proves LawfulMonadAttach.canReturn_liftM_imp' for computations
returning PUnit. ReturnImage.canReturnOfPureFunction handles each output type on which the
two pure functions agree under the lift. The original law quantifies over all output types. -/
