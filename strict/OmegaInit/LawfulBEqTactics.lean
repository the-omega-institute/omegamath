/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joachim Breitner
-/
module
prelude
public import OmegaInit.Core
import OmegaInit.Data.Bool

port_alternative_proof DerivingHelpers.and_true_curry from OmegaChecks.InitPort.Alternatives.GeneratedProofs
port_proof DerivingHelpers.deriving_lawful_beq_helper_nd by_constructive_rules
