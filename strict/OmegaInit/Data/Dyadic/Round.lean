/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

prelude
public import OmegaInit.Data.Dyadic.Basic
import OmegaInit.Data.Dyadic.Instances
import OmegaInit.Grind.Ordered.Rat
import OmegaInit.Grind.Ordered.Field
import OmegaInit.ByCases
import OmegaInit.Data.Int.Bitwise.Lemmas
import OmegaInit.Data.Int.DivMod.Lemmas
import OmegaInit.Data.Int.Pow
import OmegaInit.Data.Option.Lemmas
import OmegaInit.Omega

port_alternative_proof Dyadic.roundDown_le from OmegaChecks.InitPort.Alternatives.Rational by_constructive_rules keeping_private_names
port_alternative_proof Dyadic.le_roundUp from OmegaChecks.InitPort.Alternatives.Rational by_constructive_rules keeping_private_names
port_private_declaration Dyadic.precision_roundDown._proof_1_4 by_constructive_rules keeping_private_names
port_private_declaration Dyadic.precision_roundDown.match_1_1 by_constructive_rules keeping_private_names
port_private_declaration Rat.toDyadic.match_1.splitter by_constructive_rules keeping_private_names
port_proof Dyadic.precision_roundDown by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Dyadic.precision_roundUp by_constructive_rules keeping_private_names with_pinned_visibility
