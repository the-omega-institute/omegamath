/-
Copyright (c) 2025 Lean FRO, LLC All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module
prelude
import OmegaInit.ByCases
import OmegaInit.Data.Int.DivMod.Bootstrap
import OmegaInit.Data.Int.DivMod.Lemmas
import OmegaInit.Data.Int.Lemmas
import OmegaInit.Data.Int.Pow
import OmegaInit.RCases

/-!
# Lemmas about divisibility of powers
-/

port_private_declaration Int.dvd_pow by_constructive_rules keeping_private_names
port_private_declaration Int.ediv_pow keeping_private_names from OmegaChecks.InitPort.Alternatives.Integer.Division
port_private_declaration Int.fdiv_pow by_constructive_rules keeping_private_names
port_private_declaration Int.tdiv_pow by_constructive_rules keeping_private_names

/- The private simp helper Int.ediv_pow._simp_1_1 asks for the proposition
equality (n ^ m = 0) = False under n ≠ 0. Int.pow_ne_zero proves its
negation form. The equality remains open. -/
