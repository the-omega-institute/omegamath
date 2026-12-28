/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus Himmel, Paul Reichert, Robin Arnez
-/
module
prelude
public import OmegaInit.Data.Order.Ord
public import OmegaInit.Data.Vector.Basic
import OmegaInit.Data.Vector.Lemmas

port_definition Vector.compareLex with_native_code with_pinned_visibility
port_definition Vector.instOrd with_native_code with_pinned_visibility
attribute [instance] Omega.Vector.instOrd
port_proof Vector.compareLex_eq_compareLex_toArray by_reflexivity
port_proof Vector.compareLex_eq_compareLex_toList
port_proof Vector.compare_eq_compare_toArray by_reflexivity
port_proof Vector.compare_eq_compare_toList by_constructive_casts
port_proof Vector.instReflCmpCompareLex by_constructive_casts
attribute [instance] Omega.Vector.instReflCmpCompareLex
port_proof Vector.instLawfulEqCmpCompareLex by_constructive_casts
attribute [instance] Omega.Vector.instLawfulEqCmpCompareLex
port_proof Vector.instLawfulBEqCmpCompareLex by_constructive_casts
attribute [instance] Omega.Vector.instLawfulBEqCmpCompareLex
port_proof Vector.instOrientedCmpCompareLex by_constructive_casts
attribute [instance] Omega.Vector.instOrientedCmpCompareLex
port_proof Vector.instTransCmpCompareLex by_constructive_casts
attribute [instance] Omega.Vector.instTransCmpCompareLex
port_private_declaration Vector.instReflOrd._proof_1
port_proof Vector.instReflOrd by_constructive_casts
attribute [instance] Omega.Vector.instReflOrd
port_private_declaration Vector.instLawfulEqOrd._proof_1
port_proof Vector.instLawfulEqOrd by_constructive_casts
attribute [instance] Omega.Vector.instLawfulEqOrd
port_private_declaration Vector.instLawfulBEqOrd._proof_1
port_proof Vector.instLawfulBEqOrd by_constructive_casts
attribute [instance] Omega.Vector.instLawfulBEqOrd
port_private_declaration Vector.instOrientedOrd._proof_1
port_proof Vector.instOrientedOrd by_constructive_casts
attribute [instance] Omega.Vector.instOrientedOrd
port_private_declaration Vector.instTransOrd._proof_1
port_proof Vector.instTransOrd by_constructive_casts
attribute [instance] Omega.Vector.instTransOrd

/- The pinned private Vector.instLawfulBEqCmpCompareLex._simp_1 forms a proposition equality
using propext. The instance above uses its constructive equivalence directly. -/
