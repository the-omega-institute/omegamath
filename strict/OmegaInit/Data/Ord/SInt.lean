/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus Himmel, Paul Reichert, Robin Arnez
-/
module

prelude
public import OmegaInit.Data.Order.Ord
public import OmegaInit.Data.Order.ClassesExtra
public import OmegaInit.Data.SInt.Basic
import OmegaInit.Data.SInt.Lemmas
import OmegaInit.Data.Order.Lemmas

port_definition Int32.instOrd with_native_code keeping_private_names with_pinned_visibility
port_proof Int32.instTransOrd by_constructive_rules with_pinned_visibility
port_proof Int32.instLawfulEqOrd by_constructive_rules with_pinned_visibility
port_definition ISize.instOrd with_native_code keeping_private_names with_pinned_visibility
port_proof ISize.instLawfulOrderOrd by_constructive_rules with_pinned_visibility
port_definition Int64.instOrd with_native_code keeping_private_names with_pinned_visibility
port_proof Int64.instTransOrd by_constructive_rules with_pinned_visibility
port_proof Int64.instLawfulEqOrd by_constructive_rules with_pinned_visibility
port_definition Int8.instOrd with_native_code keeping_private_names with_pinned_visibility
port_proof ISize.instTransOrd by_constructive_rules with_pinned_visibility
port_proof ISize.instLawfulEqOrd by_constructive_rules with_pinned_visibility
port_proof Int8.instTransOrd by_constructive_rules with_pinned_visibility
port_proof Int64.instLawfulOrderOrd by_constructive_rules with_pinned_visibility
port_proof Int8.instLawfulOrderOrd by_constructive_rules with_pinned_visibility
port_proof Int32.instLawfulOrderOrd by_constructive_rules with_pinned_visibility
port_definition Int16.instOrd with_native_code keeping_private_names with_pinned_visibility
port_proof Int16.instTransOrd by_constructive_rules with_pinned_visibility
port_proof Int16.instLawfulEqOrd by_constructive_rules with_pinned_visibility
port_proof Int8.instLawfulEqOrd by_constructive_rules with_pinned_visibility
port_proof Int16.instLawfulOrderOrd by_constructive_rules with_pinned_visibility
attribute [instance] Omega.Int8.instOrd
attribute [instance] Omega.Int8.instTransOrd
attribute [instance] Omega.Int8.instLawfulEqOrd
attribute [instance] Omega.Int8.instLawfulOrderOrd
attribute [instance] Omega.Int16.instOrd
attribute [instance] Omega.Int16.instTransOrd
attribute [instance] Omega.Int16.instLawfulEqOrd
attribute [instance] Omega.Int16.instLawfulOrderOrd
attribute [instance] Omega.Int32.instOrd
attribute [instance] Omega.Int32.instTransOrd
attribute [instance] Omega.Int32.instLawfulEqOrd
attribute [instance] Omega.Int32.instLawfulOrderOrd
attribute [instance] Omega.Int64.instOrd
attribute [instance] Omega.Int64.instTransOrd
attribute [instance] Omega.Int64.instLawfulEqOrd
attribute [instance] Omega.Int64.instLawfulOrderOrd
attribute [instance] Omega.ISize.instOrd
attribute [instance] Omega.ISize.instTransOrd
attribute [instance] Omega.ISize.instLawfulEqOrd
attribute [instance] Omega.ISize.instLawfulOrderOrd
