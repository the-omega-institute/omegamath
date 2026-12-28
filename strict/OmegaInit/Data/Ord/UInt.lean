/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus Himmel, Paul Reichert, Robin Arnez
-/
module

prelude
public import OmegaInit.Data.Order.Ord
public import OmegaInit.Data.Order.ClassesExtra
public import OmegaInit.Data.UInt.Basic
import OmegaInit.Data.UInt.Lemmas
import OmegaInit.Data.Order.Lemmas

port_definition UInt64.instOrd with_native_code keeping_private_names with_pinned_visibility
port_definition UInt8.instOrd with_native_code keeping_private_names with_pinned_visibility
port_definition USize.instOrd with_native_code keeping_private_names with_pinned_visibility
port_proof USize.instTransOrd by_constructive_rules with_pinned_visibility
port_proof USize.instLawfulEqOrd by_constructive_rules with_pinned_visibility
port_proof UInt8.instTransOrd by_constructive_rules with_pinned_visibility
port_proof UInt8.instLawfulEqOrd by_constructive_rules with_pinned_visibility
port_definition UInt16.instOrd with_native_code keeping_private_names with_pinned_visibility
port_proof UInt16.instTransOrd by_constructive_rules with_pinned_visibility
port_proof USize.instLawfulOrderOrd by_constructive_rules with_pinned_visibility
port_proof UInt64.instTransOrd by_constructive_rules with_pinned_visibility
port_proof UInt64.instLawfulEqOrd by_constructive_rules with_pinned_visibility
port_proof UInt16.instLawfulEqOrd by_constructive_rules with_pinned_visibility
port_proof UInt64.instLawfulOrderOrd by_constructive_rules with_pinned_visibility
port_proof UInt16.instLawfulOrderOrd by_constructive_rules with_pinned_visibility
port_proof UInt8.instLawfulOrderOrd by_constructive_rules with_pinned_visibility
port_definition UInt32.instOrd with_native_code keeping_private_names with_pinned_visibility
port_proof UInt32.instTransOrd by_constructive_rules with_pinned_visibility
port_proof UInt32.instLawfulEqOrd by_constructive_rules with_pinned_visibility
port_proof UInt32.instLawfulOrderOrd by_constructive_rules with_pinned_visibility
attribute [instance] Omega.UInt8.instOrd
attribute [instance] Omega.UInt8.instTransOrd
attribute [instance] Omega.UInt8.instLawfulEqOrd
attribute [instance] Omega.UInt8.instLawfulOrderOrd
attribute [instance] Omega.UInt16.instOrd
attribute [instance] Omega.UInt16.instTransOrd
attribute [instance] Omega.UInt16.instLawfulEqOrd
attribute [instance] Omega.UInt16.instLawfulOrderOrd
attribute [instance] Omega.UInt32.instOrd
attribute [instance] Omega.UInt32.instTransOrd
attribute [instance] Omega.UInt32.instLawfulEqOrd
attribute [instance] Omega.UInt32.instLawfulOrderOrd
attribute [instance] Omega.UInt64.instOrd
attribute [instance] Omega.UInt64.instTransOrd
attribute [instance] Omega.UInt64.instLawfulEqOrd
attribute [instance] Omega.UInt64.instLawfulOrderOrd
attribute [instance] Omega.USize.instOrd
attribute [instance] Omega.USize.instTransOrd
attribute [instance] Omega.USize.instLawfulEqOrd
attribute [instance] Omega.USize.instLawfulOrderOrd
