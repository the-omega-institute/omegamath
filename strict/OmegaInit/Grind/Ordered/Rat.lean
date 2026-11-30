/-
Copyright (c) 2025 Robin Arnez. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robin Arnez
-/
module

prelude
public import OmegaInit.Grind.Ordered.Ring
public import OmegaInit.GrindInstances.Ring.Rat

port_proof Lean.Grind.instIsLinearOrderRat by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.instLawfulOrderLTRat by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.instOrderedAddRat by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.instOrderedRingRat by_constructive_rules keeping_private_names with_pinned_visibility

attribute [instance] Omega.Lean.Grind.instIsLinearOrderRat
attribute [instance] Omega.Lean.Grind.instLawfulOrderLTRat
attribute [instance] Omega.Lean.Grind.instOrderedAddRat
attribute [instance] Omega.Lean.Grind.instOrderedRingRat
