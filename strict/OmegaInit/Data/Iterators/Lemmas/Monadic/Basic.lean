/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Iterators.Basic
import all OmegaInit.Data.Iterators.Basic

port_definition Std.IterM.inductSteps with_native_code with_pinned_visibility
port_definition Std.IterM.inductSkips with_native_code with_pinned_visibility

port_private_finite_proof Std.IterM.inductSkips._proof_1
port_private_finite_proof Std.IterM.inductSkips._proof_2
port_private_finite_proof Std.IterM.inductSteps._proof_1
port_private_finite_proof Std.IterM.inductSteps._proof_2
port_private_finite_proof Std.IterM.inductSteps._proof_3
port_private_declaration Std.IterM.inductSkips.eq_def by_constructive_rules keeping_private_names
port_private_declaration Std.IterM.inductSteps.eq_def by_constructive_rules keeping_private_names

/- The pinned inductSteps._unsafe_rec and inductSkips._unsafe_rec constants
are partial compiler workers. Native execution here uses the checked
well-founded fixpoint of the finite or productive iterator. Exporting the pinned
specialize attributes requires ModuleSurface correspondence for Lean.Compiler.specializeAttr. -/
