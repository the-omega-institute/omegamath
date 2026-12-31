/-
Copyright (c) 2023 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module
prelude
public import OmegaInit.Core
public import OmegaInit.Prelude
import OmegaInit.PropLemmas

port_proof Lean.Omega.and_not_not_of_not_or
port_proof Lean.Omega.ite_disjunction by_constructive_casts

port_proof Lean.Omega.Decidable.and_or_not_and_not_of_iff by_constructive_rules keeping_private_names with_pinned_visibility

port_proof Lean.Omega.Decidable.not_iff_iff_and_not_or_not_and by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Omega.Decidable.and_not_or_not_and_of_not_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Omega.Decidable.and_not_of_not_imp by_constructive_rules keeping_private_names with_pinned_visibility

port_proof Lean.Omega.Decidable.or_not_not_of_not_and by_constructive_rules keeping_private_names with_pinned_visibility
