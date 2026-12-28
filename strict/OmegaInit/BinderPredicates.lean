/-
Copyright (c) 2021 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Ebner
-/
module

prelude
public meta import OmegaInit.Notation
public meta import OmegaInit.Prelude
public import OmegaInit.Tactics
public import OmegaInit.Core
import OmegaInit.Meta.Defs

port_definition Lean.«binderPred<_» with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.«binderPred>_» with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.«binderPred∈_» with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.«binderPred∉_» with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.«binderPred≠_» with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.«binderPred≤_» with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.«binderPred≥_» with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.«binderPred⊂_» with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.«binderPred⊃_» with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.«binderPred⊆_» with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.«binderPred⊇_» with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.«termSatisfies_binder_pred%__» with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.«term∀__,_» with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.«term∃__,_» with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.binderPred.quot with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.Parser.Category.binderPred with_meta_code keeping_private_names with_pinned_visibility


port_binder_predicates
