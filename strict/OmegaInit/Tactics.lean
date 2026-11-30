/-
Copyright (c) 2022 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Mario Carneiro
-/
module
prelude
public import OmegaInit.Prelude
public meta import OmegaInit.Notation
public meta import OmegaInit.Prelude

port_definition autoParam

/- Omega.autoParam accepts Omega.Lean.Syntax. Lean recognizes the root autoParam and
Lean.Syntax names when it runs an omitted binder's tactic. -/
port_frontend_syntax

port_definition Lean.Parser.Tactic.elimTarget with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.Parser.Tactic.rwRule with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.Parser.Tactic.rwRuleSeq with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.Parser.Tactic.posConfigItem with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.Parser.Tactic.valConfigItem with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.Parser.Tactic.negConfigItem with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.Parser.Tactic.configItem with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.Parser.Tactic.optConfig with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.Parser.Tactic.locationType with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.Parser.Tactic.locationHyp with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.Parser.Tactic.locationWildcard with_meta_code keeping_private_names with_pinned_visibility
port_definition Lean.Parser.Tactic.location with_meta_code keeping_private_names with_pinned_visibility
