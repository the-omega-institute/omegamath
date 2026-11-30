/-
Copyright (c) 2019 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura and Sebastian Ullrich

Additional goodies for writing macros
-/
module
prelude
public import OmegaInit.Data.Array.Basic
public import OmegaInit.MetaTypes
import all OmegaInit.Prelude
import all OmegaInit.Data.Nat.Bitwise.Basic
import OmegaInit.Data.Char.Basic
import OmegaInit.Data.String.Bootstrap

public section

namespace Omega

inductive Lean.Meta.ApplyNewGoals where
  | nonDependentFirst
  | nonDependentOnly
  | «all»

end Omega

port_definition Lean.idEndEscape with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.isIdEndEscape with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.idBeginEscape with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.isLetterLike with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.isIdFirst with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.isNumericSubscript with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.isSubScriptAlnum with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.isIdRest with_native_code keeping_private_names with_pinned_visibility
port_private_declaration Lean.isAlphaAscii keeping_private_names
port_definition Lean.isIdFirstAscii with_native_code keeping_private_names with_pinned_visibility
port_private_declaration Lean.isAlphanumAscii keeping_private_names
port_definition Lean.isIdRestAscii with_native_code keeping_private_names with_pinned_visibility
port_private_declaration Lean.Name.isInaccessibleUserName._sparseCasesOn_1 keeping_private_names
port_private_declaration Lean.Name.isInaccessibleUserName.match_1 keeping_private_names
port_definition Lean.Name.isInaccessibleUserName._f with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Name.isInaccessibleUserName keeping_private_names with_pinned_visibility
port_structural_code Lean.Name.isInaccessibleUserName on_arg 1 keeping_private_names
port_private_declaration Lean.Name.getRoot._sparseCasesOn_1 keeping_private_names
port_private_declaration Lean.Name.getRoot.match_1 keeping_private_names
port_definition Lean.Name.getRoot._f with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Name.getRoot keeping_private_names with_pinned_visibility
port_structural_code Lean.Name.getRoot on_arg 1 keeping_private_names

/- Open constructor proposition equalities at their pinned types.
Lean.Meta.ApplyConfig.mk.injEq, Lean.Meta.Omega.OmegaConfig.mk.injEq,
Lean.Meta.Rewrite.Config.mk.injEq.
The strict .inj declarations have the pinned types. Both implications of each listed equality are
checked by hasStrictConstructorIff. -/
