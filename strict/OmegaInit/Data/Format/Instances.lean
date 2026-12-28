/-
Copyright (c) 2020 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Leonardo de Moura
-/
module

prelude
import all OmegaInit.Data.Nat.Bitwise.Basic
import all OmegaInit.Data.Nat.Div.Basic
import all OmegaInit.Prelude
import OmegaInit.Data.Format.Basic
import OmegaInit.Data.String.Search
public import OmegaInit.Data.ToString.Basic
import OmegaInit.Data.Iterators.Consumers.Collect

port_private_declaration List.format._sparseCasesOn_1 keeping_private_names
port_private_declaration List.format.match_1 keeping_private_names
port_definition List.format with_native_code keeping_private_names with_pinned_visibility
port_definition instToFormatList with_native_code keeping_private_names with_pinned_visibility
port_definition instToFormatArray with_native_code keeping_private_names with_pinned_visibility
port_definition instToFormatOfToString with_native_code keeping_private_names with_pinned_visibility
port_private_declaration Option.format.match_1 by_constructive_rules keeping_private_names
port_definition Option.format with_native_code keeping_private_names with_pinned_visibility
port_definition instToFormatOption with_native_code keeping_private_names with_pinned_visibility
port_definition instToFormatProd.match_1 with_native_code keeping_private_names with_pinned_visibility
port_definition instToFormatProd with_native_code keeping_private_names with_pinned_visibility
port_definition instToFormatRaw with_native_code keeping_private_names with_pinned_visibility
port_finite_definition String.toFormat
attribute [irreducible] Omega.String.toFormat

attribute [instance 100] Omega.instToFormatOfToString
attribute [instance] Omega.instToFormatList
attribute [instance] Omega.instToFormatArray
attribute [instance] Omega.instToFormatOption
attribute [instance] Omega.instToFormatProd
attribute [instance] Omega.instToFormatRaw
