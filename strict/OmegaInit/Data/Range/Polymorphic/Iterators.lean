/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Range.Polymorphic.Basic
public import OmegaInit.Data.Range.Polymorphic.RangeIterator

port_definition Std.Rcc.size with_native_code
port_definition Std.Rco.size with_native_code
port_definition Std.Rci.size with_native_code
port_definition Std.Roc.size.match_1 with_native_code
port_definition Std.Roc.size with_native_code
port_definition Std.Roo.size with_native_code
port_definition Std.Roi.size with_native_code
port_definition Std.Ric.size with_native_code
port_definition Std.Rio.size with_native_code
port_definition Std.Rii.size with_native_code

port_definition Std.Rcc.Internal.iter with_native_code with_pinned_visibility
port_definition Std.Rco.Internal.iter with_native_code with_pinned_visibility
port_definition Std.Rci.Internal.iter with_native_code with_pinned_visibility
port_definition Std.Roc.Internal.iter with_native_code with_pinned_visibility
port_definition Std.Roo.Internal.iter with_native_code with_pinned_visibility
port_definition Std.Roi.Internal.iter with_native_code with_pinned_visibility
port_definition Std.Ric.Internal.iter with_native_code with_pinned_visibility
port_definition Std.Rio.Internal.iter with_native_code with_pinned_visibility
port_definition Std.Rii.Internal.iter with_native_code with_pinned_visibility

attribute [always_inline, inline] Omega.Std.Rcc.Internal.iter Omega.Std.Rco.Internal.iter Omega.Std.Rci.Internal.iter
  Omega.Std.Roc.Internal.iter Omega.Std.Roo.Internal.iter Omega.Std.Roi.Internal.iter
  Omega.Std.Ric.Internal.iter Omega.Std.Rio.Internal.iter Omega.Std.Rii.Internal.iter

port_proof Std.Rcc.Internal.iter.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.Rci.Internal.iter.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.Rco.Internal.iter.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.Ric.Internal.iter.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.Rii.Internal.iter.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.Rio.Internal.iter.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.Roc.Internal.iter.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.Roi.Internal.iter.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.Roo.Internal.iter.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility

port_defeq_tags
