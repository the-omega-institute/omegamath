/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Range.Polymorphic.PRange

port_native_records Std.Rxc.HasSize
port_native_records Std.Rxo.HasSize
port_native_records Std.Rxi.HasSize

port_prop_record Std.Rxc.LawfulHasSize
port_prop_record Std.Rxo.LawfulHasSize
port_prop_record Std.Rxi.LawfulHasSize

port_alternative_proof Std.Rxc.size_eq_zero_iff_not_le from OmegaChecks.InitPort.Alternatives.Collect.Range by_constructive_rules
port_alternative_proof Std.Rxo.size_eq_zero_iff_not_le from OmegaChecks.InitPort.Alternatives.Collect.Range by_constructive_rules

/- Std.Rxc.size_pos_iff_le and Std.Rxo.size_pos_iff_lt each imply excluded middle.
OmegaChecks.InitBoundaries.RangeSize.emOfClosed and emOfOpen instantiate their abstract
comparison laws with a proposition and obtain its decision from the natural size. -/

port_proof Std.Rco.mem_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.Rcc.mem_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.Rci.mem_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.Roo.mem_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.Roc.mem_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.Roi.mem_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.Ric.mem_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.Rio.mem_iff by_constructive_rules keeping_private_names with_pinned_visibility
