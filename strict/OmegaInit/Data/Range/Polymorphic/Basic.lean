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
