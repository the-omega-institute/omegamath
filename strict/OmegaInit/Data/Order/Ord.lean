/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Ord.Basic

port_native_records Std.ReflCmp, Std.OrientedCmp, Std.LawfulEqCmp
attribute [instance] Omega.Std.LawfulEqCmp.toReflCmp
port_definition Std.OrientedOrd
port_definition Std.LawfulEqOrd
port_proof Std.ReflCmp.cmp_eq_of_eq
port_proof Std.LawfulEqCmp.compare_eq_iff_eq
port_proof Std.LawfulEqOrd.compare_eq_iff_eq
port_proof Std.OrientedCmp.isGE_eq_isLE
