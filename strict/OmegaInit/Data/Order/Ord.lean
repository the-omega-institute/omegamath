/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Ord.Basic

port_native_records Std.ReflCmp, Std.OrientedCmp, Std.LawfulEqCmp
port_definition Std.OrientedOrd
port_definition Std.LawfulEqOrd
port_proof Std.ReflCmp.cmp_eq_of_eq
port_proof Std.LawfulEqCmp.compare_eq_iff_eq
port_proof Std.LawfulEqOrd.compare_eq_iff_eq
port_proof Std.OrientedCmp.isGE_eq_isLE

port_native_records Std.TransCmp, Std.LawfulBEqCmp
attribute [instance] Omega.Std.TransCmp.toOrientedCmp Omega.Std.LawfulEqCmp.toReflCmp
port_definition Std.TransOrd
port_definition Std.LawfulBEqOrd
port_proof Std.TransOrd.isLE_trans
port_proof Std.LawfulEqOrd.eq_of_compare
port_proof Std.LawfulBEqOrd.compare_eq_iff_beq
