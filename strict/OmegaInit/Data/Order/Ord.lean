/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Ord.Array
public import OmegaInit.Data.Array.Basic
import OmegaInit.Data.Array.DecidableEq
import OmegaInit.Data.List.Lemmas
import OmegaInit.Data.Bool

port_native_records Std.ReflCmp, Std.OrientedCmp, Std.LawfulEqCmp
port_definition Std.OrientedOrd
port_definition Std.LawfulEqOrd
port_proof Std.ReflCmp.cmp_eq_of_eq
port_proof Std.LawfulEqCmp.compare_eq_iff_eq
port_proof Std.LawfulEqOrd.compare_eq_iff_eq
port_proof Std.OrientedCmp.isGE_eq_isLE

port_native_records Std.TransCmp, Std.LawfulBEqCmp
port_proof Std.instReflCmpOfOrientedCmp by_constructive_casts
attribute [instance] Omega.Std.instReflCmpOfOrientedCmp
attribute [instance] Omega.Std.TransCmp.toOrientedCmp Omega.Std.LawfulEqCmp.toReflCmp
port_proof Std.instLawfulBEqCmpOfLawfulEqCmpOfLawfulBEq by_constructive_rules keeping_private_names with_pinned_visibility
attribute [instance] Omega.Std.instLawfulBEqCmpOfLawfulEqCmpOfLawfulBEq
port_definition Std.TransOrd
port_definition Std.LawfulBEqOrd
port_proof Std.TransOrd.isLE_trans
port_proof Std.LawfulEqOrd.eq_of_compare
port_proof Std.LawfulBEqOrd.compare_eq_iff_beq

port_definition Std.ReflOrd

port_alternative_proof Std.OrientedCmp.not_isLE_of_lt from OmegaChecks.InitPort.Alternatives.Compare
port_alternative_proof Std.OrientedCmp.not_lt_of_isLE from OmegaChecks.InitPort.Alternatives.Compare
port_proof Std.OrientedCmp.eq_comm by_constructive_casts
port_proof Std.OrientedCmp.eq_symm by_constructive_casts
port_proof Std.OrientedCmp.gt_iff_lt by_constructive_casts
port_proof Std.OrientedCmp.lt_of_gt by_constructive_casts
port_proof Std.TransCmp.lt_trans by_constructive_casts
port_alternative_proof Std.OrientedCmp.lt_of_not_isLE from OmegaChecks.InitPort.Alternatives.Compare
port_proof Std.TransCmp.lt_of_lt_of_eq by_constructive_casts
port_proof Std.TransCmp.lt_of_lt_of_isLE by_constructive_casts
port_proof Std.TransCmp.lt_of_eq_of_lt by_constructive_casts
port_proof Std.TransCmp.lt_of_isLE_of_lt by_constructive_casts

port_proof List.instReflCmpCompareLex by_constructive_casts
attribute [instance] Omega.List.instReflCmpCompareLex
port_alternative_proof List.instLawfulEqCmpCompareLex from OmegaChecks.InitPort.Alternatives.Compare
attribute [instance] Omega.List.instLawfulEqCmpCompareLex
port_alternative_proof List.instLawfulBEqCmpCompareLex from OmegaChecks.InitPort.Alternatives.Compare
attribute [instance] Omega.List.instLawfulBEqCmpCompareLex
port_proof List.instOrientedCmpCompareLex by_constructive_casts
attribute [instance] Omega.List.instOrientedCmpCompareLex
port_proof List.instTransCmpCompareLex by_constructive_casts
attribute [instance] Omega.List.instTransCmpCompareLex
port_proof Array.instReflCmpCompareLex by_constructive_casts
attribute [instance] Omega.Array.instReflCmpCompareLex
port_proof Array.instLawfulEqCmpCompareLex by_constructive_casts
attribute [instance] Omega.Array.instLawfulEqCmpCompareLex
port_alternative_proof Array.instLawfulBEqCmpCompareLex from OmegaChecks.InitPort.Alternatives.Compare
attribute [instance] Omega.Array.instLawfulBEqCmpCompareLex
port_proof Array.instOrientedCmpCompareLex by_constructive_casts
attribute [instance] Omega.Array.instOrientedCmpCompareLex
port_proof Array.instTransCmpCompareLex by_constructive_casts
attribute [instance] Omega.Array.instTransCmpCompareLex

port_alternative_proof Std.TransOrd.compareOfLessAndEq_of_lt_trans_of_lt_iff from OmegaChecks.InitPort.Alternatives.Compare
port_alternative_proof Std.TransOrd.compareOfLessAndEq_of_antisymm_of_trans_of_total_of_not_le from OmegaChecks.InitPort.Alternatives.Compare
