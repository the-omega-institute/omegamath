/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Range.Polymorphic.UpwardEnumerable
public import OmegaInit.SizeOf

port_native_records Std.Rcc
port_native_records Std.Rco
port_native_records Std.Rci
port_native_records Std.Roc
port_native_records Std.Roo
port_native_records Std.Roi
port_native_records Std.Ric
port_native_records Std.Rio
port_native_records Std.Rii

port_definition Std.Rcc.noConfusionType
port_definition Std.Rcc.noConfusion
port_definition Std.Rcc.mk.noConfusion
port_definition Std.Rcc.ctorIdx with_native_code
port_proof Std.Rcc.mk.inj
port_definition Std.Rcc.instMembershipOfLE with_native_code

port_definition Std.Rco.noConfusionType
port_definition Std.Rco.noConfusion
port_definition Std.Rco.mk.noConfusion
port_definition Std.Rco.ctorIdx with_native_code
port_proof Std.Rco.mk.inj
port_definition Std.Rco.instMembershipOfLEOfLT with_native_code

port_definition Std.Rci.noConfusionType
port_definition Std.Rci.noConfusion
port_definition Std.Rci.mk.noConfusion
port_definition Std.Rci.ctorIdx with_native_code
port_proof Std.Rci.mk.inj
port_definition Std.Rci.instMembershipOfLE with_native_code

port_definition Std.Roc.noConfusionType
port_definition Std.Roc.noConfusion
port_definition Std.Roc.mk.noConfusion
port_definition Std.Roc.ctorIdx with_native_code
port_proof Std.Roc.mk.inj
port_definition Std.Roc.instMembershipOfLEOfLT with_native_code

port_definition Std.Roo.noConfusionType
port_definition Std.Roo.noConfusion
port_definition Std.Roo.mk.noConfusion
port_definition Std.Roo.ctorIdx with_native_code
port_proof Std.Roo.mk.inj
port_definition Std.Roo.instMembershipOfLT with_native_code

port_definition Std.Roi.noConfusionType
port_definition Std.Roi.noConfusion
port_definition Std.Roi.mk.noConfusion
port_definition Std.Roi.ctorIdx with_native_code
port_proof Std.Roi.mk.inj
port_definition Std.Roi.instMembershipOfLT with_native_code

port_definition Std.Ric.noConfusionType
port_definition Std.Ric.noConfusion
port_definition Std.Ric.mk.noConfusion
port_definition Std.Ric.ctorIdx with_native_code
port_proof Std.Ric.mk.inj
port_definition Std.Ric.instMembershipOfLE with_native_code

port_definition Std.Rio.noConfusionType
port_definition Std.Rio.noConfusion
port_definition Std.Rio.mk.noConfusion
port_definition Std.Rio.ctorIdx with_native_code
port_proof Std.Rio.mk.inj
port_definition Std.Rio.instMembershipOfLT with_native_code

port_definition Std.Rii.noConfusionType
port_definition Std.Rii.noConfusion
port_definition Std.Rii.ctorIdx with_native_code
port_definition Std.Rii.instMembership with_native_code

port_native_records Std.Rcc.HasRcoIntersection
port_prop_record Std.Rcc.LawfulRcoIntersection
port_definition Std.Rcc.HasRcoIntersection.noConfusionType
port_definition Std.Rcc.HasRcoIntersection.noConfusion
port_definition Std.Rcc.HasRcoIntersection.mk.noConfusion
port_definition Std.Rcc.HasRcoIntersection.ctorIdx with_native_code

port_native_records Std.Rco.HasRcoIntersection
port_prop_record Std.Rco.LawfulRcoIntersection
port_definition Std.Rco.HasRcoIntersection.noConfusionType
port_definition Std.Rco.HasRcoIntersection.noConfusion
port_definition Std.Rco.HasRcoIntersection.mk.noConfusion
port_definition Std.Rco.HasRcoIntersection.ctorIdx with_native_code

port_native_records Std.Rci.HasRcoIntersection
port_prop_record Std.Rci.LawfulRcoIntersection
port_definition Std.Rci.HasRcoIntersection.noConfusionType
port_definition Std.Rci.HasRcoIntersection.noConfusion
port_definition Std.Rci.HasRcoIntersection.mk.noConfusion
port_definition Std.Rci.HasRcoIntersection.ctorIdx with_native_code

port_native_records Std.Roc.HasRcoIntersection
port_prop_record Std.Roc.LawfulRcoIntersection
port_definition Std.Roc.HasRcoIntersection.noConfusionType
port_definition Std.Roc.HasRcoIntersection.noConfusion
port_definition Std.Roc.HasRcoIntersection.mk.noConfusion
port_definition Std.Roc.HasRcoIntersection.ctorIdx with_native_code

port_native_records Std.Roo.HasRcoIntersection
port_prop_record Std.Roo.LawfulRcoIntersection
port_definition Std.Roo.HasRcoIntersection.noConfusionType
port_definition Std.Roo.HasRcoIntersection.noConfusion
port_definition Std.Roo.HasRcoIntersection.mk.noConfusion
port_definition Std.Roo.HasRcoIntersection.ctorIdx with_native_code

port_native_records Std.Roi.HasRcoIntersection
port_prop_record Std.Roi.LawfulRcoIntersection
port_definition Std.Roi.HasRcoIntersection.noConfusionType
port_definition Std.Roi.HasRcoIntersection.noConfusion
port_definition Std.Roi.HasRcoIntersection.mk.noConfusion
port_definition Std.Roi.HasRcoIntersection.ctorIdx with_native_code

port_native_records Std.Ric.HasRcoIntersection
port_prop_record Std.Ric.LawfulRcoIntersection
port_definition Std.Ric.HasRcoIntersection.noConfusionType
port_definition Std.Ric.HasRcoIntersection.noConfusion
port_definition Std.Ric.HasRcoIntersection.mk.noConfusion
port_definition Std.Ric.HasRcoIntersection.ctorIdx with_native_code

port_native_records Std.Rio.HasRcoIntersection
port_prop_record Std.Rio.LawfulRcoIntersection
port_definition Std.Rio.HasRcoIntersection.noConfusionType
port_definition Std.Rio.HasRcoIntersection.noConfusion
port_definition Std.Rio.HasRcoIntersection.mk.noConfusion
port_definition Std.Rio.HasRcoIntersection.ctorIdx with_native_code

port_definition Std.Rcc._sizeOf_1
port_definition Std.Rcc._sizeOf_inst
port_proof Std.Rcc.mk.sizeOf_spec by_reflexivity
port_definition Std.instDecidableEqRcc.decEq with_native_code
port_definition Std.instDecidableEqRcc with_native_code
port_proof Std.Rcc.instDecidableMemOfDecidableLE._proof_1
port_definition Std.Rcc.instDecidableMemOfDecidableLE with_native_code

port_definition Std.Rco._sizeOf_1
port_definition Std.Rco._sizeOf_inst
port_proof Std.Rco.mk.sizeOf_spec by_reflexivity
port_definition Std.instDecidableEqRco.decEq with_native_code
port_definition Std.instDecidableEqRco with_native_code
port_proof Std.Rco.instDecidableMemOfDecidableLEOfDecidableLT._proof_1
port_definition Std.Rco.instDecidableMemOfDecidableLEOfDecidableLT with_native_code

port_definition Std.Rci._sizeOf_1
port_definition Std.Rci._sizeOf_inst
port_proof Std.Rci.mk.sizeOf_spec by_reflexivity
port_definition Std.instDecidableEqRci.decEq with_native_code
port_definition Std.instDecidableEqRci with_native_code
port_definition Std.Rci.instDecidableMemOfDecidableLE with_native_code

port_definition Std.Roc._sizeOf_1
port_definition Std.Roc._sizeOf_inst
port_proof Std.Roc.mk.sizeOf_spec by_reflexivity
port_definition Std.instDecidableEqRoc.decEq with_native_code
port_definition Std.instDecidableEqRoc with_native_code
port_proof Std.Roc.instDecidableMemOfDecidableLEOfDecidableLT._proof_1
port_definition Std.Roc.instDecidableMemOfDecidableLEOfDecidableLT with_native_code

port_definition Std.Roo._sizeOf_1
port_definition Std.Roo._sizeOf_inst
port_proof Std.Roo.mk.sizeOf_spec by_reflexivity
port_definition Std.instDecidableEqRoo.decEq with_native_code
port_definition Std.instDecidableEqRoo with_native_code
port_proof Std.Roo.instDecidableMemOfDecidableLT._proof_1
port_definition Std.Roo.instDecidableMemOfDecidableLT with_native_code

port_definition Std.Roi._sizeOf_1
port_definition Std.Roi._sizeOf_inst
port_proof Std.Roi.mk.sizeOf_spec by_reflexivity
port_definition Std.instDecidableEqRoi.decEq with_native_code
port_definition Std.instDecidableEqRoi with_native_code
port_definition Std.Roi.instDecidableMemOfDecidableLT with_native_code

port_definition Std.Ric._sizeOf_1
port_definition Std.Ric._sizeOf_inst
port_proof Std.Ric.mk.sizeOf_spec by_reflexivity
port_definition Std.instDecidableEqRic.decEq with_native_code
port_definition Std.instDecidableEqRic with_native_code
port_definition Std.Ric.instDecidableMemOfDecidableLE with_native_code

port_definition Std.Rio._sizeOf_1
port_definition Std.Rio._sizeOf_inst
port_proof Std.Rio.mk.sizeOf_spec by_reflexivity
port_definition Std.instDecidableEqRio.decEq with_native_code
port_definition Std.instDecidableEqRio with_native_code
port_definition Std.Rio.instDecidableMemOfDecidableLT with_native_code

port_definition Std.Rii._sizeOf_1
port_definition Std.Rii._sizeOf_inst
port_proof Std.Rii.mk.sizeOf_spec by_reflexivity
port_definition Std.instDecidableEqRii.decEq with_native_code
port_definition Std.instDecidableEqRii with_native_code
port_definition Std.Rii.instDecidableMem with_native_code

-- Preserve the instance search order of Init.Data.Range.Polymorphic.PRange.
attribute [instance] Omega.Std.Rcc._sizeOf_inst
attribute [instance] Omega.Std.instDecidableEqRcc
attribute [instance] Omega.Std.Rco._sizeOf_inst
attribute [instance] Omega.Std.instDecidableEqRco
attribute [instance] Omega.Std.Rci._sizeOf_inst
attribute [instance] Omega.Std.instDecidableEqRci
attribute [instance] Omega.Std.Roc._sizeOf_inst
attribute [instance] Omega.Std.instDecidableEqRoc
attribute [instance] Omega.Std.Roo._sizeOf_inst
attribute [instance] Omega.Std.instDecidableEqRoo
attribute [instance] Omega.Std.Roi._sizeOf_inst
attribute [instance] Omega.Std.instDecidableEqRoi
attribute [instance] Omega.Std.Ric._sizeOf_inst
attribute [instance] Omega.Std.instDecidableEqRic
attribute [instance] Omega.Std.Rio._sizeOf_inst
attribute [instance] Omega.Std.instDecidableEqRio
attribute [instance] Omega.Std.Rii._sizeOf_inst
attribute [instance] Omega.Std.instDecidableEqRii
attribute [instance] Omega.Std.Rcc.instMembershipOfLE
attribute [instance] Omega.Std.Rcc.instDecidableMemOfDecidableLE
attribute [instance] Omega.Std.Rco.instMembershipOfLEOfLT
attribute [instance] Omega.Std.Rco.instDecidableMemOfDecidableLEOfDecidableLT
attribute [instance] Omega.Std.Rci.instMembershipOfLE
attribute [instance] Omega.Std.Rci.instDecidableMemOfDecidableLE
attribute [instance] Omega.Std.Roc.instMembershipOfLEOfLT
attribute [instance] Omega.Std.Roc.instDecidableMemOfDecidableLEOfDecidableLT
attribute [instance] Omega.Std.Roo.instMembershipOfLT
attribute [instance] Omega.Std.Roo.instDecidableMemOfDecidableLT
attribute [instance] Omega.Std.Roi.instMembershipOfLT
attribute [instance] Omega.Std.Roi.instDecidableMemOfDecidableLT
attribute [instance] Omega.Std.Ric.instMembershipOfLE
attribute [instance] Omega.Std.Ric.instDecidableMemOfDecidableLE
attribute [instance] Omega.Std.Rio.instMembershipOfLT
attribute [instance] Omega.Std.Rio.instDecidableMemOfDecidableLT
attribute [instance] Omega.Std.Rii.instMembership
attribute [instance] Omega.Std.Rii.instDecidableMem

port_prop_record Std.Rxc.IsAlwaysFinite

port_prop_record Std.Rxo.IsAlwaysFinite

port_prop_record Std.Rxi.IsAlwaysFinite

port_definition Std.«term*...*» with_meta_code keeping_private_names with_pinned_visibility

port_definition Std.«term*...<_» with_meta_code keeping_private_names with_pinned_visibility

port_definition Std.«term*...=_» with_meta_code keeping_private_names with_pinned_visibility

port_definition Std.«term*..._» with_meta_code keeping_private_names with_pinned_visibility

port_definition Std.«term_...*» with_meta_code keeping_private_names with_pinned_visibility

port_definition Std.«term_...<_» with_meta_code keeping_private_names with_pinned_visibility

port_definition Std.«term_...=_» with_meta_code keeping_private_names with_pinned_visibility

port_definition Std.«term_..._» with_meta_code keeping_private_names with_pinned_visibility

port_definition Std.«term_<...*» with_meta_code keeping_private_names with_pinned_visibility

port_definition Std.«term_<...<_» with_meta_code keeping_private_names with_pinned_visibility

port_definition Std.«term_<...=_» with_meta_code keeping_private_names with_pinned_visibility

port_definition Std.«term_<..._» with_meta_code keeping_private_names with_pinned_visibility

port_polymorphic_range_syntax

/- The original proposition equalities Std.Rcc.mk.injEq, Std.Rco.mk.injEq,
Std.Rci.mk.injEq, Std.Roc.mk.injEq, Std.Roo.mk.injEq, Std.Roi.mk.injEq,
Std.Ric.mk.injEq and Std.Rio.mk.injEq remain open. The corresponding mk.inj
declarations above recover the field equalities from equality of the records.
The pinned injEq statements additionally identify the two propositions by
equality. The pinned proofs use propositional extensionality. -/
