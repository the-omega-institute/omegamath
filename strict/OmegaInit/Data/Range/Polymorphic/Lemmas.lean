/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module

prelude
import all OmegaInit.Data.Range.Polymorphic.Basic
import all OmegaInit.Data.Option.Lemmas
import OmegaInit.PropLemmas
public import OmegaInit.Data.Range.Polymorphic.Iterators

port_proof Std.PRange.UpwardEnumerable.exists_of_succ_le by_constructive_casts
port_proof Std.PRange.UpwardEnumerable.exists_of_succ_lt by_constructive_casts

port_proof Std.Ric.mem_of_mem_rcc
port_proof Std.Ric.mem_of_mem_roc
port_proof Std.Rio.mem_of_mem_rco
port_proof Std.Rio.mem_of_mem_roo

/- The following traversal laws are open at their pinned types. For each list and
array pair, RangeCongruence proves that the forward law implies the reverse law.
It also proves the converse for Rcc, Rco, Rci, Roc, Roo, Ric, Rio and Rii. Roc
recovers decidable strict comparison from decidable weak comparison. Rii uses
the strict relation of the enumeration itself. For Roi, splitting on the first
successor reduces each forward law to the corresponding Rci law. There is
no comparison premise on this reduction. The Roi reverse law implies the
forward law on every element type with
decidable equality: membership in the finite successor list decides strict
comparison. A uniform decision for all finite upward enumerations would
supply decidable equality for every type, by testing the endpoints of a
two-point chain at each label. The unrestricted converse remains open.

For all nine forIn'_congr laws, specializing the complete signature to one
universe is equivalent to function extensionality for endomorphisms on every
type in that universe. The specialization at max 1 u v entails dependent
function extensionality at arbitrary u and v. The strict kernel checks both
directions using two successive outputs of the finite range instance.

The original proof of each open law reaches the dependency shown here.
Std.Rcc.forIn'_congr    _private.Init.Data.Range.Polymorphic.Lemmas.0.Std.Rcc.forIn'_congr._simp_1_1
Std.Rcc.forIn'_eq_forIn'_toArray    Array.forIn'_congr
Std.Rcc.forIn'_eq_forIn'_toList    Std.Rxc.Iterator.instLawfulIteratorLoop
Std.Rcc.forIn'_eq_if    Std.Rcc.forIn'_eq_ite
Std.Rcc.forIn'_eq_ite    bind_congr
Std.Rcc.forIn'_toArray_eq_forIn'    eq_self
Std.Rcc.forIn'_toList_eq_forIn'    Std.Rcc.forIn'_eq_forIn'_toList
Std.Rci.forIn'_congr    _private.Init.Data.Range.Polymorphic.Lemmas.0.Std.Rci.forIn'_congr._simp_1_1
Std.Rci.forIn'_eq_forIn'_toArray    Std.Iter.forIn'_eq_forIn'_toArray
Std.Rci.forIn'_eq_forIn'_toList    List.forIn'_congr
Std.Rci.forIn'_eq_match    bind_congr
Std.Rci.forIn'_toArray_eq_forIn'    Std.Rci.forIn'_eq_forIn'_toArray
Std.Rci.forIn'_toList_eq_forIn'    eq_self
Std.Rco.forIn'_congr    _private.Init.Data.Range.Polymorphic.Lemmas.0.Std.Rco.forIn'_congr._simp_1_1
Std.Rco.forIn'_eq_forIn'_toArray    Std.Iter.forIn'_eq_forIn'_toArray
Std.Rco.forIn'_eq_forIn'_toList    List.forIn'_congr
Std.Rco.forIn'_eq_if    Std.Rco.forIn'_eq_ite
Std.Rco.forIn'_eq_ite    bind_congr
Std.Rco.forIn'_toArray_eq_forIn'    eq_self
Std.Rco.forIn'_toList_eq_forIn'    Std.Rco.forIn'_eq_forIn'_toList
Std.Ric.forIn'_congr    _private.Init.Data.Range.Polymorphic.Lemmas.0.Std.Ric.forIn'_congr._simp_1_1
Std.Ric.forIn'_eq_forIn'_toArray    Std.Iter.forIn'_eq_forIn'_toArray
Std.Ric.forIn'_eq_forIn'_toList    Std.Rxc.Iterator.instLawfulIteratorLoop
Std.Ric.forIn'_eq_if_roc    Std.Ric.forIn'_eq_ite_roc
Std.Ric.forIn'_eq_ite_roc    Std.Rcc.forIn'_eq_ite
Std.Ric.forIn'_toArray_eq_forIn'    Std.Ric.forIn'_eq_forIn'_toArray
Std.Ric.forIn'_toList_eq_forIn'    Std.Ric.forIn'_eq_forIn'_toList
Std.Rii.forIn'_congr    _private.Init.Data.Range.Polymorphic.Lemmas.0.Std.Rii.forIn'_congr._simp_1_1
Std.Rii.forIn'_eq_forIn'_toArray    Std.Iter.forIn'_eq_forIn'_toArray
Std.Rii.forIn'_eq_forIn'_toList    _private.Init.Data.Range.Polymorphic.Lemmas.0.Std.Rii.Internal.forIn'_eq_forIn'_iter
Std.Rii.forIn'_eq_match_roi    bind_congr
Std.Rii.forIn'_toArray_eq_forIn'    Std.Rii.forIn'_eq_forIn'_toArray
Std.Rii.forIn'_toList_eq_forIn'    Std.Rii.forIn'_eq_forIn'_toList
Std.Rio.forIn'_congr    _private.Init.Data.Range.Polymorphic.Lemmas.0.Std.Rio.forIn'_congr._simp_1_1
Std.Rio.forIn'_eq_forIn'_toArray    Std.Iter.forIn'_eq_forIn'_toArray
Std.Rio.forIn'_eq_forIn'_toList    List.forIn'_congr
Std.Rio.forIn'_eq_if_roo    Std.Rio.forIn'_eq_ite_roo
Std.Rio.forIn'_eq_ite_roo    Std.Rio.forIn'_eq_forIn'_toList
Std.Rio.forIn'_toArray_eq_forIn'    eq_self
Std.Rio.forIn'_toList_eq_forIn'    Std.Rio.forIn'_eq_forIn'_toList
Std.Roc.forIn'_congr    _private.Init.Data.Range.Polymorphic.Lemmas.0.Std.Roc.forIn'_congr._simp_1_1
Std.Roc.forIn'_eq_forIn'_toArray    Std.Iter.forIn'_eq_forIn'_toArray
Std.Roc.forIn'_eq_forIn'_toList    Std.Rxc.Iterator.instLawfulIteratorLoop
Std.Roc.forIn'_eq_match    bind_congr
Std.Roc.forIn'_toArray_eq_forIn'    Std.Roc.forIn'_eq_forIn'_toArray
Std.Roc.forIn'_toList_eq_forIn'    Std.Roc.forIn'_eq_forIn'_toList
Std.Roi.forIn'_congr    _private.Init.Data.Range.Polymorphic.Lemmas.0.Std.Roi.forIn'_congr._simp_1_1
Std.Roi.forIn'_eq_forIn'_toArray    Std.Iter.forIn'_eq_forIn'_toArray
Std.Roi.forIn'_eq_forIn'_toList    List.forIn'_congr
Std.Roi.forIn'_eq_match    _private.Init.Data.Range.Polymorphic.Lemmas.0.Std.Roi.Internal.forIn'_eq_forIn'_iter
Std.Roi.forIn'_toArray_eq_forIn'    Std.Roi.forIn'_eq_forIn'_toArray
Std.Roi.forIn'_toList_eq_forIn'    eq_self
Std.Roo.forIn'_congr    _private.Init.Data.Range.Polymorphic.Lemmas.0.Std.Roo.forIn'_congr._simp_1_1
Std.Roo.forIn'_eq_forIn'_toArray    Std.Iter.forIn'_eq_forIn'_toArray
Std.Roo.forIn'_eq_forIn'_toList    List.forIn'_congr
Std.Roo.forIn'_eq_match    bind_congr
Std.Roo.forIn'_toArray_eq_forIn'    Std.Roo.forIn'_eq_forIn'_toArray
Std.Roo.forIn'_toList_eq_forIn'    eq_self
-/

port_proof Std.PRange.UpwardEnumerable.least.congr_simp by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Std.Rcc.forIn'_eq_ite.match_1 with_native_code keeping_private_names with_pinned_visibility
port_proof Std.Rcc.mem_succ_succ_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.Rcc.size.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.Rcc.succ_mem_succ_succ_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.Rci.mem_succ_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.Rci.size.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Std.Rxc.Iterator.toList_eq_match.match_1 with_native_code keeping_private_names with_pinned_visibility
port_alternative_proof Std.Rci.size_eq_match_rci from OmegaChecks.InitPort.Alternatives.Range.ListSize by_constructive_rules keeping_private_names
port_proof Std.Rci.succ_mem_succ_succ_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.Rco.mem_succ_succ_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.Rco.size.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.Rco.succ_mem_succ_succ_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.Ric.mem_iff_mem_rcc by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.Ric.size.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.Ric.succ_mem_succ_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.Rii.mem_iff_mem_rci by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.Rii.size.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.Rio.mem_iff_mem_rco by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.Rio.mem_succ_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.Rio.size.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.Rio.succ_mem_succ_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Std.Roc.forIn'_eq_match.match_1 with_native_code keeping_private_names with_pinned_visibility
port_proof Std.Roc.mem_of_mem_of_le by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.Roc.mem_succ_succ_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.Roc.size.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.Roc.succ_mem_succ_succ_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.Roi.mem_of_mem_of_le by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.Roi.mem_succ_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.Roi.size.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.Roi.succ_mem_succ_succ_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.Roo.mem_of_mem_of_le by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.Roo.mem_succ_succ_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.Roo.size.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.Roo.succ_mem_succ_succ_iff by_constructive_rules keeping_private_names with_pinned_visibility


port_proof Std.Rcc.isEmpty_iff_forall_not_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Std.Rcc.size_eq_ite_rcc from OmegaChecks.InitPort.Alternatives.Range.ListSize by_constructive_rules keeping_private_names
port_proof Std.Rcc.size_eq_if_rcc by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Std.Roc.size.match_1.splitter by_constructive_rules keeping_private_names
port_proof Std.Roc.size_eq_match_rcc by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Std.Rcc.size_eq_ite_roc from OmegaChecks.InitPort.Alternatives.Range.ListSize by_constructive_rules keeping_private_names
port_proof Std.Rcc.size_eq_if_roc by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Std.Rci.isEmpty_iff_forall_not_mem from OmegaChecks.InitPort.Alternatives.Range.ListLookup by_constructive_rules keeping_private_names
port_proof Std.Roi.size_eq_match_rci by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Std.Rci.size_eq_size_roi from OmegaChecks.InitPort.Alternatives.Range.ListSize by_constructive_rules keeping_private_names
port_proof Std.Rco.isEmpty_iff_forall_not_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Std.Rco.size_eq_ite_rcc from OmegaChecks.InitPort.Alternatives.Range.ListSize by_constructive_rules keeping_private_names
port_proof Std.Rco.size_eq_if_rcc by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.Roo.size_eq_match_rcc by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Std.Rco.size_eq_ite_roo from OmegaChecks.InitPort.Alternatives.Range.ListSize by_constructive_rules keeping_private_names
port_proof Std.Rco.size_eq_if_roo by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Std.Ric.isEmpty_iff_forall_not_mem from OmegaChecks.InitPort.Alternatives.Range.ListLookup by_constructive_rules keeping_private_names
port_private_declaration Std.Ric.mem_succ_iff.match_1_1 by_constructive_rules keeping_private_names
port_proof Std.Ric.mem_succ_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.Ric.size_eq_match_rcc by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Std.Ric.size_eq_match_roc from OmegaChecks.InitPort.Alternatives.Range.ListSize by_constructive_rules keeping_private_names
port_proof Std.Rii.isEmpty_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Std.Rii.isEmpty_iff_forall_not_mem from OmegaChecks.InitPort.Alternatives.Range.ListLookup by_constructive_rules keeping_private_names
port_proof Std.Rii.size_eq_match_rci by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Std.Rii.size_eq_match_roi from OmegaChecks.InitPort.Alternatives.Range.ListSize by_constructive_rules keeping_private_names
port_proof Std.Rio.isEmpty_iff_forall_not_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.Rio.size_eq_match_rcc by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Std.Rio.size_eq_match_roc from OmegaChecks.InitPort.Alternatives.Range.ListSize by_constructive_rules keeping_private_names
port_alternative_proof Std.Roc.size_eq_match_roc from OmegaChecks.InitPort.Alternatives.Range.ListSize by_constructive_rules keeping_private_names
port_proof Std.Roi.isEmpty_iff_forall_not_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Std.Roi.size_eq_match_roi from OmegaChecks.InitPort.Alternatives.Range.ListSize by_constructive_rules keeping_private_names
port_proof Std.Roo.isEmpty_iff_forall_not_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Std.Roo.size_eq_match_roc from OmegaChecks.InitPort.Alternatives.Range.ListSize by_constructive_rules keeping_private_names

port_direct_simp_rules

port_defeq_tags
