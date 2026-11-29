/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module

prelude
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
