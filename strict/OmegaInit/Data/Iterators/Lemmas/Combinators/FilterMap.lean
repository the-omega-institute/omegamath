/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
import OmegaInit.Data.Iterators.Lemmas.Basic
import all OmegaInit.Data.Iterators.Lemmas.Consumers.Collect
import OmegaInit.Data.List.Lemmas
public import OmegaInit.Data.Iterators.Combinators.FilterMap
public import OmegaInit.Data.Iterators.Consumers.Collect
public import OmegaInit.Data.Iterators.Consumers.Loop
public import OmegaInit.Data.List.Control
import all OmegaInit.Data.Nat.Bitwise.Basic

port_definition Std.Iter.foldM_filterMapWithPostcondition._sparseCasesOn_1 with_native_code with_pinned_visibility
port_definition Std.Iter.foldM_filterMapWithPostcondition.match_1 with_native_code
port_definition Std.Iter.forIn_filterMapWithPostcondition.match_1 with_native_code
port_definition Std.Iter.step_filterM.match_1 with_native_code
port_definition Std.Iter.step_filterMap.match_1 with_native_code
port_definition Std.Iter.step_filterMapM.match_1 with_native_code
port_definition Std.Iter.step_filterMapWithPostcondition.match_1 with_native_code
port_definition Std.Iter.step_filterMapWithPostcondition.match_3 with_native_code
port_definition Std.Iter.step_filterWithPostcondition.match_1 with_native_code
port_definition Std.Iter.val_step_filterMap.match_1 with_native_code
port_definition Std.Iter.val_step_filterMap.match_3 with_native_code

port_proof Std.Iter.filterM_eq_toIter_filterM_toIterM by_reflexivity
port_proof Std.Iter.filterMapM_eq_toIter_filterMapM_toIterM by_reflexivity
port_proof Std.Iter.filterMapWithPostcondition_eq_toIter_filterMapWithPostcondition_toIterM by_reflexivity
port_proof Std.Iter.filterMap_eq_toIter_filterMap_toIterM by_reflexivity
port_proof Std.Iter.filterWithPostcondition_eq_toIter_filterMapWithPostcondition_toIterM by_reflexivity
port_proof Std.Iter.filter_eq_toIter_filter_toIterM by_reflexivity
port_proof Std.Iter.mapM_eq_toIter_mapM_toIterM by_reflexivity
port_proof Std.Iter.mapWithPostcondition_eq_toIter_mapWithPostcondition_toIterM by_reflexivity
port_proof Std.Iter.map_eq_toIter_map_toIterM by_reflexivity
port_proof Std.Iter.filter.eq_1 by_reflexivity
port_proof Std.Iter.filterM.eq_1 by_reflexivity
port_proof Std.Iter.filterMap.eq_1 by_reflexivity
port_proof Std.Iter.filterMapM.eq_1 by_reflexivity
port_proof Std.Iter.filterMapWithPostcondition.eq_1 by_reflexivity
port_proof Std.Iter.filterWithPostcondition.eq_1 by_reflexivity
port_proof Std.Iter.map.eq_1 by_reflexivity
port_proof Std.Iter.mapM.eq_1 by_reflexivity
port_proof Std.Iter.mapWithPostcondition.eq_1 by_reflexivity

port_alternative_proof Std.Iter.step_filterMapWithPostcondition from OmegaChecks.InitPort.Alternatives.Collect.Steps
port_alternative_proof Std.Iter.step_filterMapM from OmegaChecks.InitPort.Alternatives.Collect.Steps
port_alternative_proof Std.Iter.step_map from OmegaChecks.InitPort.Alternatives.Collect.Steps
port_alternative_proof Std.Iter.step_filterMap from OmegaChecks.InitPort.Alternatives.Collect.Steps
port_proof Std.Iter.val_step_filterMap by_constructive_casts
port_alternative_proof Std.Iter.step_filter._proof_1 from OmegaChecks.InitPort.Alternatives.Collect.Steps
port_alternative_proof Std.Iter.step_filter._proof_2 from OmegaChecks.InitPort.Alternatives.Collect.Steps
port_alternative_definition Std.Iter.val_step_filter from OmegaChecks.InitPort.Alternatives.Collect.Steps
port_alternative_definition Std.Iter.step_filter from OmegaChecks.InitPort.Alternatives.Collect.Steps

/- The original pure iterator step allows an arbitrary lawful target monad.
The map steps follow from bind_map_left in IteratorStepLift.pureMapOfBindMapLeft
and pureMapMOfBindMapLeft. In the filter steps, mapping the predicate through
the target effect precedes a case split under bind. A zero-axiom proof at
the unrestricted target monad remains open.
Std.Iter.step_filterM
Std.Iter.step_filterWithPostcondition
Std.Iter.step_mapM
Std.Iter.step_mapWithPostcondition
-/

/- The original collection equations use the unrestricted collector. The finite
implementations supplied by the generated library have a different public
type wherever the upstream interface hides the collector body. For mapM and
mapWithPostcondition, FilterMapEquations.allPureIffAllId identifies each list or
array equation with its full monadic statement on an identity-monad source.
Std.Iter.toArray_filterMapWithPostcondition_filterMapWithPostcondition
Std.Iter.toArray_mapM
Std.Iter.toArray_mapWithPostcondition
Std.Iter.toArray_mapWithPostcondition_mapWithPostcondition
Std.Iter.toList_filterMapWithPostcondition_filterMapWithPostcondition
Std.Iter.toList_mapM
Std.Iter.toList_mapWithPostcondition
Std.Iter.toList_mapWithPostcondition_mapWithPostcondition
-/

/- The original consumer equations use the default loop for potentially infinite
FilterMap or Map iterators. Collector.limitedOmniscienceFromFilterMapLoop and
limitedOmniscienceFromMapLoop specialize its finite-input behavior to a decision
for a Boolean stream. An implementation at the original public type remains open.
Std.Iter.allM_eq_allM_mapM_pure
Std.Iter.allM_filter
Std.Iter.allM_filterM
Std.Iter.allM_filterMap
Std.Iter.allM_filterMapM
Std.Iter.allM_map
Std.Iter.allM_mapM
Std.Iter.all_filterM
Std.Iter.all_filterMap
Std.Iter.all_filterMapM
Std.Iter.all_map
Std.Iter.all_mapM
Std.Iter.anyM_eq_anyM_mapM_pure
Std.Iter.anyM_filter
Std.Iter.anyM_filterM
Std.Iter.anyM_filterMap
Std.Iter.anyM_filterMapM
Std.Iter.anyM_map
Std.Iter.anyM_mapM
Std.Iter.any_filterM
Std.Iter.any_filterMap
Std.Iter.any_filterMapM
Std.Iter.any_map
Std.Iter.any_mapM
Std.Iter.count_map
Std.Iter.foldM_filter
Std.Iter.foldM_filterM
Std.Iter.foldM_filterMap
Std.Iter.foldM_filterMapM
Std.Iter.foldM_filterMapWithPostcondition
Std.Iter.foldM_filterWithPostcondition
Std.Iter.foldM_map
Std.Iter.foldM_mapM
Std.Iter.foldM_mapWithPostcondition
Std.Iter.fold_filter
Std.Iter.fold_filterM
Std.Iter.fold_filterMap
Std.Iter.fold_filterMapM
Std.Iter.fold_filterMapWithPostcondition
Std.Iter.fold_filterWithPostcondition
Std.Iter.fold_map
Std.Iter.fold_mapM
Std.Iter.fold_mapWithPostcondition
Std.Iter.forIn_filter
Std.Iter.forIn_filterM
Std.Iter.forIn_filterMap
Std.Iter.forIn_filterMapM
Std.Iter.forIn_filterMapWithPostcondition
Std.Iter.forIn_filterWithPostcondition
Std.Iter.forIn_map
Std.Iter.forIn_mapM
Std.Iter.forIn_mapWithPostcondition
Std.Iter.length_map
-/

port_finite_proof Std.Iter.toList_map from OmegaChecks.InitPort.Alternatives.Collect
