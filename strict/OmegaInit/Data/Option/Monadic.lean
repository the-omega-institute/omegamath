/-
Copyright (c) 2024 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module
prelude
public import OmegaInit.Control.Lawful
public import OmegaInit.Data.Option.Instances
public import OmegaInit.Data.Option.Lemmas

port_proof Option.bindM.eq_1 by_reflexivity
port_proof Option.bindM.eq_2 by_reflexivity
port_proof Option.bindM_none by_reflexivity
port_proof Option.bindM_some by_reflexivity
port_proof Option.forM_eq_forM by_reflexivity
port_proof Option.forM_none by_reflexivity
port_proof Option.forM_some by_reflexivity
port_proof Option.forM_map by_constructive_casts
port_proof Option.forM_join by_constructive_casts
port_proof Option.forIn'_none by_reflexivity
port_proof Option.forIn_none by_reflexivity
port_proof Option.forIn'_congr._proof_1 by_constructive_casts
port_alternative_proof Option.forIn'_congr from OmegaChecks.InitPort.Alternatives.Option
port_alternative_proof Option.forIn'_pure_yield_eq_pelim from OmegaChecks.InitPort.Alternatives.Option
port_proof Option.idRun_forIn'_yield_eq_pelim by_constructive_casts
port_alternative_proof Option.forIn'_map from OmegaChecks.InitPort.Alternatives.Option
port_alternative_proof Option.forIn_pure_yield_eq_elim from OmegaChecks.InitPort.Alternatives.Option
port_proof Option.idRun_forIn_yield_eq_elim by_constructive_casts
port_alternative_proof Option.forIn_map from OmegaChecks.InitPort.Alternatives.Option
port_proof Option.elimM_pure by_constructive_casts
port_proof Option.elimM_bind by_constructive_casts
port_proof Option.tryCatch_eq_or by_constructive_casts
port_proof Option.throw_eq_none by_reflexivity
port_proof Option.filterM_none by_reflexivity
port_proof Option.filterM_some by_reflexivity
port_proof Option.sequence_join by_constructive_casts
port_proof Option.bindM_join by_constructive_casts
port_proof Option.mapM_join by_constructive_casts
port_proof Option.mapM_guard by_constructive_casts

/- Open: Option.forIn_some, forIn'_some, forIn_eq_elim and forIn'_eq_pelim
compare the original continuation that matches done and yield with mapping
ForInStep.value. In TransformerLaws.OptionIteration, forIn_yield_eq_elim
and forIn'_yield_eq_pelim are each equivalent to YieldIdentity on an inhabited
accumulator type. The two join equations forIn_join and forIn'_join are each
equivalent to StableAfterFinish, which requires the identity only on results
of an existing step. Option.elimM_map and bind_map_left each imply the other
for every lawful monad. See OptionIteration.bindMapLeftOfElimMap. -/
