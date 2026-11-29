/-
Copyright (c) 2024 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro, Kim Morrison
-/
module
prelude
public import OmegaInit.Data.Fin.Fold
public import OmegaInit.Data.List.Basic
import OmegaInit.Data.Nat.Lemmas
import OmegaInit.GetElem
import OmegaInit.Data.List.Lemmas

port_definition List.ofFn with_native_code
port_proof List.ofFn_zero by_reflexivity
port_alternative_proof List.ofFn_succ from OmegaChecks.InitPort.Alternatives.MonadicLists.Folds
port_alternative_proof Fin.foldl_cons_eq_append from OmegaChecks.InitPort.Alternatives.MonadicLists.Folds
port_definition List.ofFnM with_native_code
port_alternative_proof List.ofFnM_zero from OmegaChecks.InitPort.Alternatives.MonadicLists.Folds
port_alternative_proof List.ofFnM_pure_comp from OmegaChecks.InitPort.Alternatives.MonadicLists.Folds
port_proof List.ofFnM_pure
port_alternative_proof List.idRun_ofFnM from OmegaChecks.InitPort.Alternatives.MonadicLists.Folds

port_proof List.ofFn.eq_1 by_constructive_casts
port_proof List.length_ofFn by_constructive_casts
port_proof List.getElem_ofFn._proof_1 by_constructive_casts
port_alternative_proof List.getElem_ofFn from OmegaChecks.InitPort.Alternatives.MonadicLists.Folds
port_alternative_proof List.ofFn_succ_last from OmegaChecks.InitPort.Alternatives.MonadicLists.Folds
port_proof List.ofFn_eq_nil_iff by_constructive_casts
port_proof List.ofFn_getElem._proof_1 by_constructive_casts
port_alternative_proof List.ofFn_getElem from OmegaChecks.InitPort.Alternatives.MonadicLists.Folds
port_alternative_proof List.mem_ofFn from OmegaChecks.InitPort.Alternatives.MonadicLists.Folds
port_alternative_proof List.map_ofFn from OmegaChecks.InitPort.Alternatives.MonadicLists.Folds
port_proof Fin.foldr_cons_eq_append by_constructive_casts
port_alternative_proof List.ofFn_add from OmegaChecks.InitPort.Alternatives.MonadicLists

port_alternative_proof List.getElem?_ofFn from OmegaChecks.InitPort.Alternatives.MonadicLists.Folds
port_alternative_proof List.head_ofFn from OmegaChecks.InitPort.Alternatives.MonadicLists.Folds
port_alternative_proof List.getLast_ofFn from OmegaChecks.InitPort.Alternatives.MonadicLists.Folds

/- Open: List.ofFnM_succ_last and List.ofFnM_add retain arbitrary monadic
effects. FiniteSequence.lastEquivalence characterizes the former by structural
recursion on the prefix length. Under that characterization,
FiniteSequence.additionEquivalence reduces addition to concatenation of the two
recursive computations. The final step at length one is constructive for every
lawful monad (FiniteSequence.lastAtZero). -/
