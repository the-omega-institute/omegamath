/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module
prelude
public import OmegaInit.Data.Array.Basic
public import OmegaInit.Data.List.OfFn
import OmegaInit.Data.Array.Bootstrap
import OmegaInit.Data.Array.Lemmas
import OmegaInit.Data.Fin.Lemmas

port_definition Array.ofFnM with_native_code with_pinned_visibility
port_proof Array.ofFnM_zero by_reflexivity
port_proof Array.ofFn_zero by_reflexivity

public theorem Omega.Array.ofFn_succ._proof_2 {n : Omega.Nat} : Omega.Nat.lt n (Omega.Nat.succ n) :=
  Omega.Nat.lt_succ_self n

public theorem Omega.Array.ofFn_getElem._proof_1 {α : Type u} {xs : Omega.Array α} (i : Omega.Fin xs.size) :
    Omega.Nat.lt i.val xs.size := i.isLt

port_alternative_proof Array.toList_ofFn from OmegaChecks.InitPort.Alternatives.MonadicLists
port_alternative_proof List.toArray_ofFn from OmegaChecks.InitPort.Alternatives.MonadicLists
port_alternative_proof Array.ofFn_succ from OmegaChecks.InitPort.Alternatives.MonadicLists
port_alternative_proof Array.ofFn_succ' from OmegaChecks.InitPort.Alternatives.MonadicLists
port_alternative_proof Array.ofFn_eq_empty_iff from OmegaChecks.InitPort.Alternatives.MonadicLists
port_alternative_proof Array.ofFn_getElem from OmegaChecks.InitPort.Alternatives.MonadicLists
port_alternative_proof Array.mem_ofFn from OmegaChecks.InitPort.Alternatives.MonadicLists
port_alternative_proof Array.map_ofFn from OmegaChecks.InitPort.Alternatives.MonadicLists
port_alternative_proof Array.ofFn_add from OmegaChecks.InitPort.Alternatives.MonadicLists
port_alternative_proof Array.ofFnM_pure_comp from OmegaChecks.InitPort.Alternatives.MonadicLists
port_alternative_proof Array.idRun_ofFnM from OmegaChecks.InitPort.Alternatives.MonadicLists
port_proof Array.ofFnM_pure

/- Open at their pinned types: Array.ofFnM_succ', Array.ofFnM_succ, Array.ofFnM_add,
and Array.toList_ofFnM quantify over every lawful monad. FiniteSequence.Arrays
proves all four for any fixed monad whose bind respects pointwise agreement of
continuations. The first two split a traversal at its first or last action.
The third splits it at any prefix. The fourth compares an array built by push
with a list built by cons and then reversed. Its converse using Array.mk is
equivalent at the full pinned type. At length one the comparison holds for
every lawful monad without the additional premise. -/
