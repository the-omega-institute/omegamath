/-
Copyright (c) 2022 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro
-/
module
prelude
public import OmegaInit.Data.Array.Basic
import all OmegaInit.Data.Array.Basic
import OmegaInit.Data.List.Control
import OmegaInit.GetElem
import OmegaInit.Data.List.Lemmas
import OmegaInit.SimpLemmas
import OmegaInit.Data.Nat.Basic

noncomputable section

@[expose] public section

namespace Omega.Array

theorem toList_push {α : Type u} {xs : Array α} {x : α} :
    Eq (Array.toList (Array.push xs x)) (List.append (Array.toList xs) (List.cons x List.nil)) :=
  List.concat_eq_append

end Omega.Array

port_proof Array.toList_empty by_reflexivity

port_proof Array.append_eq_append
port_proof Array.foldlM.loop.eq_def
port_alternative_proof Array.foldlM_toList.aux from OmegaChecks.InitPort.Alternatives.Array
port_proof Array.foldlM_toList by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.foldl_toList by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.toList_append from OmegaChecks.InitPort.Alternatives.Array

namespace Omega.Array

public theorem append_empty {α : Type u} {xs : Array α} : Eq (Array.append xs Array.empty) xs :=
  ext' (toList_append.trans (List.append_nil xs.toList))

public theorem empty_append {α : Type u} {xs : Array α} : Eq (Array.append Array.empty xs) xs :=
  ext' toList_append

public theorem append_assoc {α : Type u} {xs ys zs : Array α} :
    Eq (Array.append (Array.append xs ys) zs) (Array.append xs (Array.append ys zs)) :=
  ext' (toList_append.trans ((congrArg (fun l => List.append l zs.toList) toList_append).trans
    ((List.append_assoc xs.toList ys.toList zs.toList).trans
      ((congrArg (List.append xs.toList) toList_append.symm).trans toList_append.symm))))

end Omega.Array

port_alternative_proof Array.foldrM_eq_reverse_foldlM_toList.aux from OmegaChecks.InitPort.Alternatives.Array
port_alternative_proof Array.foldrM_eq_reverse_foldlM_toList from OmegaChecks.InitPort.Alternatives.Array

port_alternative_proof Array.foldrM_toList from OmegaChecks.InitPort.Alternatives.Array

port_proof Array.foldlM.loop.congr_simp by_constructive_rules keeping_private_names with_pinned_visibility

port_private_declaration Array.isEqvAux.match_1.splitter by_constructive_rules keeping_private_names exposing_definition
port_proof Array.foldrM.fold.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.foldr_toList from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules keeping_private_names

port_proof Array.foldrM.fold.congr_simp by_constructive_rules keeping_private_names with_pinned_visibility

port_proof Array.appendList_eq_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.toList_appendList by_constructive_rules keeping_private_names with_pinned_visibility

port_private_declaration Array.toListAppend.eq_1 by_constructive_rules keeping_private_names exposing_proof
port_private_declaration Array.foldlM.loop.match_1.eq_1 by_constructive_rules keeping_private_names exposing_proof
port_private_declaration Array.foldrM_eq_reverse_foldlM_toList.match_1_3 by_constructive_rules keeping_private_names
port_private_declaration Array.foldrM_eq_reverse_foldlM_toList.aux.match_1_2 by_constructive_rules keeping_private_names
port_private_declaration Array.toListImpl.eq_1 by_constructive_rules keeping_private_names exposing_proof
port_proof Array.foldrM.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.toList_pop by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Array.foldlM.loop.match_1.eq_2 by_constructive_rules keeping_private_names exposing_proof
port_private_declaration Array.foldlM.loop.match_1.splitter by_constructive_rules keeping_private_names exposing_definition
port_private_declaration Array.foldrM_eq_reverse_foldlM_toList.match_1_1 by_constructive_rules keeping_private_names
port_private_declaration Array.isEqvAux.match_1.eq_1 by_constructive_rules keeping_private_names exposing_proof
port_private_declaration Array.isEqvAux.match_1.eq_2 by_constructive_rules keeping_private_names exposing_proof
port_proof Array.foldlM.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Array.toListAppend_eq._simp_1_2 by_constructive_rules keeping_private_names
port_private_declaration Array.toListImpl_eq._simp_1_2 by_constructive_rules keeping_private_names
port_proof Array.toListAppend_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.toListImpl_eq by_constructive_rules keeping_private_names with_pinned_visibility

port_direct_simp_rules
port_defeq_tags

port_grind_pattern Array.foldlM_toList
port_grind_pattern Array.foldl_toList
port_grind_pattern Array.foldrM_toList
port_grind_pattern Array.foldr_toList
port_grind_pattern Array.toList_push
port_grind_pattern Array.toListAppend_eq
port_grind_pattern Array.toListImpl_eq
port_grind_pattern Array.toList_pop
port_grind_pattern Array.toList_append
port_grind_pattern Array.append_empty
port_grind_pattern Array.empty_append
port_grind_pattern Array.append_assoc
port_grind_pattern Array.toList_appendList

/- The pinned compiler helpers Array.foldlM_toList.aux._unary and
Array.foldrM_eq_reverse_foldlM_toList.aux._f require function extensionality and
a proposition-equality rewrite, respectively. -/
