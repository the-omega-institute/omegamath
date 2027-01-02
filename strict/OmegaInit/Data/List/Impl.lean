/-
Copyright (c) 2016 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import OmegaInit.Ext
import OmegaInit.Data.Array.Bootstrap
import OmegaInit.Data.Bool
import OmegaInit.Data.List.Lemmas
import OmegaInit.Data.Option.Lemmas

port_proof List.eraseIdx.eq_1 by_reflexivity exposing_proof
port_proof List.eraseIdx.eq_2 by_reflexivity exposing_proof
port_proof List.eraseIdx.eq_3 by_reflexivity exposing_proof
port_proof List.eraseIdx.eq_def by_constructive_casts
port_proof List.eraseP.eq_1 by_constructive_casts
port_proof List.eraseP.eq_2 by_constructive_casts
port_proof List.eraseP.eq_def by_constructive_casts
port_proof List.find?.eq_1 by_reflexivity exposing_proof
port_proof List.find?.eq_2 by_reflexivity exposing_proof
port_proof List.find?.eq_def by_constructive_casts
port_proof List.findRev?.eq_1 by_reflexivity
port_proof List.findRev?.eq_2 by_reflexivity
port_proof List.findRev?.eq_def by_constructive_casts
port_proof List.findSomeRev?.eq_1 by_reflexivity
port_proof List.findSomeRev?.eq_2 by_reflexivity
port_proof List.findSomeRev?.eq_def by_constructive_casts
port_proof List.insertIdx.eq_1 by_constructive_casts exposing_proof
port_proof List.modify.eq_1 by_constructive_casts exposing_proof
port_proof List.replace.eq_1 by_constructive_casts
port_proof List.replace.eq_2 by_constructive_casts
port_proof List.replace.eq_def by_constructive_casts
port_proof List.take.eq_1 by_reflexivity exposing_proof
port_proof List.take.eq_2 by_reflexivity exposing_proof
port_proof List.take.eq_3 by_reflexivity exposing_proof
port_proof List.take.eq_def by_constructive_casts
port_proof List.takeWhile.eq_1 by_constructive_casts exposing_proof
port_proof List.takeWhile.eq_2 by_constructive_casts exposing_proof
port_proof List.takeWhile.eq_def by_constructive_casts
port_proof List.zipIdx.eq_1 by_constructive_casts exposing_proof
port_proof List.zipIdx.eq_2 by_constructive_casts exposing_proof
port_proof List.zipIdx.eq_def by_constructive_casts

port_alternative_proof List.find?_append from OmegaChecks.InitPort.Alternatives.List by_constructive_rules keeping_private_names
port_alternative_proof List.findSome?_append from OmegaChecks.InitPort.Alternatives.List by_constructive_rules keeping_private_names
port_private_declaration List.filter.match_1.splitter by_constructive_rules keeping_private_names
port_proof List.find?_singleton by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.findSome?.match_1.splitter by_constructive_rules keeping_private_names
port_proof List.findSome?_singleton by_constructive_rules keeping_private_names with_pinned_visibility

port_definition List.dropLastTR with_native_code keeping_private_names with_pinned_visibility
port_proof List.dropLast_eq_dropLastTR by_reflexivity with_pinned_visibility
port_alternative_definition List.eraseIdxTR from OmegaChecks.InitPort.Alternatives.List.Implementations keeping_private_names
port_alternative_proof List.eraseIdx_eq_eraseIdxTR from OmegaChecks.InitPort.Alternatives.List.Implementations by_constructive_rules keeping_private_names
port_alternative_definition List.erasePTR from OmegaChecks.InitPort.Alternatives.List.Implementations keeping_private_names
port_alternative_proof List.eraseP_eq_erasePTR from OmegaChecks.InitPort.Alternatives.List.Implementations by_constructive_rules keeping_private_names
port_alternative_definition List.eraseTR from OmegaChecks.InitPort.Alternatives.List.Implementations keeping_private_names
port_alternative_proof List.erase_eq_eraseTR from OmegaChecks.InitPort.Alternatives.List.Implementations by_constructive_rules keeping_private_names
port_definition List.filterMapTR.go.match_3 keeping_private_names with_pinned_visibility
port_definition List.filterMapTR.go.match_1 keeping_private_names with_pinned_visibility
port_definition List.filterMapTR.go._f keeping_private_names with_pinned_visibility
port_definition List.filterMapTR.go keeping_private_names with_pinned_visibility
port_structural_code List.filterMapTR.go on_arg 4 using
  fun {α β} f (xs : Omega.List α) acc => Omega.List.casesOn (motive := fun _ => Omega.List β) xs acc.toList
    (fun a as => Omega.Option.casesOn (motive := fun _ => Omega.List β) (f a)
      (Omega.List.filterMapTR.go f as acc)
      (fun b => Omega.List.filterMapTR.go f as (Omega.Array.push acc b)))
public noncomputable def Omega.List.filterMapTR.{u_1,u_2} :
    {α : Type u_1} → {β : Type u_2} → (α → Omega.Option β) → Omega.List α → Omega.List β :=
  @Omega.List.filterMap
port_proof List.filterMapTR.go.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.filterMapTR.go.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.filterMapTR.go.match_3.splitter by_constructive_rules keeping_private_names
port_proof List.filterMapTR.go.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.filterMap_eq_filterMapTR from OmegaChecks.InitPort.Alternatives.List.Implementations by_constructive_rules keeping_private_names

port_private_declaration List.filterMap_eq_filterMapTR.go keeping_private_names from OmegaChecks.InitPort.Alternatives.List.Implementations

namespace Omega.List
private theorem filterMapTRCode.{u,v} {α : Type u} {β : Type v} (f : α → Option β) (xs : List α) :
    Eq (filterMapTR f xs) (filterMapTR.go f xs Array.mkArray0) :=
  (congrArg (fun g => @g α β f xs) (@filterMap_eq_filterMapTR.{v,u})).symm.trans
    ((filterMap_eq_filterMapTR.go α β f xs Array.mkArray0).trans (nil_append (filterMap f xs))).symm
end Omega.List
port_pointwise_code List.filterMapTR using Omega.List.filterMapTRCode
attribute [irreducible] Omega.List.filterMapTR
port_alternative_definition List.findRev?TR from OmegaChecks.InitPort.Alternatives.List.Implementations keeping_private_names
port_alternative_proof List.findRev?_eq_find?_reverse from OmegaChecks.InitPort.Alternatives.List.Implementations by_constructive_rules keeping_private_names
port_alternative_proof List.findRev?_eq_findRev?TR from OmegaChecks.InitPort.Alternatives.List.Implementations by_constructive_rules keeping_private_names
port_alternative_definition List.findSomeRev?TR from OmegaChecks.InitPort.Alternatives.List.Implementations keeping_private_names
port_alternative_proof List.findSomeRev?_eq_findSome?_reverse from OmegaChecks.InitPort.Alternatives.List.Implementations by_constructive_rules keeping_private_names
port_alternative_proof List.findSomeRev?_eq_findSomeRev?TR from OmegaChecks.InitPort.Alternatives.List.Implementations by_constructive_rules keeping_private_names
port_alternative_definition List.flatMapTR from OmegaChecks.InitPort.Alternatives.List.Implementations keeping_private_names
port_alternative_proof List.flatMap_eq_flatMapTR from OmegaChecks.InitPort.Alternatives.List.Implementations by_constructive_rules keeping_private_names
port_alternative_definition List.flattenTR from OmegaChecks.InitPort.Alternatives.List.Implementations keeping_private_names
port_alternative_proof List.flatten_eq_flattenTR from OmegaChecks.InitPort.Alternatives.List.Implementations by_constructive_rules keeping_private_names
port_alternative_definition List.foldrTR from OmegaChecks.InitPort.Alternatives.List.Implementations keeping_private_names
port_alternative_proof List.foldr_eq_foldrTR from OmegaChecks.InitPort.Alternatives.List.Implementations by_constructive_rules keeping_private_names
port_alternative_definition List.insertIdxTR from OmegaChecks.InitPort.Alternatives.List.Implementations keeping_private_names
port_alternative_proof List.insertIdx_eq_insertIdxTR from OmegaChecks.InitPort.Alternatives.List.Implementations by_constructive_rules keeping_private_names
port_alternative_definition List.intercalateTR from OmegaChecks.InitPort.Alternatives.List.Implementations keeping_private_names
port_alternative_proof List.intercalate_eq_intercalateTR from OmegaChecks.InitPort.Alternatives.List.Implementations by_constructive_rules keeping_private_names
port_alternative_definition List.modifyTR from OmegaChecks.InitPort.Alternatives.List.Implementations keeping_private_names
port_alternative_proof List.modify_eq_modifyTR from OmegaChecks.InitPort.Alternatives.List.Implementations by_constructive_rules keeping_private_names
port_definition List.reduceOption with_native_code keeping_private_names with_pinned_visibility
port_alternative_definition List.replaceTR from OmegaChecks.InitPort.Alternatives.List.Implementations keeping_private_names
port_alternative_proof List.replace_eq_replaceTR from OmegaChecks.InitPort.Alternatives.List.Implementations by_constructive_rules keeping_private_names
port_alternative_definition List.setTR from OmegaChecks.InitPort.Alternatives.List.Implementations keeping_private_names
port_alternative_proof List.set_eq_setTR from OmegaChecks.InitPort.Alternatives.List.Implementations by_constructive_rules keeping_private_names
port_alternative_definition List.takeTR from OmegaChecks.InitPort.Alternatives.List.Implementations keeping_private_names
port_alternative_definition List.takeWhileTR from OmegaChecks.InitPort.Alternatives.List.Implementations keeping_private_names
port_alternative_proof List.takeWhile_eq_takeWhileTR from OmegaChecks.InitPort.Alternatives.List.Implementations by_constructive_rules keeping_private_names
port_alternative_proof List.take_eq_takeTR from OmegaChecks.InitPort.Alternatives.List.Implementations by_constructive_rules keeping_private_names
port_alternative_definition List.zipIdxTR from OmegaChecks.InitPort.Alternatives.List.Implementations keeping_private_names
port_alternative_proof List.zipIdx_eq_zipIdxTR from OmegaChecks.InitPort.Alternatives.List.Implementations by_constructive_rules keeping_private_names
port_alternative_definition List.zipWithTR from OmegaChecks.InitPort.Alternatives.List.Implementations keeping_private_names
port_alternative_proof List.zipWith_eq_zipWithTR from OmegaChecks.InitPort.Alternatives.List.Implementations by_constructive_rules keeping_private_names

port_direct_simp_rules

port_defeq_tags

port_grind_pattern List.find?_singleton
port_grind_pattern List.find?_append
port_grind_pattern List.findSome?_singleton
port_grind_pattern List.findSome?_append
