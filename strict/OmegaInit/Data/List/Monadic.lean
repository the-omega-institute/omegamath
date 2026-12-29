/-
Copyright (c) 2014 Parikshit Khanna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Parikshit Khanna, Jeremy Avigad, Leonardo de Moura, Floris van Doorn, Mario Carneiro
-/
module
prelude
import OmegaInit.Data.Bool
import OmegaInit.Data.Array.Bootstrap
import all OmegaInit.Data.List.Control
public import OmegaInit.Data.List.Attach
public import OmegaInit.Data.List.Control
import OmegaInit.Data.List.Lemmas
import all OmegaInit.Data.List.Attach
public import OmegaInit.BinderNameHint
import OmegaInit.Control.Lawful.Basic
import all OmegaInit.Data.Nat.Bitwise.Basic

port_definition List.mapM'.match_1 with_native_code
port_definition List.mapM'._f
port_definition List.mapM'
port_structural_code List.mapM' on_arg 6
port_proof List.mapM'_nil by_reflexivity
port_proof List.mapM'_cons by_reflexivity
port_proof List.mapM_nil by_reflexivity

port_definition List.zipWithM'._sparseCasesOn_1
port_definition List.zipWithM'.match_1 with_native_code
port_definition List.zipWithM'._f
port_definition List.zipWithM'
port_structural_code List.zipWithM' on_arg 7
port_proof List.zipWithM'_nil_left by_reflexivity
port_proof List.zipWithM'_cons_cons by_reflexivity
port_proof List.zipWithM_nil_left by_reflexivity

namespace Omega.List

private theorem zipWithM'_nil_rightImpl {m : Type u → Type v} {α : Type w} {β : Type x} {γ : Type u}
    {l : List α} [inst : Monad m] {f : α → β → m γ} :
    Eq (zipWithM' f l List.nil) (@Pure.pure m (@Applicative.toPure m (@Monad.toApplicative m inst)) (List γ) List.nil) :=
  List.casesOn l rfl (fun _ _ => rfl)

private theorem zipWithM_nil_rightImpl {m : Type u → Type v} {α : Type w} {β : Type x} {γ : Type u}
    {l : List α} [inst : Monad m] {f : α → β → m γ} :
    Eq (zipWithM f l List.nil) (@Pure.pure m (@Applicative.toPure m (@Monad.toApplicative m inst)) (List γ) List.nil) :=
  List.casesOn l rfl (fun _ _ => rfl)

end Omega.List

port_proof List.zipWithM'_nil_right using Omega.List.zipWithM'_nil_rightImpl
port_proof List.zipWithM_nil_right using Omega.List.zipWithM_nil_rightImpl

port_definition List.forIn'_cons.match_1 with_native_code
port_alternative_proof List.forIn'_cons from OmegaChecks.InitPort.Alternatives.MonadicLists
port_alternative_proof List.forIn_cons from OmegaChecks.InitPort.Alternatives.MonadicLists

port_proof List.forIn'.loop.eq_2 by_reflexivity
port_definition List.foldlM_attachWith.match_1 with_native_code with_pinned_visibility
port_definition List.foldlM_unattach.match_1 with_native_code with_pinned_visibility
port_definition List.foldlM_filterMap.match_1 with_native_code with_pinned_visibility
port_alternative_proof List.forIn_pure_yield_eq_foldl from OmegaChecks.InitPort.Alternatives.MonadicLists.Folds
port_alternative_proof List.forIn'_pure_yield_eq_foldl from OmegaChecks.InitPort.Alternatives.MonadicLists.Folds
port_alternative_proof List.forM_map from OmegaChecks.InitPort.Alternatives.MonadicLists.Folds
port_alternative_proof List.foldrM_map from OmegaChecks.InitPort.Alternatives.MonadicLists.Folds
port_alternative_proof List.foldlM_attachWith from OmegaChecks.InitPort.Alternatives.MonadicLists.Folds
port_alternative_proof List.foldrM_attachWith from OmegaChecks.InitPort.Alternatives.MonadicLists.Folds
port_alternative_proof List.foldlM_unattach from OmegaChecks.InitPort.Alternatives.MonadicLists.Folds
port_alternative_proof List.foldrM_unattach from OmegaChecks.InitPort.Alternatives.MonadicLists.Folds
port_alternative_proof List.foldlM_filter from OmegaChecks.InitPort.Alternatives.MonadicLists.Folds
port_alternative_proof List.foldrM_filter from OmegaChecks.InitPort.Alternatives.MonadicLists.Folds
port_alternative_proof List.foldlM_filterMap from OmegaChecks.InitPort.Alternatives.MonadicLists.Folds
port_alternative_proof List.foldrM_filterMap from OmegaChecks.InitPort.Alternatives.MonadicLists.Folds
port_alternative_proof List.forIn'_map from OmegaChecks.InitPort.Alternatives.MonadicLists
port_alternative_proof List.forIn_map from OmegaChecks.InitPort.Alternatives.MonadicLists

/- Open at the full lawful-monad types. List.forIn'_eq_foldlM and
List.forIn_eq_foldlM imply each other by attaching membership proofs to the list.
On a singleton, either gives Option.forIn_some. The same equivalence holds for
List.forIn'_yield_eq_foldlM and List.forIn_yield_eq_foldlM, whose singleton
specialization gives Option.forIn_yield_eq_elim. The six implications are
checked in OmegaChecks.InitBoundaries.ListFoldIteration. -/

/- Open. List.foldlM_subtype, List.foldrM_subtype, List.forIn'_congr and
List.forIn'_loop_congr imply dependent function extensionality at the universes
of MonadicTraversal.fromListFoldl, fromListFoldr, ArrayLoopCongruence.listForInCongr
and fromListForInLoop.

List.mapM'_eq_mapM and List.zipWithM'_eq_mapM_id_zipWith imply one another.
List.mapM_cons implies the unary conversion. List.zipWithM'_eq_zipWithM and
List.zipWithM_cons_cons also imply one another (MonadicZip). List.mapM_append
uses the cons equation in its pinned induction.

List.filterMapM_loop_eq and List.flatMapM_loop_eq compare continuations
after an arbitrary monadic action. Their pinned proofs use funext. The pinned
proofs of List.filterMapM_cons and List.flatMapM_cons use the respective loop
equation under funext. The pinned proofs of
List.foldlM_cons_eq_append and List.mapM_eq_reverse_foldlM_cons use the
map/bind or bind/map laws in their induction steps.

List.allM_eq_not_anyM_not, applied to the singleton Unit list in the Boolean
reader monad, implies SingletonAll.ListReaderEquality. The two reader functions
agree on both inputs and have different kernel normal forms. -/

port_proof List.anyM_cons by_reflexivity with_pinned_visibility

port_alternative_proof List.allM_cons from OmegaChecks.InitPort.Alternatives.BoolSearch by_constructive_rules keeping_private_names
port_proof List.allM_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.allM_pure from OmegaChecks.InitPort.Alternatives.MonadicLists.Folds by_constructive_rules keeping_private_names
port_proof List.anyM_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.anyM_pure from OmegaChecks.InitPort.Alternatives.MonadicLists.Folds by_constructive_rules keeping_private_names
port_proof List.filterMapM.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.filterMapM.loop.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.filterMapM.loop.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.mapM.match_1.splitter by_constructive_rules keeping_private_names
port_proof List.filterMapM.loop.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_definition List.filterMapM_cons.match_1 with_native_code keeping_private_names with_pinned_visibility
port_proof List.filterMapM_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.filterMapM_subtype from OmegaChecks.InitPort.Alternatives.MonadicLists.Folds by_constructive_rules keeping_private_names
port_proof List.filterMapM_unattach by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.filterMapM_wfParam by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.flatMapM.loop.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.flatMapM.loop.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.flatMapM_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.flatMapM_subtype from OmegaChecks.InitPort.Alternatives.MonadicLists.Folds by_constructive_rules keeping_private_names
port_proof List.flatMapM_unattach by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.flatMapM_wfParam by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.foldlM_map from OmegaChecks.InitPort.Alternatives.MonadicLists.Folds by_constructive_rules keeping_private_names
port_proof List.foldlM_wfParam by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.foldrM_wfParam by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.forIn'.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.forIn'.loop.congr_simp by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.forIn'.loop.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.forIn'.loop.match_5.splitter by_constructive_rules keeping_private_names
port_proof List.forIn'.loop.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_definition List.forIn'_eq_foldlM.match_1 with_native_code keeping_private_names with_pinned_visibility
port_alternative_proof List.forM_append from OmegaChecks.InitPort.Alternatives.MonadicLists.Folds by_constructive_rules keeping_private_names
port_proof List.idRun_forIn'_yield_eq_foldl by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.idRun_forIn_yield_eq_foldl by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.idRun_mapM from OmegaChecks.InitPort.Alternatives.List by_constructive_rules keeping_private_names
port_proof List.mapM'.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.mapM'.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.mapM'.match_1.splitter by_constructive_rules keeping_private_names
port_proof List.mapM'.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.mapM.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.mapM.loop.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.mapM.loop.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.mapM.loop.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.mapM_map from OmegaChecks.InitPort.Alternatives.MonadicLists.Folds by_constructive_rules keeping_private_names
port_alternative_proof List.mapM_pure from OmegaChecks.InitPort.Alternatives.MonadicLists.Folds by_constructive_rules keeping_private_names
port_alternative_proof List.mapM_subtype from OmegaChecks.InitPort.Alternatives.MonadicLists.Folds by_constructive_rules keeping_private_names
port_proof List.mapM_unattach by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.mapM_wfParam by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.zipWithM'.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.zipWithM'.match_1.splitter._sparseCasesOn_2 by_constructive_rules keeping_private_names
port_private_declaration List.zipWithM'.match_1.splitter by_constructive_rules keeping_private_names
port_proof List.zipWithM'._sparseCasesOn_1.else_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.zipWithM'.match_1.eq_2 by_constructive_rules keeping_private_names
port_proof List.zipWithM'.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.zipWithM'.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.zipWithM'.match_1.congr_eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.zipWithM'.match_1.congr_eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.zipWithM'.induct_unfolding by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.zipWithM.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.zipWithM.loop.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.zipWithM._sparseCasesOn_1.else_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.zipWithM.match_1.splitter._sparseCasesOn_2 by_constructive_rules keeping_private_names
port_private_declaration List.zipWithM.match_1.eq_2 by_constructive_rules keeping_private_names
port_private_declaration List.zipWithM.match_1.splitter by_constructive_rules keeping_private_names
port_proof List.zipWithM.loop.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.zipWithM.loop.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.zipWithM.match_1.congr_eq_1._sparseCasesOn_2 by_constructive_rules keeping_private_names
port_proof List.zipWithM.match_1.congr_eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.zipWithM.match_1.congr_eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.zipWithM.loop.induct_unfolding by_constructive_rules keeping_private_names with_pinned_visibility

port_private_declaration List.flatMapM.match_1.splitter by_constructive_rules keeping_private_names
port_alternative_proof List.flatMapM.loop.eq_def from OmegaChecks.InitPort.Alternatives.MonadicLists.Folds by_constructive_rules
port_private_declaration List.filterMapM.match_1.splitter by_constructive_rules keeping_private_names
port_private_declaration List.forIn_eq_foldlM.match_1_3 by_constructive_rules keeping_private_names
port_proof List.flatMapM.eq_1 by_constructive_rules exposing_proof keeping_private_names with_pinned_visibility
port_private_declaration List.mapM'_eq_mapM.go.match_1 by_constructive_rules keeping_private_names
port_private_declaration List.forIn'_eq_foldlM.match_1_3 by_constructive_rules keeping_private_names
port_private_declaration List.anyM.match_1.splitter by_constructive_rules keeping_private_names
port_proof List.forIn'_congr._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility

port_direct_simp_rules

port_defeq_tags

port_grind_pattern List.mapM_nil
port_grind_pattern List.idRun_mapM
port_grind_pattern List.mapM_map
port_grind_pattern List.filterMapM_nil
port_grind_pattern List.zipWithM'_nil_left
port_grind_pattern List.zipWithM'_nil_right
port_grind_pattern List.zipWithM'_cons_cons
port_grind_pattern List.zipWithM_nil_left
port_grind_pattern List.zipWithM_nil_right
port_grind_pattern List.flatMapM_nil
port_grind_pattern List.forM_append
port_grind_pattern List.forM_map
port_grind_pattern List.forIn'_cons
port_grind_pattern List.forIn_cons
port_grind_pattern List.forIn'_map
port_grind_pattern List.forIn_map
