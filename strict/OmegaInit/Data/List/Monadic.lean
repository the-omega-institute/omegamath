/-
Copyright (c) 2014 Parikshit Khanna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Parikshit Khanna, Jeremy Avigad, Leonardo de Moura, Floris van Doorn, Mario Carneiro
-/
module
prelude
public import OmegaInit.Data.List.Control
import OmegaInit.Data.List.Lemmas
import all OmegaInit.Data.List.Attach
import OmegaInit.BinderNameHint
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
