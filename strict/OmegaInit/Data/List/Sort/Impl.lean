/-
Copyright (c) 2024 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

prelude
import all OmegaInit.Data.List.Sort.Basic
public import OmegaInit.Data.List.Sort.Basic
import OmegaInit.Data.List.Sort.Lemmas
import OmegaInit.Data.Nat.Internal.Linear

/- The public function equalities reduce to reflexivity in the strict kernel.
The pointwise certificates below select the pinned accumulator merge and
both pinned sorting workers at runtime. -/

port_definition List.MergeSort.Internal.mergeSortTR._auto_1 with_native_code keeping_private_names with_pinned_visibility
public noncomputable def Omega.List.MergeSort.Internal.mergeSortTR {α : Type u_1} (l : Omega.List α)
    (le : Omega.autoParam (α → α → Bool) Omega.List.MergeSort.Internal.mergeSortTR._auto_1) : Omega.List α :=
  Omega.List.mergeSort l le
port_definition List.MergeSort.Internal.mergeSortTR₂._auto_1 with_native_code keeping_private_names with_pinned_visibility
public noncomputable def Omega.List.MergeSort.Internal.mergeSortTR₂ {α : Type u_1} (l : Omega.List α)
    (le : Omega.autoParam (α → α → Bool) Omega.List.MergeSort.Internal.mergeSortTR₂._auto_1) : Omega.List α :=
  Omega.List.mergeSort l le
port_alternative_proof List.MergeSort.Internal.mergeSort_eq_mergeSortTR from OmegaChecks.InitPort.Alternatives.List.Sort by_constructive_rules keeping_private_names
port_alternative_proof List.MergeSort.Internal.mergeSort_eq_mergeSortTR₂ from OmegaChecks.InitPort.Alternatives.List.Sort by_constructive_rules keeping_private_names
public noncomputable def Omega.List.MergeSort.Internal.mergeTR {α : Type u_1} (l₁ l₂ : Omega.List α) (le : α → α → Bool) : Omega.List α :=
  Omega.List.merge l₁ l₂ le
port_alternative_proof List.MergeSort.Internal.merge_eq_mergeTR from OmegaChecks.InitPort.Alternatives.List.Sort by_constructive_rules keeping_private_names
port_private_declaration List.MergeSort.Internal.splitRevAt.go._sparseCasesOn_1 by_constructive_rules keeping_private_names
port_private_declaration List.MergeSort.Internal.splitRevAt.go._sparseCasesOn_2 by_constructive_rules keeping_private_names
port_private_declaration List.MergeSort.Internal.splitRevAt.go.match_1 by_constructive_rules keeping_private_names
port_private_declaration List.MergeSort.Internal.splitRevAt.go._f by_constructive_rules keeping_private_names
port_structural_code private List.MergeSort.Internal.splitRevAt.go on_arg 2 using
  fun {α} xs n acc =>
    Omega.List.casesOn (motive := fun _ => Omega.Prod (Omega.List α) (Omega.List α)) xs
      (Omega.Prod.mk acc Omega.List.nil)
      (fun a tail => Nat.casesOn (motive := fun _ => Omega.Prod (Omega.List α) (Omega.List α)) n
        (Omega.Prod.mk acc (Omega.List.cons a tail))
        (fun k => Omega.List.MergeSort.Internal.splitRevAt.go tail k (Omega.List.cons a acc))) keeping_private_names
port_definition List.MergeSort.Internal.splitRevAt with_native_code keeping_private_names with_pinned_visibility
port_private_declaration List.MergeSort.Internal.splitRevAt.go.eq_1 by_reflexivity exposing_proof
port_private_declaration List.MergeSort.Internal.splitRevAt_go by_constructive_rules keeping_private_names
port_private_declaration List.MergeSort.Internal.splitRevAt.eq_1 by_reflexivity exposing_proof
port_proof List.MergeSort.Internal.splitRevAt_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.MergeSort.Internal.splitRevInTwo._proof_1 by_constructive_rules keeping_private_names
port_private_declaration List.MergeSort.Internal.splitRevInTwo._proof_3 by_constructive_rules keeping_private_names
port_private_declaration List.MergeSort.Internal.splitRevInTwo._proof_2 by_constructive_rules keeping_private_names
port_private_declaration List.MergeSort.Internal.splitRevInTwo._proof_4 by_constructive_rules keeping_private_names
port_definition List.MergeSort.Internal.splitRevInTwo with_native_code keeping_private_names with_pinned_visibility
port_private_declaration List.MergeSort.Internal.splitRevInTwo'._proof_1 by_constructive_rules keeping_private_names
port_private_declaration List.MergeSort.Internal.splitRevInTwo'._proof_3 by_constructive_rules keeping_private_names
port_private_declaration List.MergeSort.Internal.splitRevInTwo'._proof_2 by_constructive_rules keeping_private_names
port_private_declaration List.MergeSort.Internal.splitRevInTwo'._proof_4 by_constructive_rules keeping_private_names
port_definition List.MergeSort.Internal.splitRevInTwo' with_native_code keeping_private_names with_pinned_visibility
port_proof List.MergeSort.Internal.splitRevInTwo'_fst._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.MergeSort.Internal.splitRevInTwo'_fst._proof_2 by_constructive_rules keeping_private_names
port_proof List.MergeSort.Internal.splitRevInTwo'_fst._proof_3 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.MergeSort.Internal.splitRevInTwo'_fst._proof_1_2 by_constructive_rules keeping_private_names
port_proof List.MergeSort.Internal.splitRevInTwo'_fst by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.MergeSort.Internal.splitRevInTwo'_snd._proof_1 by_constructive_rules keeping_private_names
port_proof List.MergeSort.Internal.splitRevInTwo'_snd._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.MergeSort.Internal.splitRevInTwo'_snd._proof_1_2 by_constructive_rules keeping_private_names
port_proof List.MergeSort.Internal.splitRevInTwo'_snd by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.MergeSort.Internal.splitRevInTwo_fst._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.MergeSort.Internal.splitRevInTwo_fst by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.MergeSort.Internal.splitRevInTwo_snd._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.MergeSort.Internal.splitRevInTwo_snd by_constructive_rules keeping_private_names with_pinned_visibility
@[noinline] private def sortFix := @Omega.WellFounded.Nat.fix

port_private_declaration List.MergeSort.Internal.mergeTR.go.match_1 by_constructive_rules keeping_private_names
port_private_declaration List.MergeSort.Internal.mergeTR.go._unary._proof_1 by_constructive_rules keeping_private_names
port_private_declaration List.MergeSort.Internal.mergeTR.go._unary._proof_2 by_constructive_rules keeping_private_names
port_private_declaration List.MergeSort.Internal.mergeTR.go._unary._proof_3 by_constructive_rules keeping_private_names
port_private_declaration List.MergeSort.Internal.mergeTR.go._unary by_constructive_rules keeping_private_names
port_private_declaration List.MergeSort.Internal.mergeTR.go by_constructive_rules keeping_private_names
port_private_declaration List.merge.eq_def by_constructive_rules keeping_private_names
port_private_declaration List.merge.eq_3 by_constructive_rules keeping_private_names
port_private_declaration PSigma.casesOn._arg_pusher by_constructive_rules keeping_private_names
port_private_declaration List.MergeSort.Internal.mergeTR.go.match_1.eq_2 by_constructive_rules keeping_private_names
port_private_declaration List.MergeSort.Internal.mergeTR.go.match_1.splitter by_constructive_rules keeping_private_names
port_private_declaration List.MergeSort.Internal.mergeTR.go.match_1._arg_pusher by_constructive_rules keeping_private_names
port_private_declaration List.MergeSort.Internal.mergeTR.go._unary.eq_def by_pointwise_recursion keeping_private_names
port_private_declaration List.MergeSort.Internal.mergeTR.go.eq_def by_constructive_rules keeping_private_names
port_private_declaration List.MergeSort.Internal.mergeTR.go.eq_1 by_constructive_rules keeping_private_names
port_private_declaration List.MergeSort.Internal.mergeTR.go.eq_2 by_constructive_rules keeping_private_names
port_private_declaration List.MergeSort.Internal.mergeTR.go.eq_3 by_constructive_rules keeping_private_names
port_private_finite_proof List.MergeSort.Internal.mergeTR_go_eq
namespace Omega.List.MergeSort.Internal

private theorem mergeNativeEq {α : Type u} (xs ys : List α) (le : α → α → Bool) :
    Eq (mergeTR xs ys le) (mergeTR.go le xs ys nil) :=
  (congrArg (fun f => @f α xs ys le) (@merge_eq_mergeTR.{u})).symm.trans
    (Eq.trans (mergeTR_go_eq (le := le) (l₁ := xs) (l₂ := ys) (acc := nil)) (nil_append (merge xs ys le))).symm

end Omega.List.MergeSort.Internal

port_pointwise_code List.MergeSort.Internal.mergeTR using Omega.List.MergeSort.Internal.mergeNativeEq

port_private_declaration List.MergeSort.Internal.mergeSortTR.run.match_1 by_constructive_rules keeping_private_names
port_private_declaration List.MergeSort.Internal.mergeSortTR.run.match_3 by_constructive_rules keeping_private_names
port_private_declaration List.MergeSort.Internal.mergeSortTR.run._unary._proof_1 by_constructive_rules keeping_private_names
port_private_declaration List.MergeSort.Internal.mergeSortTR.run._unary._proof_2 by_constructive_rules keeping_private_names
port_private_declaration List.MergeSort.Internal.mergeSortTR.run._unary keeping_private_names with_native_fix sortFix
port_private_declaration List.MergeSort.Internal.mergeSortTR.run keeping_private_names
port_private_declaration List.mergeSort.eq_def by_constructive_rules keeping_private_names
port_private_declaration List.mergeSort.eq_3 by_constructive_rules keeping_private_names
port_private_declaration List.MergeSort.Internal.mergeSortTR_run_eq_mergeSort.match_1_1 by_constructive_rules keeping_private_names
port_private_declaration List.MergeSort.Internal.mergeSortTR.run.match_3.splitter by_constructive_rules keeping_private_names
port_private_declaration List.MergeSort.Internal.mergeSortTR.run.match_3._arg_pusher by_constructive_rules keeping_private_names
port_private_declaration List.MergeSort.Internal.mergeSortTR.run._unary.eq_def by_pointwise_recursion keeping_private_names
port_private_declaration List.MergeSort.Internal.mergeSortTR.run.eq_def by_constructive_rules keeping_private_names
port_private_declaration List.MergeSort.Internal.mergeSortTR.run.eq_1 by_constructive_rules keeping_private_names
port_private_declaration List.MergeSort.Internal.mergeSortTR.run.eq_2 by_constructive_rules keeping_private_names
port_private_declaration List.MergeSort.Internal.mergeSortTR.run.eq_3 by_constructive_rules keeping_private_names
port_private_declaration List.MergeSort.Internal.mergeSortTR_run_eq_mergeSort._unary by_constructive_rules keeping_private_names
port_private_finite_proof List.MergeSort.Internal.mergeSortTR_run_eq_mergeSort
port_private_declaration List.MergeSort.Internal.mergeSortTR₂.run'.match_1 by_constructive_rules keeping_private_names
port_private_declaration List.MergeSort.Internal.mergeSortTR₂.run._mutual._proof_1 by_constructive_rules keeping_private_names
port_private_declaration List.MergeSort.Internal.mergeSortTR₂.run._mutual._proof_2 by_constructive_rules keeping_private_names
port_private_declaration List.MergeSort.Internal.mergeSortTR₂.run._mutual._proof_3 by_constructive_rules keeping_private_names
port_private_declaration List.MergeSort.Internal.mergeSortTR₂.run._mutual._proof_4 by_constructive_rules keeping_private_names
port_private_declaration List.MergeSort.Internal.mergeSortTR₂.run._mutual keeping_private_names with_native_fix sortFix
port_private_declaration List.MergeSort.Internal.mergeSortTR₂.run keeping_private_names
port_private_declaration List.MergeSort.Internal.mergeSortTR₂.run' keeping_private_names
port_private_declaration List.MergeSort.Internal.mergeSortTR₂_run'_eq_mergeSort._proof_6 by_constructive_rules keeping_private_names
port_private_declaration List.MergeSort.Internal.mergeSortTR₂_run'_eq_mergeSort.match_1 by_constructive_rules keeping_private_names
port_private_declaration List.MergeSort.Internal.mergeSortTR₂_run_eq_mergeSort.match_1 by_constructive_rules keeping_private_names
port_private_declaration PSum.casesOn._arg_pusher by_constructive_rules keeping_private_names
port_private_declaration List.MergeSort.Internal.mergeSortTR₂.run._mutual.eq_def by_pointwise_recursion keeping_private_names
port_private_declaration List.MergeSort.Internal.mergeSortTR₂.run.eq_def by_constructive_rules keeping_private_names
port_private_declaration List.MergeSort.Internal.mergeSortTR₂.run.eq_1 by_constructive_rules keeping_private_names
port_private_declaration List.MergeSort.Internal.mergeSortTR₂.run.eq_2 by_constructive_rules keeping_private_names
port_private_declaration List.MergeSort.Internal.mergeSortTR₂.run.eq_3 by_constructive_rules keeping_private_names
port_private_declaration List.MergeSort.Internal.mergeSortTR₂.run'.eq_def by_constructive_rules keeping_private_names
port_private_declaration List.MergeSort.Internal.mergeSortTR₂.run'.eq_1 by_constructive_rules keeping_private_names
port_private_declaration List.MergeSort.Internal.mergeSortTR₂.run'.eq_2 by_constructive_rules keeping_private_names
port_private_declaration List.MergeSort.Internal.mergeSortTR₂.run'.eq_3 by_constructive_rules keeping_private_names
port_private_declaration List.MergeSort.Internal.mergeSortTR₂_run_eq_mergeSort._mutual by_constructive_rules keeping_private_names
port_private_finite_proof List.MergeSort.Internal.mergeSortTR₂_run_eq_mergeSort
port_private_declaration List.MergeSort.Internal.mergeSortTR₂_run'_eq_mergeSort by_constructive_rules keeping_private_names

namespace Omega.List.MergeSort.Internal

private theorem sortNativeEq {α : Type u} (xs : List α) (le : α → α → Bool) :
    Eq (mergeSortTR xs le) (mergeSortTR.run le (Subtype.mk xs (Eq.refl _))) :=
  (congrArg (fun f => @f α xs le) (@mergeSort_eq_mergeSortTR.{u})).symm.trans
    (mergeSortTR_run_eq_mergeSort (le := le) (Subtype.mk xs (Eq.refl _))).symm

private theorem sortNativeEq₂ {α : Type u} (xs : List α) (le : α → α → Bool) :
    Eq (mergeSortTR₂ xs le) (mergeSortTR₂.run le (Subtype.mk xs (Eq.refl _))) :=
  (congrArg (fun f => @f α xs le) (@mergeSort_eq_mergeSortTR₂.{u})).symm.trans
    (mergeSortTR₂_run_eq_mergeSort (le := le) (Subtype.mk xs (Eq.refl _))).symm

end Omega.List.MergeSort.Internal

port_pointwise_code List.MergeSort.Internal.mergeSortTR using Omega.List.MergeSort.Internal.sortNativeEq
port_pointwise_code List.MergeSort.Internal.mergeSortTR₂ using Omega.List.MergeSort.Internal.sortNativeEq₂
attribute [csimp] Omega.List.MergeSort.Internal.merge_eq_mergeTR Omega.List.MergeSort.Internal.mergeSort_eq_mergeSortTR₂

attribute [irreducible] Omega.List.MergeSort.Internal.mergeTR Omega.List.MergeSort.Internal.mergeSortTR
  Omega.List.MergeSort.Internal.mergeSortTR₂

port_defeq_tags
