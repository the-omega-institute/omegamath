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

/- The three function equalities below require the strict merge and sort functions
to reduce to the same terms as their TR variants. The pinned optimized bodies
have pointwise-equal results, but lifting those proofs to equality of functions
uses function extensionality. The strict TR variants share the executable
merge and mergeSort implementations. -/

port_definition List.MergeSort.Internal.mergeSortTR._auto_1 with_native_code keeping_private_names with_pinned_visibility
port_alternative_definition List.MergeSort.Internal.mergeSortTR from OmegaChecks.InitPort.Alternatives.List.Sort
port_definition List.MergeSort.Internal.mergeSortTR₂._auto_1 with_native_code keeping_private_names with_pinned_visibility
port_alternative_definition List.MergeSort.Internal.mergeSortTR₂ from OmegaChecks.InitPort.Alternatives.List.Sort
port_alternative_proof List.MergeSort.Internal.mergeSort_eq_mergeSortTR from OmegaChecks.InitPort.Alternatives.List.Sort by_constructive_rules keeping_private_names
port_alternative_proof List.MergeSort.Internal.mergeSort_eq_mergeSortTR₂ from OmegaChecks.InitPort.Alternatives.List.Sort by_constructive_rules keeping_private_names
port_alternative_definition List.MergeSort.Internal.mergeTR from OmegaChecks.InitPort.Alternatives.List.Sort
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
port_defeq_tags
