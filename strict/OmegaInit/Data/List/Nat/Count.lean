/-
Copyright (c) 2024 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

prelude
public import OmegaInit.GetElem
import OmegaInit.ByCases
import OmegaInit.Data.Bool
import OmegaInit.Data.List.Count
import OmegaInit.Data.List.Lemmas
import OmegaInit.Data.List.Sublist
import OmegaInit.Data.Nat.Lemmas
import OmegaInit.Data.Nat.MinMax
import OmegaInit.Omega

/- The four private simplifier statements below identify propositions by equality.
The pinned proofs use propext. The public theorems use constructive rewrites.
  List.countP_set._simp_1_1         (a + 1 < b + 1) = (a < b)
  List.countP_replace._simp_1_3     ((a == b) = false) = (a ≠ b)
  List.countP_replace._simp_1_4     (a ∈ b :: l) = (a = b ∨ a ∈ l)
  List.count_insert._simp_1_1       ((a == b) = true) = (a = b) -/
port_private_declaration List.Sublist.le_countP._proof_1_3 keeping_private_names
port_private_declaration List.Sublist.le_countP._proof_1_4 keeping_private_names
port_private_declaration List.Sublist.le_countP._proof_1_5 keeping_private_names
port_private_declaration List.Sublist.le_countP._proof_1_6 keeping_private_names
port_private_declaration List.Sublist.le_countP.match_1_1 keeping_private_names
port_private_declaration List.Sublist.le_countP.match_1_11 keeping_private_names
port_private_declaration List.countP_replace._proof_1_2 keeping_private_names
port_private_declaration List.countP_replace._proof_1_5 keeping_private_names
port_private_declaration List.countP_replace._proof_1_6 keeping_private_names
port_private_declaration List.countP_replace._proof_1_7 keeping_private_names
port_private_declaration List.countP_set._proof_1_2 keeping_private_names
port_private_declaration List.count_insert._proof_1_2 keeping_private_names
port_private_declaration List.filter.match_1.eq_1 keeping_private_names
port_private_declaration List.filter.match_1.eq_2 keeping_private_names
port_private_declaration List.filter.match_1.splitter keeping_private_names
port_private_declaration List.le_countP_tail._proof_1_1 keeping_private_names
port_proof List.Sublist.le_countP by_constructive_rules
port_proof List.countP_replace by_constructive_rules
port_proof List.countP_set by_constructive_rules
port_proof List.count_insert by_constructive_rules
port_proof List.IsInfix.le_countP by_constructive_rules
port_proof List.IsPrefix.le_countP by_constructive_rules
port_proof List.IsSuffix.le_countP by_constructive_rules
port_proof List.Sublist.le_count by_constructive_rules
port_alternative_proof List.count_replace from OmegaChecks.InitPort.Alternatives.ListNat
port_proof List.count_set by_constructive_rules
port_proof List.le_countP_tail by_constructive_rules
port_proof List.IsInfix.le_count by_constructive_rules
port_proof List.IsPrefix.le_count by_constructive_rules
port_proof List.IsSuffix.le_count by_constructive_rules
port_proof List.le_count_tail by_constructive_rules

port_grind_pattern List.countP_set
port_grind_pattern List.count_set
port_grind_pattern List.countP_replace
port_grind_pattern List.count_replace
port_grind_pattern List.count_insert
port_grind_pattern List.le_countP_tail
port_grind_pattern List.le_count_tail
