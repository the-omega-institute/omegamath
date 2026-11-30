/-
Copyright (c) 2014 Parikshit Khanna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Parikshit Khanna, Jeremy Avigad, Leonardo de Moura, Floris van Doorn, Mario Carneiro
-/
module
prelude
import OmegaInit.Data.Bool
import OmegaInit.PropLemmas
public import OmegaInit.Data.List.Basic
import OmegaInit.Data.List.Lemmas
public import OmegaInit.GetElem

port_proof List.drop_eq_getElem_cons by_constructive_casts
public theorem Omega.List.drop_of_length_le {α : Type u} {i : Omega.Nat} {l : Omega.List α}
    (h : Omega.Nat.le l.length i) : Omega.Eq (Omega.List.drop i l) Omega.List.nil :=
  Omega.List.drop_eq_nil_of_le h

public theorem Omega.List.drop_length {α : Type u} {l : Omega.List α} :
    Omega.Eq (Omega.List.drop l.length l) Omega.List.nil :=
  Omega.List.drop_of_length_le (Omega.Nat.le_refl l.length)

port_private_declaration List.length_drop.match_1_1 keeping_private_names
port_definition List.length_drop._f by_constructive_casts with_pinned_visibility
port_proof List.length_drop by_constructive_casts
port_private_declaration List.take_append_drop.match_1_1 keeping_private_names
port_definition List.take_append_drop._f by_constructive_casts with_pinned_visibility
port_proof List.take_append_drop by_constructive_casts
port_proof List.take_of_length_le by_constructive_casts
port_proof List.take_length by_constructive_casts

port_private_declaration List.drop_left.match_1_1 by_constructive_rules
port_proof List.drop_left._f by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.drop_left by_constructive_rules keeping_private_names with_pinned_visibility

port_private_declaration List.take_drop.match_1_1 by_constructive_rules keeping_private_names
port_proof List.take_drop._f by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.take_drop by_constructive_rules keeping_private_names with_pinned_visibility

port_proof List.splitAt.eq_1 by_reflexivity with_pinned_visibility
port_proof List.splitAt_eq by_constructive_rules with_pinned_visibility

port_private_declaration List.take_left.match_1_1 by_constructive_rules keeping_private_names
port_definition List.take_left._f with_native_code keeping_private_names with_pinned_visibility
port_proof List.take_left by_constructive_rules keeping_private_names with_pinned_visibility

port_private_declaration List.drop_drop.match_1_1 by_constructive_rules keeping_private_names
port_definition List.drop_drop._f by_constructive_casts with_pinned_visibility
port_proof List.drop_drop by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.drop_one.match_1_1 by_constructive_rules keeping_private_names
port_proof List.drop_one by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.drop_add_one_eq_tail_drop by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.drop_eq_nil_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.takeWhile_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.takeWhile_cons_of_pos by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.takeWhile_append_of_pos by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.takeWhile_cons_of_neg by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.take_concat_get by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.take_append_getElem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.take_succ_eq_append_getElem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getElem?_take_of_lt by_constructive_rules keeping_private_names with_pinned_visibility

port_private_declaration List.take_eq_nil_of_eq_nil.match_1_1 by_constructive_rules keeping_private_names
port_proof List.take_eq_nil_of_eq_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.ne_nil_of_take_ne_nil by_constructive_rules keeping_private_names with_pinned_visibility

port_defeq_tags
