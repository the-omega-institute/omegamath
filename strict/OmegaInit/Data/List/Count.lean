/-
Copyright (c) 2014 Parikshit Khanna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Parikshit Khanna, Jeremy Avigad, Leonardo de Moura, Floris van Doorn, Mario Carneiro
-/
module
prelude
public import OmegaInit.Core
public import OmegaInit.Data.List.Basic
public import OmegaInit.Data.Option.Basic
public import OmegaInit.Data.Zero
public import OmegaInit.GetElem
import OmegaInit.Data.BEq
import OmegaInit.Data.Bool
import OmegaInit.Data.List.Lemmas
import OmegaInit.Data.List.Sublist
import OmegaInit.Data.Nat.Lemmas
import OmegaInit.Data.Option.Lemmas
import OmegaInit.SimpLemmas

port_proof List.countP_nil by_constructive_casts
port_proof List.countP.go.eq_1 by_reflexivity
port_proof List.countP.go.eq_2 by_reflexivity
port_proof List.countP.eq_1 by_reflexivity
port_proof List.count.eq_1 by_reflexivity
port_proof List.countP.go.eq_def by_constructive_casts
port_proof List.countP_go_eq_add by_constructive_casts

port_proof List.countP_cons_of_pos by_constructive_casts
port_proof List.countP_cons_of_neg by_constructive_casts
port_proof List.countP_cons by_constructive_casts
port_proof List.countP_singleton by_constructive_casts
port_alternative_proof List.length_eq_countP_add_countP from OmegaChecks.InitPort.Alternatives.ListCount
port_proof List.countP_eq_length_filter by_constructive_casts
port_proof List.countP_le_length by_constructive_casts
port_proof List.countP_append by_constructive_casts
port_proof List.countP_pos_iff by_constructive_casts
port_proof List.one_le_countP_iff by_constructive_casts
port_alternative_proof List.countP_eq_zero from OmegaChecks.InitPort.Alternatives.ListCount
port_proof Std.Internal.List.countP_eq_zero_of_forall by_constructive_casts
port_proof Std.Internal.List.not_of_countP_eq_zero_of_mem by_constructive_casts
port_proof List.countP_eq_length by_constructive_casts
port_alternative_proof List.countP_replicate from OmegaChecks.InitPort.Alternatives.ListCount
port_proof List.boole_getElem_le_countP by_constructive_casts
port_alternative_proof List.Sublist.countP_le from OmegaChecks.InitPort.Alternatives.ListCount
port_proof List.IsPrefix.countP_le by_constructive_casts
port_proof List.IsSuffix.countP_le by_constructive_casts
port_proof List.IsInfix.countP_le by_constructive_casts
port_proof List.countP_tail_le by_constructive_casts
port_proof List.countP_filter by_constructive_casts
port_definition List.countP_map._f by_constructive_casts
port_proof List.countP_map by_constructive_casts
port_proof List.length_filterMap_eq_countP by_constructive_casts
port_alternative_proof List.countP_filterMap from OmegaChecks.InitPort.Alternatives.ListCount
port_alternative_proof List.countP_flatten from OmegaChecks.InitPort.Alternatives.ListCount
port_alternative_proof List.countP_flatMap from OmegaChecks.InitPort.Alternatives.ListCount
port_proof List.countP_reverse by_constructive_casts
port_proof List.countP_mono_left by_constructive_casts
port_proof List.countP_congr by_constructive_casts
port_proof List.count_nil by_constructive_casts
port_proof List.count_cons by_constructive_casts
port_proof List.count_eq_countP by_constructive_casts
port_proof List.count_eq_countP' by_reflexivity
port_proof List.count_eq_length_filter by_constructive_casts
port_proof List.count_tail by_constructive_casts
port_proof List.count_le_length by_constructive_casts
port_proof List.Sublist.count_le by_constructive_casts
port_proof List.IsPrefix.count_le by_constructive_casts
port_proof List.IsSuffix.count_le by_constructive_casts
port_proof List.IsInfix.count_le by_constructive_casts
port_proof List.count_tail_le by_constructive_casts
port_proof List.count_le_count_cons by_constructive_casts
port_proof List.count_singleton by_constructive_casts
port_proof List.count_append by_constructive_casts
port_alternative_proof List.count_flatten from OmegaChecks.InitPort.Alternatives.ListCount
port_proof List.count_reverse by_constructive_casts
port_proof List.boole_getElem_le_count by_constructive_casts
port_proof List.count_cons_self by_constructive_casts
port_proof List.count_cons_of_ne by_constructive_casts
port_proof List.count_singleton_self by_constructive_casts
port_proof List.count_concat_self by_constructive_casts
port_proof List.count_pos_iff by_constructive_casts
port_proof List.one_le_count_iff by_constructive_casts
port_proof List.count_eq_zero_of_not_mem by_constructive_casts
port_proof List.not_mem_of_count_eq_zero by_constructive_casts
port_proof List.count_eq_zero by_constructive_casts
port_proof List.count_eq_length by_constructive_casts
port_proof List.count_replicate_self by_constructive_casts
port_proof List.count_replicate by_constructive_casts
port_proof List.filter_beq by_constructive_casts
port_alternative_proof List.filter_eq from OmegaChecks.InitPort.Alternatives.ListCount
port_proof List.replicate_sublist_iff by_constructive_casts
port_proof List.replicate_count_eq_of_count_eq_length by_constructive_casts
port_alternative_proof List.count_filter from OmegaChecks.InitPort.Alternatives.ListCount
port_proof List.count_le_count_map by_constructive_casts
port_alternative_proof List.count_filterMap from OmegaChecks.InitPort.Alternatives.ListCount
port_alternative_proof List.count_flatMap from OmegaChecks.InitPort.Alternatives.ListCount
port_alternative_proof List.count_erase from OmegaChecks.InitPort.Alternatives.ListCount
port_alternative_proof List.count_erase_self from OmegaChecks.InitPort.Alternatives.ListCount
port_alternative_proof List.count_erase_of_ne from OmegaChecks.InitPort.Alternatives.ListCount

namespace Omega.List

public abbrev count_erase._f {α : Type u} [BEq α] [LawfulBEq α] {a b : α} (x : List α)
    (_ : List.below (motive := fun xs => Eq (count a (List.erase xs b))
      (Nat.sub (count a xs) (@ite Nat (Eq (BEq.beq b a) Bool.true)
        (Omega.instDecidableEqBool _ _) 1 0))) x) :=
  count_erase (a := a) (b := b) (l := x)

end Omega.List

/- Open at the original function types: List.countP_eq_length_filter',
List.countP_true and List.countP_false. Their pointwise counting identities
follow from List.countP_eq_length_filter.

The following public simp helpers ask for equality of propositions. Their
corresponding iff statements are available above. The original equalities
remain open: List.countP_eq_length._simp_1, List.countP_eq_zero._simp_1,
List.countP_pos_iff._simp_1, List.count_pos_iff._simp_1,
List.one_le_countP_iff._simp_1 and List.one_le_count_iff._simp_1. -/
