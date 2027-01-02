/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaInit.Data.Array.Basic
import OmegaInit.Data.List.Nat.BEq
import OmegaInit.Data.Bool
import OmegaInit.Data.BEq
public import OmegaInit.Data.Nat.Lemmas

port_alternative_proof Array.isEqv_iff_rel from OmegaChecks.InitPort.Alternatives.VectorNested
port_alternative_proof Array.isEqv_eq_decide from OmegaChecks.InitPort.Alternatives.Compare
port_alternative_proof Array.beq_eq_decide from OmegaChecks.InitPort.Alternatives.Compare
port_alternative_proof Array.beq_toList from OmegaChecks.InitPort.Alternatives.Compare

namespace Omega.List

private theorem isEqvArrayOfList {α : Type u} {r : α → α → Bool} [BEq α] (xs ys : List α) :
    Eq (xs.toArray.isEqv ys.toArray r) (xs.isEqv ys r) :=
  (Array.isEqv_eq_decide xs.toArray ys.toArray r).trans List.isEqv_eq_decide.symm

end Omega.List

port_proof List.isEqv_toArray using Omega.List.isEqvArrayOfList
port_proof Array.isEqv_toList by_constructive_rules keeping_private_names with_pinned_visibility

port_proof Array.instDecidableEq._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Array.instDecidableEq.match_1 with_native_code keeping_private_names with_pinned_visibility
port_proof Array.instDecidableEqEmp._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Array.instDecidableEqEmp with_native_code keeping_private_names with_pinned_visibility

attribute [instance] Omega.Array.instDecidableEqEmp

port_private_declaration Array.rel_of_isEqvAux by_constructive_rules keeping_private_names
port_private_declaration Array.rel_of_isEqv by_constructive_rules keeping_private_names
port_private_declaration Array.eq_of_isEqv.match_1_1 by_constructive_rules keeping_private_names
port_proof Array.eq_of_isEqv by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Array.isEqvAux_self by_constructive_rules keeping_private_names
port_proof Array.isEqv_self by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.instDecidableEqImpl._proof_3 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Array.instDecidableEqImpl.match_1 with_native_code keeping_private_names with_pinned_visibility
port_definition Array.instDecidableEqImpl with_native_code keeping_private_names with_pinned_visibility
namespace Omega.Array
@[instance_reducible] public def instDecidableEq.{u} {α : Type u} [DecidableEq α] : DecidableEq (Array α) := instDecidableEqImpl
end Omega.Array

attribute [irreducible] Omega.Array.instDecidableEq
port_proof Array.isEqv_self_beq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.instReflBEq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.beq_toArray by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.instLawfulBEq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.isEqv.eq_1 by_constructive_rules exposing_proof keeping_private_names with_pinned_visibility
port_proof Array.isEqvAux.eq_1 by_constructive_rules exposing_proof keeping_private_names with_pinned_visibility
port_proof Array.isEqvAux.eq_2 by_constructive_rules exposing_proof keeping_private_names with_pinned_visibility
port_proof Array.isEqvAux.congr_simp by_constructive_rules keeping_private_names with_pinned_visibility

port_proof Array.isEmpty.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility

port_defeq_tags

port_direct_simp_rules

port_grind_pattern Array.isEqv_toList
port_grind_pattern Array.beq_toList
port_grind_pattern List.isEqv_toArray
port_grind_pattern List.beq_toArray
