/-
Copyright (c) 2019 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Leonardo de Moura
-/
module
prelude
import OmegaInit.Data.Nat.Internal.Linear
public import OmegaInit.Data.List.Basic
public import OmegaInit.GetElem
import OmegaInit.Data.Nat.Basic

port_alternative_proof List.getElem_append_left from OmegaChecks.InitPort.Alternatives.VectorNested

namespace Omega.List
private theorem appendRightBound {α : Type u} {as bs : List α} {i : Nat}
    (le : Nat.le as.length i) {lt : Nat.lt i (as.append bs).length} :
    Nat.lt (Nat.sub i as.length) bs.length :=
  Nat.sub_lt_left_of_lt_add le (Eq.mp (congrArg (Nat.lt i) length_append) lt)
end Omega.List

port_proof List.getElem_append_right._proof_1 using Omega.List.appendRightBound
port_alternative_proof List.getElem_append_right from OmegaChecks.InitPort.Alternatives.VectorNested

port_proof List.get.eq_2 by_reflexivity
port_proof List.get.eq_def by_constructive_casts

port_definition List.getD with_native_code by_constructive_casts with_pinned_visibility

port_private_declaration List.lex_trichotomous.match_1_1 by_constructive_rules
port_proof List.lex_trichotomous._f by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.lex_trichotomous by_constructive_rules keeping_private_names with_pinned_visibility

/- Open. List.append_cancel_left_eq and List.append_cancel_right_eq equate
the equality propositions before and after cancellation. ContainerEquality.leftIff
and rightIff reduce the exact original types to cancellation of a single common
head or last element, respectively. -/

port_proof List.append_cancel_left by_constructive_rules keeping_private_names with_pinned_visibility

port_alternative_proof List.append_cancel_right from OmegaChecks.InitPort.Alternatives.ListSublist by_constructive_rules keeping_private_names

port_private_declaration List.sizeOf_get.match_1_1 keeping_private_names
port_alternative_definition List.sizeOf_get._f from OmegaChecks.InitPort.Alternatives.ArrayAttachments
port_proof List.sizeOf_get by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.sizeOf_lt_of_mem from OmegaChecks.InitPort.Alternatives.ArrayAttachments

port_proof List.getLast!._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition List.getLast!.match_1 with_native_code keeping_private_names with_pinned_visibility
port_definition List.getLast! with_native_code keeping_private_names with_pinned_visibility

port_definition List.head! with_native_code keeping_private_names with_pinned_visibility
port_definition List.tail! with_native_code keeping_private_names with_pinned_visibility
port_proof List.tail!_cons by_constructive_rules keeping_private_names with_pinned_visibility
