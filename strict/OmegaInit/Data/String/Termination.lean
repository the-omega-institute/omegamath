/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Markus Himmel
-/
module

prelude
public import OmegaInit.Data.String.Lemmas.Splits
public import OmegaInit.Data.String.FindPos
import OmegaInit.Data.Option.Lemmas
import OmegaInit.Data.Nat.Basic
import OmegaInit.Omega
import OmegaInit.ByCases
import OmegaInit.Data.String.Lemmas.FindPos

port_alternative_proof String.Slice.Pos.wellFounded_gt from OmegaChecks.InitPort.Alternatives.StringSlice by_constructive_rules keeping_private_names
port_definition String.Slice.Pos.instWellFoundedRelation with_native_code keeping_private_names with_pinned_visibility
port_native_records String.Slice.Pos.Down
port_alternative_proof String.Slice.Pos.wellFounded_lt from OmegaChecks.InitPort.Alternatives.StringSlice by_constructive_rules keeping_private_names
port_proof String.Slice.Pos.instWellFoundedRelationDown._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition String.Slice.Pos.instWellFoundedRelationDown with_native_code keeping_private_names with_pinned_visibility
port_definition String.Slice.Pos.down with_native_code keeping_private_names with_pinned_visibility
port_proof String.Slice.Pos.inner_down by_constructive_rules keeping_private_names with_pinned_visibility
attribute [instance] Omega.String.Slice.Pos.instWellFoundedRelation
attribute [instance] Omega.String.Slice.Pos.instWellFoundedRelationDown

port_definition String.Slice.Pos.remainingBytes with_native_code keeping_private_names with_pinned_visibility
port_definition String.Pos.remainingBytes with_native_code keeping_private_names with_pinned_visibility
port_proof String.Pos.remainingBytes_eq_byteDistance by_constructive_rules keeping_private_names with_pinned_visibility
port_proof String.Pos.remainingBytes_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof String.Pos.Splits.remainingBytes_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof String.Slice.Pos.remainingBytes_eq_byteDistance by_constructive_rules keeping_private_names with_pinned_visibility
port_proof String.Slice.Pos.remainingBytes_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration String.Slice.Pos.lt_iff_remainingBytes_lt._proof_1_3 using
  fun _p _q _ hq notIff => notIff (Omega.Iff.intro
    (fun lt => Omega.Nat.sub_lt_sub_left (Omega.Nat.lt_of_lt_of_le lt hq) lt)
    (fun lt => Omega.Nat.lt_of_not_le (fun reverse =>
      Omega.Nat.not_le_of_lt lt (Omega.Nat.sub_le_sub_left reverse _))))
port_private_declaration String.Slice.Pos.lt_iff_remainingBytes_lt._simp_1_1 by_reflexivity
port_private_declaration String.Slice.Pos.lt_iff_remainingBytes_lt._simp_1_2 by_reflexivity
port_proof String.Slice.Pos.lt_iff_remainingBytes_lt by_constructive_rules keeping_private_names with_pinned_visibility
port_proof String.Pos.remainingBytes_toSlice by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration String.Pos.lt_iff_remainingBytes_lt._simp_1_1 by_constructive_rules keeping_private_names
port_proof String.Pos.lt_iff_remainingBytes_lt by_constructive_rules keeping_private_names with_pinned_visibility

port_alternative_proof String.Pos.wellFounded_gt from OmegaChecks.InitPort.Alternatives.StringSlice by_constructive_rules keeping_private_names
port_definition String.Pos.instWellFoundedRelation with_native_code keeping_private_names with_pinned_visibility

port_proof String.Slice.Pos.next_induction by_constructive_rules keeping_private_names with_pinned_visibility
port_proof String.Slice.Pos.prev_induction by_constructive_rules keeping_private_names with_pinned_visibility
port_proof String.Pos.next_induction by_constructive_rules keeping_private_names with_pinned_visibility
port_native_records String.Pos.Down
port_definition String.Pos.down with_native_code keeping_private_names with_pinned_visibility
port_proof String.Pos.inner_down by_reflexivity with_pinned_visibility
port_alternative_proof String.Pos.wellFounded_lt from OmegaChecks.InitPort.Alternatives.StringSlice by_constructive_rules keeping_private_names
port_proof String.Pos.instWellFoundedRelationDown._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition String.Pos.instWellFoundedRelationDown with_native_code keeping_private_names with_pinned_visibility
port_proof String.Pos.prev_induction by_constructive_rules keeping_private_names with_pinned_visibility

attribute [instance] Omega.String.Pos.instWellFoundedRelation Omega.String.Pos.instWellFoundedRelationDown

/- Open constructor proposition equalities at their pinned types.
String.Pos.Down.mk.injEq, String.Slice.Pos.Down.mk.injEq.
The strict .inj declarations have the pinned types. Both implications of each listed equality are
checked by hasStrictConstructorIff. -/
