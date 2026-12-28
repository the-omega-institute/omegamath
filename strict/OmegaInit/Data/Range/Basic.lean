/-
Copyright (c) 2020 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import OmegaInit.Control.Basic
public meta import OmegaInit.Tactics
import OmegaInit.Data.Nat.Div.Lemmas
import OmegaInit.MetaTypes
import OmegaInit.WF
public import OmegaInit.SizeOf
import OmegaInit.Data.Nat.Basic

port_native_records Std.Legacy.Range
port_definition Std.Legacy.Range.ctorIdx with_native_code with_pinned_visibility
port_definition Std.Legacy.Range.noConfusionType
port_definition Std.Legacy.Range.noConfusion
port_definition Std.Legacy.Range.mk.noConfusion
port_definition Std.Legacy.Range._sizeOf_1 with_pinned_visibility
port_definition Std.Legacy.Range._sizeOf_inst with_pinned_visibility
port_proof Std.Legacy.Range.mk.sizeOf_spec by_reflexivity
port_proof Std.Legacy.Range.mk.inj by_constructive_casts

/- Std.Legacy.Range.mk.injEq equates constructor equality with equality of its fields.
The pinned proof uses propext. A zero-axiom proof of that proposition equality is open. -/

port_definition Std.Legacy.instMembershipNatRange with_native_code with_pinned_visibility
port_definition Std.Legacy.Range.size with_native_code with_pinned_visibility
port_proof Std.Legacy.Range.size.eq_1 by_reflexivity with_pinned_visibility
port_proof Membership.mem.upper by_constructive_casts
port_proof Membership.mem.lower by_constructive_casts
port_proof Membership.mem.step by_constructive_casts
port_proof Membership.get_elem_helper by_constructive_casts

@[noinline] private def rangeFix := @Omega.WellFounded.Nat.fix

port_private_declaration Std.Legacy.Range.forIn'._auto_1 keeping_private_names
port_private_declaration Std.Legacy.Range.forIn'.loop.match_1 keeping_private_names
port_private_declaration Std.Legacy.Range.forIn'._proof_1 by_constructive_rules keeping_private_names
port_private_declaration Std.Legacy.Range.forIn'._proof_4 using
  fun r h => h (Omega.Nat.le_refl r.start)
port_private_declaration Std.Legacy.Range.forIn'.loop._unary._proof_2 by_constructive_rules keeping_private_names
port_private_declaration Std.Legacy.Range.forIn'._proof_3 using
  fun r i h _ hn => hn (Omega.Nat.le_trans h (Omega.Nat.le_add_right i r.step))
port_private_declaration Std.Legacy.Range.forIn'.loop._unary._proof_1 by_constructive_rules keeping_private_names
port_private_declaration Std.Legacy.Range.forM.loop._proof_1 using
  fun _ _ h hs => Omega.Nat.sub_lt_sub_left h (Omega.Nat.lt_add_of_pos_right hs)
port_private_declaration Std.Legacy.Range.forIn'._proof_2 by_constructive_rules keeping_private_names
port_private_declaration Std.Legacy.Range.forIn'.loop._unary._proof_3 by_constructive_rules keeping_private_names
port_private_declaration Std.Legacy.Range.forM.loop keeping_private_names with_native_fix rangeFix
port_private_declaration Std.Legacy.Range.forIn'.loop._unary._proof_4 using
  fun _ _ _ _ _ h _ hs => Omega.Nat.sub_lt_sub_left h (Omega.Nat.lt_add_of_pos_right hs)
port_definition Std.Legacy.Range.forM with_native_code keeping_private_names with_pinned_visibility
port_private_declaration Std.Legacy.Range.forIn'.loop._unary keeping_private_names with_native_fix rangeFix
port_definition Std.Legacy.Range.instForMNatOfMonad with_native_code keeping_private_names with_pinned_visibility
port_private_declaration Std.Legacy.Range.forIn'.loop keeping_private_names
port_definition Std.Legacy.Range.forIn' with_native_code keeping_private_names with_pinned_visibility
port_definition Std.Legacy.Range.instForIn'NatInferInstanceMembershipOfMonad with_native_code keeping_private_names with_pinned_visibility
port_definition Std.Legacy.Range.«term[:_:_]» with_meta_code with_pinned_visibility
port_definition Std.Legacy.Range.«term[:_]» with_meta_code with_pinned_visibility
port_definition Std.Legacy.Range.«term[_:_:_]» with_meta_code with_pinned_visibility
port_definition Std.Legacy.Range.«term[_:_]» with_meta_code with_pinned_visibility
attribute [instance] Omega.Std.Legacy.Range._sizeOf_inst Omega.Std.Legacy.instMembershipNatRange
attribute [instance] Omega.Std.Legacy.Range.instForIn'NatInferInstanceMembershipOfMonad
attribute [instance] Omega.Std.Legacy.Range.instForMNatOfMonad

port_direct_simp_rules
port_simp_unfolding Std.Legacy.Range.size
port_grind_pattern Std.Legacy.Range.mk.sizeOf_spec
port_grind_pattern Std.Legacy.Range.size.eq_1

port_legacy_range_syntax
