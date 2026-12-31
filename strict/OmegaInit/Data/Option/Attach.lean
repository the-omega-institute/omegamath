/-
Copyright (c) 2024 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module
prelude
import OmegaInit.Data.Subtype.Basic
import OmegaInit.Data.Option.List
import OmegaInit.Data.Option.Array
import OmegaInit.Data.Bool
public import OmegaInit.Data.Array.Attach
public import OmegaInit.Data.Option.Lemmas

port_proof Option.attachWith._proof_1
port_definition Option.attachWith.match_1 with_native_code
port_definition Option.attachWith with_native_code
port_proof Option.attach._proof_1
port_definition Option.attach with_native_code
port_definition Option.unattach with_native_code
port_proof Option.attach_none by_reflexivity
port_proof Option.attach_some by_reflexivity
port_proof Option.attachWith_none by_reflexivity
port_proof Option.unattach.eq_1 by_reflexivity

port_proof Option.attachWith.congr_simp
port_proof Option.unattach_none
port_proof Option.unattach_some

namespace Omega.Option

public theorem attach_map_val {α : Type u} {β : Type v} (o : Option α) (f : α → β) :
    Eq (o.attach.map (fun i => f (Subtype.val i))) (o.map f) :=
  Option.casesOn (motive := fun x =>
    Eq (x.attach.map (fun (i : Subtype (fun a => Eq x (some a))) => f i.val)) (x.map f))
    o rfl (fun _ => rfl)

public theorem attach_map_subtype_val {α : Type u} (o : Option α) : Eq (o.attach.map Subtype.val) o :=
  Option.casesOn (motive := fun x => Eq (x.attach.map Subtype.val) x) o rfl (fun _ => rfl)

public theorem isSome_attach {α : Type u} (o : Option α) : Eq o.attach.isSome o.isSome :=
  Option.casesOn (motive := fun x => Eq x.attach.isSome x.isSome) o rfl (fun _ => rfl)

public theorem isNone_attach {α : Type u} (o : Option α) : Eq o.attach.isNone o.isNone :=
  Option.casesOn (motive := fun x => Eq x.attach.isNone x.isNone) o
    (isNone_none.trans isNone_none.symm) (fun _ => isNone_some.trans isNone_some.symm)

public theorem isSome_unattach {α : Type u} {p : α → Prop} {o : Option (Subtype p)} :
    Eq o.unattach.isSome o.isSome :=
  Option.casesOn (motive := fun x => Eq x.unattach.isSome x.isSome) o rfl (fun _ => rfl)

public theorem isNone_unattach {α : Type u} {p : α → Prop} {o : Option (Subtype p)} :
    Eq o.unattach.isNone o.isNone :=
  Option.casesOn (motive := fun x => Eq x.unattach.isNone x.isNone) o
    (isNone_none.trans isNone_none.symm) (fun _ => isNone_some.trans isNone_some.symm)

public theorem unattach_attach {α : Type u} (o : Option α) : Eq o.attach.unattach o :=
  attach_map_subtype_val o

public theorem attachWith_map_subtype_val {α : Type u} {p : α → Prop}
    (o : Option α) (H : ∀ a, Eq o (some a) → p a) : Eq ((o.attachWith p H).map Subtype.val) o :=
  Option.casesOn (motive := fun x => ∀ (hx : ∀ a, Eq x (some a) → p a),
    Eq ((x.attachWith p hx).map Subtype.val) x)
    o (fun _ => rfl) (fun _ _ => rfl) H

public theorem unattach_attachWith {α : Type u} {p : α → Prop}
    {o : Option α} {H : ∀ a, Eq o (some a) → p a} : Eq (o.attachWith p H).unattach o :=
  attachWith_map_subtype_val o H

public theorem isSome_attachWith {α : Type u} {p : α → Prop}
    (o : Option α) (H : ∀ a, Eq o (some a) → p a) : Eq (o.attachWith p H).isSome o.isSome :=
  Option.casesOn (motive := fun x => ∀ (hx : ∀ a, Eq x (some a) → p a),
    Eq (x.attachWith p hx).isSome x.isSome)
    o (fun _ => rfl) (fun _ _ => rfl) H

public theorem isNone_attachWith {α : Type u} {p : α → Prop}
    (o : Option α) (H : ∀ a, Eq o (some a) → p a) : Eq (o.attachWith p H).isNone o.isNone :=
  Option.casesOn (motive := fun x => ∀ (hx : ∀ a, Eq x (some a) → p a),
    Eq (x.attachWith p hx).isNone x.isNone)
    o (fun _ => isNone_none.trans isNone_none.symm) (fun _ _ => isNone_some.trans isNone_some.symm) H

end Omega.Option

/- `OptionT.instWeaklyLawfulMonadAttachOfLawfulMonad` requires equality of whole reader
functions after attaching and projecting an optional value. Projection agrees at every input.
`OptionT.instLawfulMonadAttachOfLawfulMonad` includes the same requirement and certifies every
returned value. Both instances have zero-axiom constructions for Option and Except, and when
the base bind preserves pointwise equal continuations. The arbitrary-monad cases remain open.
See `OmegaChecks.InitInventory.OptionTAttachment`. -/

port_proof Option.map_subtype by_constructive_rules keeping_private_names with_pinned_visibility

port_proof Option.toList.eq_1 by_constructive_rules exposing_proof keeping_private_names with_pinned_visibility
port_proof Option.toList.eq_2 by_constructive_rules exposing_proof keeping_private_names with_pinned_visibility

port_proof Option.all_attach by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.attachWith_some._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.all_attachWith by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.all_unattach by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.any_attach by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.any_attachWith by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.any_unattach by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.attachWith_congr by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.attachWith_eq_none_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.attachWith_eq_some_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.attach_guard._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.attachWith_guard by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Option.attachWith_map.match_1 with_native_code keeping_private_names with_pinned_visibility
port_proof Option.attachWith_map by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.attachWith_map_val by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.attachWith_some by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Option.attach_toList.match_1 with_native_code keeping_private_names with_pinned_visibility
port_definition Option.attach_bind.match_1 with_native_code keeping_private_names with_pinned_visibility
port_proof Option.attach_bind by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.attach_congr._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.attach_congr by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.attach_eq_none_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Option.attach_eq_some.match_1_1 by_constructive_rules keeping_private_names
port_proof Option.attach_eq_some by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.attach_eq_some_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.attach_filter._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Option.attach_filter from OmegaChecks.InitPort.Alternatives.Option by_constructive_rules keeping_private_names
port_proof Option.attach_guard by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.attach_map by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.attach_pfilter._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.attach_pfilter._proof_3 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.attach_pfilter by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.bind_attach by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.bind_subtype by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.filter_attach by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.filter_attachWith by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.instSubsingletonSubtypeEqSome by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.getD_attach by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.get!_attach by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.getD_attachWith._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.getD_attachWith by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.get_attach._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.get_attach._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.get_attach by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.get_attachWith._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.get_attachWith._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.get_attachWith by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.get_unattach._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.get_unattach by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Option.instMonadAttach with_native_code keeping_private_names with_pinned_visibility
port_proof Option.instLawfulMonadAttach by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.map_attachWith by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.map_attachWith_eq_pmap by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.map_attach_eq_attachWith by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.map_attach_eq_pmap by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.mem_attach by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.pbind_eq_bind_attach by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Option.toArray_pbind from OmegaChecks.InitPort.Alternatives.Option by_constructive_rules keeping_private_names
port_proof Option.toArray_pmap by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.toArray_unattach by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.toList_pbind by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.toList_pmap by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.toList_unattach by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.unattach_eq_none_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Option.unattach_eq_some_iff.match_1_1 by_constructive_rules keeping_private_names
port_proof Option.unattach_eq_some_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.unattach_filter by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.unattach_guard by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.unattach_merge by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.unattach_pfilter._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.unattach_pfilter by_constructive_rules keeping_private_names with_pinned_visibility

attribute [instance] Omega.Option.instSubsingletonSubtypeEqSome
attribute [instance] Omega.Option.instMonadAttach
attribute [instance] Omega.Option.instLawfulMonadAttach

port_direct_simp_rules

port_defeq_tags

port_grind_pattern Option.attach_none
port_grind_pattern Option.attachWith_none
port_grind_pattern Option.attach_some
port_grind_pattern Option.attachWith_some
port_grind_pattern Option.mem_attach
port_grind_pattern Option.isNone_attach
port_grind_pattern Option.isNone_attachWith
port_grind_pattern Option.isSome_attach
port_grind_pattern Option.isSome_attachWith
port_grind_pattern Option.get_attach
port_grind_pattern Option.getD_attach
port_grind_pattern Option.get!_attach
port_grind_pattern Option.get_attachWith
port_grind_pattern Option.getD_attachWith
port_grind_pattern Option.attach_map
port_grind_pattern Option.attachWith_map
port_grind_pattern Option.map_attach_eq_pmap
