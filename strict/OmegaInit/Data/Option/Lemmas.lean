/-
Copyright (c) 2017 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro
-/
module
prelude
public import OmegaInit.WF
import OmegaInit.Data.Bool
public import OmegaInit.Core
public import OmegaInit.Data.Option.Instances
import all OmegaInit.Data.Option.Basic
import OmegaInit.PropLemmas
import OmegaInit.SimpLemmas

/- The strict ports of `Option.guard_congr` and `Option.guard_comp` are open.
Guard congruence together with the flag observation `GuardTag` is equivalent to
extensionality for Boolean-valued functions. At equal universe levels, the two
original statements together are equivalent to naturality of guard under
predicate-preserving maps.

Option.map_id_fun and Option.map_id_fun' have the original type of Option.map_id.
Option.map_comp_map implies that mapping either path around a commuting square
gives equal functions. Given Option.map_id_fun, squares through the identity
recover the full map-comp-map law. Option.not_comp_isNone is equivalent, using
the strict Option.not_comp_isSome, to double negation preserving the complete
Option.isSome observation. All six original declarations remain open.
See OmegaChecks.InitBoundaries.OptionFunctions. -/
namespace Omega.Option

theorem all_false {α : Type u} {o : Option α} : Eq (Option.all (fun _ => Bool.false) o) (Option.isNone o) :=
  Option.casesOn (motive := fun x => Eq (Option.all (fun _ => Bool.false) x) (Option.isNone x))
    o Option.isNone_none.symm (fun a => (Option.isNone_some (a := a)).symm)

end Omega.Option
port_proof Option.all_map
port_proof Option.merge_none_right
port_proof Option.any_map
port_proof Option.any_true by_reflexivity
port_proof Option.bind_assoc
port_proof Option.bind_comm
port_proof Option.bind_fun_none
port_proof Option.bind_fun_some
port_proof Option.bind_id_eq_join by_reflexivity
port_proof Option.elim_none by_reflexivity
port_proof Option.elim_some by_reflexivity
port_proof Option.exists
port_proof Option.eq_none_or_eq_some
port_proof Option.ext
port_proof Option.ext_iff
port_proof Option.forall
port_proof Option.getD_map
port_proof Option.getD_of_ne_none
port_proof Option.isNone_bind
port_proof Option.isNone_or
port_proof Option.isSome_bind
port_proof Option.isSome_or
port_proof Option.map_eq_bind by_reflexivity
port_proof Option.map_or
port_proof Option.merge_none_left
port_proof Option.merge_some_some by_reflexivity
port_proof Option.none_or by_reflexivity
port_proof Option.orElse_eq_or by_reflexivity
port_proof Option.or_assoc
port_proof Option.or_eq_bif
port_proof Option.or_none
port_proof Option.or_eq_orElse by_reflexivity
port_proof Option.or_self
port_proof Option.or_some
port_proof Option.pmap_pred_congr
port_proof Option.some_or by_reflexivity
port_proof Option.toList_none by_reflexivity
port_proof Option.toList_some by_reflexivity
port_proof Function.comp.eq_1 by_reflexivity
port_proof Option.bind.eq_1 by_reflexivity
port_proof Option.bind.eq_2 by_reflexivity
port_proof Option.le.eq_1 by_reflexivity
port_proof Option.le.eq_2 by_reflexivity
port_proof Option.le.eq_3 by_reflexivity
port_proof Option.le.eq_4 by_reflexivity
port_proof Option.lt.eq_1 by_reflexivity
port_proof Option.lt.eq_2 by_reflexivity

port_proof Option.default_eq_none by_reflexivity
port_proof Option.not_isSome by_reflexivity
port_proof Option.not_comp_isSome by_reflexivity
port_proof Option.pure_def by_reflexivity
port_proof Option.pure_apply by_reflexivity
port_proof Option.bind_eq_bind by_reflexivity
port_proof Option.bind_apply by_reflexivity
port_proof Option.map_eq_map by_reflexivity
port_proof Option.map_apply by_reflexivity
port_proof Option.filter_none by_reflexivity
port_proof Option.filter_some by_reflexivity
port_proof Option.bind_guard by_reflexivity
port_proof Option.guard_false by_reflexivity
port_proof Option.guard_true by_reflexivity
port_proof Option.guard_def by_reflexivity
port_proof Option.guard_apply by_reflexivity
port_proof Option.guard_eq_ite by_reflexivity
port_proof Option.guard_eq_filter by_reflexivity
port_proof Option.toArray_some by_reflexivity
port_proof Option.toArray_none by_reflexivity
port_proof Option.orElse_eq_orElse by_reflexivity
port_proof Option.orElse_apply by_reflexivity
port_proof Option.none_beq_none by_reflexivity
port_proof Option.none_beq_some by_reflexivity
port_proof Option.some_beq_none by_reflexivity
port_proof Option.some_beq_some by_reflexivity
port_proof Option.isEqSome_eq_beq_some by_reflexivity
port_proof Option.some_lt_some by_reflexivity
port_proof Option.some_le_some by_reflexivity
port_proof Option.merge_max by_reflexivity
port_proof Option.map_ite by_finite_cases
port_proof Option.map_if by_finite_cases
port_proof Option.map_dite by_finite_cases
port_proof Option.map_dif by_finite_cases
port_proof Option.some_ne_none
port_proof Option.get_of_eq_some
port_proof Option.get_eq_getD
port_proof Option.get_congr
port_proof Option.isSome_of_eq_some
port_proof Option.eq_some_of_isSome
port_proof Option.isSome_of_isSome_bind
port_proof Option.isSome_apply_of_isSome_bind
port_proof Option.get_bind
port_proof Option.filter_some_pos
port_proof Option.filter_some_neg by_constructive_casts
port_proof Option.isSome_of_any
port_proof Option.none_lt_some
port_proof Option.none_le

port_proof Option.mem_some_self
port_proof Option.get_mem
port_proof Option.get_of_mem
port_proof Option.not_mem_none
port_proof Option.isSome_of_mem
port_proof Option.mem_map_of_mem

namespace Omega.Option

public theorem mem_some {α : Type u} {a b : α} : Iff (Membership.mem (some b) a) (Eq b a) :=
  some_inj

end Omega.Option

port_proof Option.mem_some_iff

port_proof Option.pbind_none by_reflexivity
port_proof Option.pbind_some by_reflexivity
port_proof Option.pelim_none by_reflexivity
port_proof Option.pelim_some by_reflexivity
port_proof Option.pfilter_none by_reflexivity
port_proof Option.pmap_none by_reflexivity
port_proof Option.pmap_some by_reflexivity
port_proof Option.map_pbind
port_proof Option.pbind_eq_bind
port_proof Option.pbind_map
port_proof Option.pbind_none'
port_proof Option.pbind_some'
port_proof Option.pelim_congr
port_proof Option.pelim_congr_left
port_proof Option.pelim_none'
port_proof Option.pelim_some'
port_proof Option.pmap_congr
port_proof Option.pmap_none'
port_proof Option.pmap_some'

/- The public types of Option.choice_eq_some and Option.choice_eq_default use Option.choice.
Both singleton laws are equivalent to returning some on inhabited subsingletons
(OptionSelector.eqSomeIff and eqDefaultIff). Preserving Option.isSome_choice
on every inhabited type yields Classical.choice by OptionSelector.fromSome. -/

port_proof Option.wellFounded_lt

namespace Omega.Option
private theorem mapNone {α : Type u} {x : Option α} {β : Type v} {f : α → β} :
    Iff (Eq (Option.map f x) none) (Eq x none) :=
  Option.casesOn (motive := fun t => Iff (Eq (Option.map f t) none) (Eq t none)) x
    (Iff.intro (fun _ => rfl) (fun _ => rfl))
    (fun v => Iff.intro (fun h => False.elim (Option.some_ne_none (f v) h))
      (fun h => False.elim (Option.some_ne_none v h)))
end Omega.Option
port_proof Option.map_eq_none_iff using Omega.Option.mapNone
port_proof Option.isSome_map by_constructive_casts

/- Option.choice_eq_none_iff_not_nonempty
The pinned law for Option.choice yields Classical.choice by OptionSelector.fromNoneEq. -/

/- Option.get!_choice
The pinned law for Option.choice yields Classical.choice by OptionSelector.fromGetBang. -/

/- Option.getD_choice
The pinned law for Option.choice yields Classical.choice by OptionSelector.fromGetD. -/

/- Option.isNone_choice_eq_false
The pinned law for Option.choice yields Classical.choice by OptionSelector.fromNoneFalse. -/

/- Option.isNone_choice_iff_not_nonempty
The pinned law for Option.choice yields Classical.choice by OptionSelector.fromNoneIff. -/

/- Option.isSome_choice_iff_nonempty
The pinned law for Option.choice yields Classical.choice by OptionSelector.fromSomeIff. -/

/- Classical.choice.congr_simp
The original endpoints use Classical.choice. Its type yields Classical.choice by
ChoiceOperands.fromChoice. -/

namespace Omega.Option
private theorem isSomeIffExists {α : Type u} {x : Option α} :
    Iff (Eq x.isSome Bool.true) (Exists fun a => Eq x (some a)) :=
  Option.casesOn (motive := fun x => Iff (Eq x.isSome Bool.true) (Exists fun a => Eq x (some a))) x
    (Iff.intro (fun h => Bool.noConfusion h)
      (fun h => Exists.elim h (fun _ ha => congrArg Option.isSome ha)))
    (fun a => Iff.intro (fun _ => Exists.intro a rfl) (fun _ => rfl))
port_proof Option.isSome_iff_exists using isSomeIffExists
end Omega.Option

port_proof Option.dite_none_right_eq_some by_constructive_rules keeping_private_names with_pinned_visibility

port_proof Option.map_eq_some_iff by_constructive_rules keeping_private_names with_pinned_visibility

port_proof Option.some_eq_dite_none_right by_constructive_rules keeping_private_names with_pinned_visibility

port_proof Option.map_map by_constructive_rules keeping_private_names with_pinned_visibility

port_proof Option.ite_none_right_eq_some by_constructive_rules keeping_private_names with_pinned_visibility

port_proof Option.map_inj_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.guard_eq_none_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.guard_eq_some_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.or_eq_some_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.map_id' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.isSome_dite by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.get_dite._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.get_dite by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.isSome_ite by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.get_ite by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Option.isNone_map by_constructive_rules keeping_private_names with_pinned_visibility

port_alternative_proof Option.pbind_congr from OmegaChecks.InitPort.Alternatives.Option by_constructive_rules keeping_private_names

port_proof Option.isSome_eq_false_iff by_constructive_rules keeping_private_names with_pinned_visibility

port_defeq_tags
