/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Range.Polymorphic.Int
public import OmegaInit.Data.List.BasicAux
public import OmegaInit.Data.Range.Polymorphic.Iterators
import OmegaInit.ByCases
import OmegaInit.Data.Array.Bootstrap
import OmegaInit.Data.Array.Lemmas
import OmegaInit.Data.Option.Lemmas
import OmegaInit.Data.Range.Polymorphic.Lemmas
import OmegaInit.Omega
import OmegaInit.Data.Int.Order
import OmegaInit.Data.Int.Lemmas

port_proof Std.PRange.Int.succ?_eq by_reflexivity
port_proof Std.PRange.Int.succMany?_eq by_reflexivity
port_proof Std.PRange.Int.succ_eq by_reflexivity
port_proof Std.PRange.Int.succMany_eq by_reflexivity

port_proof Int.size_rcc by_reflexivity

namespace Omega.Int
private theorem halfOpenSize {a b : Int} :
    Eq (Nat.sub ((b.add 1).sub a).toNat 1) (b.sub a).toNat :=
  (Int.pred_toNat _).symm.trans (congrArg Int.toNat
    ((congrArg (fun z : Int => z.sub 1) (Int.add_right_comm b 1 a.neg)).trans
      (Int.add_sub_cancel (b.sub a) 1)))

private theorem lowerOpenSize {a b : Int} :
    Eq ((b.add 1).sub (a.add 1)).toNat (b.sub a).toNat :=
  congrArg Int.toNat (Int.add_sub_add_right b 1 a)

private theorem openSize {a b : Int} :
    Eq (Nat.sub ((b.add 1).sub (a.add 1)).toNat 1) ((b.sub a).sub 1).toNat :=
  (congrArg (fun n => Nat.sub n 1) (lowerOpenSize (a := a) (b := b))).trans (Int.pred_toNat _).symm
end Omega.Int

port_proof Int.size_rco using Omega.Int.halfOpenSize
port_proof Int.size_roc using Omega.Int.lowerOpenSize
port_proof Int.size_roo using Omega.Int.openSize

/- The pinned lookup flags are coerced to propositions. For each open equation below,
the first specialization forces (true = true) = Nat.le 1 1 and the second forces
(false = true) = Nat.le 2 1. In each case the two propositions have different
inductive heads. A proof by reflexivity fails at both inputs. RangeIndex proves
the exact reflection condition next to each name. Its ltReflectionIffBlt and
leReflectionIffBle identify the conditions with the public Nat.blt_eq and Nat.ble_eq.
Every natural length occurs even for integer endpoints. Arguments follow the pinned binder order.

Int.isSome_getElem?_toList_rco_eq  (0 1 0), (0 1 1)  LTReflection
Int.isSome_getElem?_toList_roc_eq  (0 1 0), (0 1 1)  LTReflection
Int.isSome_getElem?_toList_rcc_eq  (0 0 0), (0 0 1)  LTReflection
Int.isSome_getElem?_toList_roo_eq  (0 2 0), (0 2 1)  LTReflection
Int.isNone_getElem?_toList_rco_eq  (0 1 1), (0 2 1)  LEReflection
Int.isNone_getElem?_toList_roc_eq  (0 1 1), (0 2 1)  LEReflection
Int.isNone_getElem?_toList_rcc_eq  (0 0 1), (0 1 1)  LEReflection
Int.isNone_getElem?_toList_roo_eq  (0 2 1), (0 3 1)  LEReflection
Int.isSome_getElem?_toArray_rco_eq  (0 1 0), (0 1 1)  LTReflection
Int.isSome_getElem?_toArray_roc_eq  (0 1 0), (0 1 1)  LTReflection
Int.isSome_getElem?_toArray_rcc_eq  (0 0 0), (0 0 1)  LTReflection
Int.isSome_getElem?_toArray_roo_eq  (0 2 0), (0 2 1)  LTReflection
Int.isNone_getElem?_toArray_rco_eq  (0 1 1), (0 2 1)  LEReflection
Int.isNone_getElem?_toArray_roc_eq  (0 1 1), (0 2 1)  LEReflection
Int.isNone_getElem?_toArray_rcc_eq  (0 0 1), (0 1 1)  LEReflection
Int.isNone_getElem?_toArray_roo_eq  (0 2 1), (0 3 1)  LEReflection
-/

port_private_declaration Int.induct_rcc_left._proof_1_2 by_constructive_rules keeping_private_names
port_private_declaration Int.induct_rcc_left._proof_1_3 by_constructive_rules keeping_private_names
port_private_declaration Int.induct_rcc_left._proof_1_1 by_constructive_rules keeping_private_names
port_proof Int.induct_rcc_left by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Int.induct_rco_left._proof_1_3 by_constructive_rules keeping_private_names
port_private_declaration Int.induct_rco_left._proof_1_2 by_constructive_rules keeping_private_names
port_private_declaration Int.induct_rco_left._proof_1_1 by_constructive_rules keeping_private_names
port_proof Int.induct_rco_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.induct_roc_left by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Int.induct_roo_left._proof_1_3 by_constructive_rules keeping_private_names
port_private_declaration Int.induct_roo_left._proof_1_2 by_constructive_rules keeping_private_names
port_private_declaration Int.induct_roo_left._proof_1_1 by_constructive_rules keeping_private_names
port_proof Int.induct_roo_left by_constructive_rules keeping_private_names with_pinned_visibility

port_private_declaration Int.induct_rcc_right._proof_1_4 by_constructive_rules keeping_private_names
port_private_declaration Int.induct_rcc_right._proof_1_1 by_constructive_rules keeping_private_names
port_private_declaration Int.induct_rcc_right._proof_1_3 by_constructive_rules keeping_private_names
port_private_declaration Int.induct_rcc_right._proof_1_2 by_constructive_rules keeping_private_names
port_proof Int.induct_rcc_right by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Int.induct_rco_right._proof_1_1 by_constructive_rules keeping_private_names
port_private_declaration Int.induct_rco_right._proof_1_2 by_constructive_rules keeping_private_names
port_private_declaration Int.induct_rco_right._proof_1_3 by_constructive_rules keeping_private_names
port_private_declaration Int.induct_rco_right._proof_1_4 by_constructive_rules keeping_private_names
port_proof Int.induct_rco_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.induct_roc_right by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Int.induct_roo_right._proof_1_2 by_constructive_rules keeping_private_names
port_private_declaration Int.induct_roo_right._proof_1_4 by_constructive_rules keeping_private_names
port_private_declaration Int.induct_roo_right._proof_1_1 by_constructive_rules keeping_private_names
port_private_declaration Int.induct_roo_right._proof_1_3 by_constructive_rules keeping_private_names
port_proof Int.induct_roo_right by_constructive_rules keeping_private_names with_pinned_visibility



port_private_finite_proof Int.getElem?_toList_rco._proof_1_1
port_proof Int.getElem?_toList_rco by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.getElem?_toList_rco_eq_some_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.toList_roo_eq_toList_rco by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.getElem?_toList_roo_eq_some_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.getElem?_toList_roo_eq_some by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.getD_toList_roo_eq_add by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.getElem!_toList_rco by_constructive_rules keeping_private_names with_pinned_visibility
port_finite_proof Int.getElem!_toList_rco_ne_zero_iff from OmegaChecks.InitPort.Alternatives.Range.ListSize with_pinned_visibility
port_proof Int.getElem?_toList_roo by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.getElem!_toList_roo by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.getElem!_toList_roo_eq_add by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.getElem?_toList_rco_eq_none_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Int.getElem?_toList_roo_eq_none_iff from OmegaChecks.InitPort.Alternatives.Range.ListSize by_constructive_rules keeping_private_names
port_proof Int.getElem_toList_rco by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.getElem_toList_roo by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.toArray_rco_eq_empty_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.toArray_rco_eq_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.toArray_rco_eq_ite by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.toArray_rco_eq_if by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.toList_rco_eq_nil_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_private_finite_proof Int.toArray_rco_eq_singleton_iff._proof_1_1
port_private_declaration Int.toArray_rco_eq_singleton_iff._proof_1_2 by_constructive_rules keeping_private_names
port_proof Int.toArray_rco_eq_singleton_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.toArray_rco_eq_singleton by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.toArray_rco_ne_empty_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Int.toList_rco_succ_succ from OmegaChecks.InitPort.Alternatives.Range.ListSize by_constructive_rules keeping_private_names
port_proof Int.toList_rco_succ_right_eq_cons_map by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Int.toArray_rco_succ_right_eq_append_map from OmegaChecks.InitPort.Alternatives.Range.ListSize by_constructive_rules keeping_private_names
port_alternative_proof Int.toArray_rco_succ_succ from OmegaChecks.InitPort.Alternatives.Range.ListSize by_constructive_rules keeping_private_names
port_proof Int.toArray_roo_eq_toArray_rco by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.toArray_roo_eq_ite by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.toArray_roo_eq_if by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.toArray_roo_eq_nil_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.toArray_roo_eq_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_private_finite_proof Int.toList_roo_eq_singleton_iff._proof_1_1
port_proof Int.toList_rco_eq_cons_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.toList_roo_eq_singleton_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Int.toArray_roo_eq_singleton_iff from OmegaChecks.InitPort.Alternatives.Range.ListSize by_constructive_rules keeping_private_names
port_proof Int.toArray_roo_eq_singleton by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.toArray_roo_ne_nil_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.toList_roo_succ_right_eq_cons_map by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Int.toArray_roo_succ_right_eq_append_map from OmegaChecks.InitPort.Alternatives.Range.ListSize by_constructive_rules keeping_private_names
port_proof Int.toList_roo_succ_succ by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Int.toArray_roo_succ_succ from OmegaChecks.InitPort.Alternatives.Range.ListSize by_constructive_rules keeping_private_names
port_proof Int.toList_rco_eq_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.toList_rco_eq_ite by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.toList_rco_eq_if by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.toList_rco_eq_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_private_finite_proof Int.toList_rco_eq_singleton_iff._proof_1_1
port_private_declaration Int.toList_rco_eq_singleton_iff._proof_1_2 by_constructive_rules keeping_private_names
port_proof Int.toList_rco_eq_singleton_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.toList_rco_eq_singleton by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.toList_rco_ne_nil_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.toList_roo_eq_cons_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.toList_roo_eq_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.toList_roo_eq_ite by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.toList_roo_eq_if by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.toList_roo_eq_nil_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.toList_roo_eq_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Int.toList_roo_eq_singleton._proof_1_1 by_constructive_rules keeping_private_names
port_proof Int.toList_roo_eq_singleton by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.toList_roo_ne_nil_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.toList_toArray_rcc by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.toList_toArray_rco by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.toList_toArray_roc by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.toList_toArray_roo by_constructive_rules keeping_private_names with_pinned_visibility
port_finite_proof Int.zero_ne_getElem!_toList_roo_iff from OmegaChecks.InitPort.Alternatives.Range.ListSize with_pinned_visibility

port_direct_simp_rules

port_defeq_tags
