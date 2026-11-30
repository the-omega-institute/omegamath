/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
import OmegaInit.Omega
public import OmegaInit.Data.Range.Polymorphic.Int
public import OmegaInit.Data.Range.Polymorphic.Iterators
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

port_direct_simp_rules

port_defeq_tags
