/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
import OmegaInit.Omega
public import OmegaInit.Data.Range.Polymorphic.Nat
public import OmegaInit.Data.Range.Polymorphic.Iterators

port_proof Std.PRange.Nat.succ?_eq by_reflexivity
port_proof Std.PRange.Nat.succMany?_eq by_reflexivity
port_proof Std.PRange.Nat.succ_eq by_reflexivity
port_proof Std.PRange.Nat.succMany_eq by_reflexivity

port_proof Nat.size_rcc by_reflexivity

namespace Omega.Nat
private theorem halfOpenSize {a b : Nat} :
    Eq (Nat.sub (Nat.sub b.succ a) 1) (Nat.sub b a) :=
  (Nat.sub_sub b.succ a 1).trans (Nat.succ_sub_succ b a)

private theorem openSize {a b : Nat} :
    Eq (Nat.sub (Nat.sub b.succ a.succ) 1) (Nat.sub (Nat.sub b a) 1) :=
  congrArg (fun s => Nat.sub s 1) (Nat.succ_sub_succ b a)

private theorem lowerOpenSize {a b : Nat} :
    Eq (Nat.sub b.succ a.succ) (Nat.sub b a) := Nat.succ_sub_succ b a
end Omega.Nat

port_proof Nat.size_rco using Omega.Nat.halfOpenSize
port_proof Nat.size_roc using Omega.Nat.lowerOpenSize
port_proof Nat.size_roo using Omega.Nat.openSize
port_proof Nat.size_ric by_reflexivity
port_proof Nat.size_rio by_reflexivity

public section
namespace Nat
export _root_.Omega.Nat (size_rcc size_rco size_roc size_roo size_ric size_rio)
end Nat

/- The pinned lookup flags are coerced to propositions. For each open equation below,
the first specialization forces (true = true) = Nat.le 1 1 and the second forces
(false = true) = Nat.le 2 1. In each case the two propositions have different
inductive heads. A proof by reflexivity fails at both inputs. RangeIndex proves
the exact reflection condition next to each name. LTReflection and LEReflection are
equivalent to the public Nat.blt_eq and Nat.ble_eq respectively. For LEPositiveRight,
adding the right-zero column gives precisely Nat.ble_eq. Arguments follow the pinned binder order.

Nat.isSome_getElem?_toList_rco_eq  (0 1 0), (0 1 1)  LTReflection
Nat.isSome_getElem?_toList_roc_eq  (0 1 0), (0 1 1)  LTReflection
Nat.isSome_getElem?_toList_roo_eq  (0 2 0), (0 2 1)  LTReflection
Nat.isSome_getElem?_toList_rcc_eq  (0 0 0), (0 0 1)  LTReflection
Nat.isSome_getElem?_toList_rio_eq  (1 0), (1 1)  LTReflection
Nat.isSome_getElem?_toList_ric_eq  (1 1), (1 2)  LEReflection
Nat.isNone_getElem?_toList_rco_eq  (0 1 1), (0 2 1)  LEReflection
Nat.isNone_getElem?_toList_roc_eq  (0 1 1), (0 2 1)  LEReflection
Nat.isNone_getElem?_toList_roo_eq  (0 1 0), (0 2 0)  LEPositiveRight
Nat.isNone_getElem?_toList_rcc_eq  (0 0 1), (0 1 1)  LTReflection
Nat.isNone_getElem?_toList_rio_eq  (1 1), (2 1)  LEReflection
Nat.isNone_getElem?_toList_ric_eq  (0 1), (1 1)  LTReflection
Nat.isSome_getElem?_toArray_rco_eq  (0 1 0), (0 1 1)  LTReflection
Nat.isSome_getElem?_toArray_roc_eq  (0 1 0), (0 1 1)  LTReflection
Nat.isSome_getElem?_toArray_roo_eq  (0 2 0), (0 2 1)  LTReflection
Nat.isSome_getElem?_toArray_rcc_eq  (0 0 0), (0 0 1)  LTReflection
Nat.isSome_getElem?_toArray_rio_eq  (1 0), (1 1)  LTReflection
Nat.isSome_getElem?_toArray_ric_eq  (1 1), (1 2)  LEReflection
Nat.isNone_getElem?_toArray_rco_eq  (0 1 1), (0 2 1)  LEReflection
Nat.isNone_getElem?_toArray_roc_eq  (0 1 1), (0 2 1)  LEReflection
Nat.isNone_getElem?_toArray_roo_eq  (0 1 0), (0 2 0)  LEPositiveRight
Nat.isNone_getElem?_toArray_rcc_eq  (0 0 1), (0 1 1)  LTReflection
Nat.isNone_getElem?_toArray_rio_eq  (1 1), (2 1)  LEReflection
Nat.isNone_getElem?_toArray_ric_eq  (0 1), (1 1)  LTReflection
-/

port_private_declaration Nat.induct_rcc_left._proof_1_1 by_constructive_rules keeping_private_names
port_private_declaration Nat.induct_rcc_left._proof_1_2 by_constructive_rules keeping_private_names
port_private_declaration Nat.induct_rcc_left._proof_1_3 by_constructive_rules keeping_private_names
port_proof Nat.induct_rcc_left by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Nat.induct_rcc_right.match_1_2 by_constructive_rules keeping_private_names
port_private_declaration Nat.induct_rcc_right._proof_1_6 by_constructive_rules keeping_private_names
port_private_declaration Nat.induct_rcc_right._proof_1_5 by_constructive_rules keeping_private_names
port_private_declaration Nat.induct_rcc_right._proof_1_1 by_constructive_rules keeping_private_names
port_private_declaration Nat.induct_rcc_right._proof_1_4 by_constructive_rules keeping_private_names
port_proof Nat.induct_rcc_right by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Nat.induct_rco_left._proof_1_3 by_constructive_rules keeping_private_names
port_private_declaration Nat.induct_rco_left._proof_1_2 by_constructive_rules keeping_private_names
port_private_declaration Nat.induct_rco_left._proof_1_1 by_constructive_rules keeping_private_names
port_proof Nat.induct_rco_left by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Nat.induct_rco_right._proof_1_3 by_constructive_rules keeping_private_names
port_private_declaration Nat.induct_rco_right._proof_1_1 by_constructive_rules keeping_private_names
port_private_declaration Nat.induct_rco_right._proof_1_4 by_constructive_rules keeping_private_names
port_private_declaration Nat.induct_rco_right._proof_1_2 by_constructive_rules keeping_private_names
port_proof Nat.induct_rco_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Nat.induct_roc_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Nat.induct_roc_right by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Nat.induct_roo_left._proof_1_2 by_constructive_rules keeping_private_names
port_private_declaration Nat.induct_roo_left._proof_1_1 by_constructive_rules keeping_private_names
port_private_declaration Nat.induct_roo_left._proof_1_3 by_constructive_rules keeping_private_names
port_proof Nat.induct_roo_left by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Nat.induct_roo_right._proof_1_3 by_constructive_rules keeping_private_names
port_private_declaration Nat.induct_roo_right._proof_1_1 by_constructive_rules keeping_private_names
port_private_declaration Nat.induct_roo_right._proof_1_4 by_constructive_rules keeping_private_names
port_private_declaration Nat.induct_roo_right._proof_1_2 by_constructive_rules keeping_private_names
port_proof Nat.induct_roo_right by_constructive_rules keeping_private_names with_pinned_visibility

public section
namespace Nat
export _root_.Omega.Nat (induct_rcc_left induct_rcc_right)
export _root_.Omega.Nat (induct_rco_left induct_rco_right)
export _root_.Omega.Nat (induct_roc_left induct_roc_right)
export _root_.Omega.Nat (induct_roo_left induct_roo_right)
end Nat
