/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Order.ClassesExtra
public import OmegaInit.Data.Order.Classes
public import OmegaInit.Data.Order.Ord
import OmegaInit.PropLemmas

port_definition LE.ofOrd with_native_code
port_definition LT.ofOrd with_native_code

namespace Omega.Std

public theorem isLE_compare {α : Type u} [Ord α] [LE α] [LawfulOrderOrd α] {a b : α} :
    Iff (Eq (Ordering.isLE (Ord.compare a b)) Bool.true) (LE.le a b) := LawfulOrderOrd.isLE_compare a b

public theorem isGE_compare {α : Type u} [Ord α] [LE α] [LawfulOrderOrd α] {a b : α} :
    Iff (Eq (Ordering.isGE (Ord.compare a b)) Bool.true) (LE.le b a) := LawfulOrderOrd.isGE_compare a b

end Omega.Std

port_definition DecidableLE.ofOrd.match_1 with_native_code
port_proof DecidableLE.ofOrd._proof_4 by_constructive_casts
port_proof DecidableLE.ofOrd._proof_6 by_constructive_casts
port_definition DecidableLE.ofOrd with_native_code
port_definition BEq.ofOrd with_native_code

port_alternative_proof Std.compare_eq_lt from OmegaChecks.InitPort.Alternatives.OrderPackages
port_alternative_proof Std.compare_eq_gt from OmegaChecks.InitPort.Alternatives.OrderPackages
namespace Omega.Std

public theorem compare_eq_eq {α : Type u} [Ord α] [BEq α] [LE α] [LawfulOrderOrd α] [LawfulOrderBEq α]
    {a b : α} : Iff (Eq (Ord.compare a b) Ordering.eq) (Eq (BEq.beq a b) Bool.true) :=
  Ordering.eq_eq_iff_isLE_and_isGE.trans
    ((and_congr (isLE_compare (a := a)) (isGE_compare (a := a))).trans
      (LawfulOrderBEq.beq_iff_le_and_ge a b).symm)

public theorem compare_ne_eq {α : Type u} [Ord α] [BEq α] [LE α] [LawfulOrderOrd α] [LawfulOrderBEq α]
    {a b : α} : Iff (Ne (Ord.compare a b) Ordering.eq) (Not (Eq (BEq.beq a b) Bool.true)) :=
  not_congr compare_eq_eq

public theorem compare_ne_eq_iff_ne {α : Type u} [Ord α] [LawfulEqOrd α] {a b : α} :
    Iff (Ne (Ord.compare a b) Ordering.eq) (Ne a b) :=
  not_congr LawfulEqOrd.compare_eq_iff_eq

end Omega.Std

port_proof DecidableLT.ofOrd._proof_2 by_constructive_casts
port_proof DecidableLT.ofOrd._proof_3 by_constructive_casts
port_definition DecidableLT.ofOrd with_native_code

namespace Omega.Std

public instance instLawfulOrderOrd_ofOrd (α : Type u) [Ord α] [OrientedOrd α] :
    letI := LE.ofOrd α
    LawfulOrderOrd α :=
  letI := LE.ofOrd α
  { isLE_compare := fun _ _ => Iff.rfl
    isGE_compare := fun a b => Iff.of_eq (congrArg (fun bit => Eq bit Bool.true)
      (OrientedCmp.isGE_eq_isLE (cmp := Ord.compare) (a := a) (b := b))) }

end Omega.Std

port_alternative_proof Std.instLawfulOrderLT_ofOrd from OmegaChecks.InitPort.Alternatives.OrderPackages
port_alternative_proof Std.instLawfulOrderBEq_ofOrd from OmegaChecks.InitPort.Alternatives.OrderPackages
attribute [instance] Omega.Std.instLawfulOrderLT_ofOrd Omega.Std.instLawfulOrderBEq_ofOrd
