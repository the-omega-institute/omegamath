/-
Copyright (c) 2025 Lean FRO, LLC. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module
prelude
public import OmegaInit.Grind.Ring.Basic
public import OmegaInit.Grind.Ordered.Module
import OmegaInit.Grind.Ordered.Order
import OmegaInit.Data.Order.Lemmas
import OmegaInit.Data.Int.Order
import OmegaInit.Data.Nat.Lemmas
import OmegaInit.Data.Nat.Order

port_native_records Lean.Grind.OrderedRing
attribute [instance] Omega.Lean.Grind.OrderedRing.toOrderedAdd

port_proof Lean.Grind.OrderedRing.neg_one_lt_zero by_constructive_casts
port_proof OfNat.ofNat.eq_1 by_reflexivity

public section
namespace Omega.OfNat.ofNat
export _root_.OfNat.ofNat (eq_1)
end Omega.OfNat.ofNat
end

port_proof Lean.Grind.OrderedRing.ofNat_nonneg by_constructive_casts
port_proof Lean.Grind.OrderedRing.le_of_natCast_le_natCast by_constructive_casts
port_proof Lean.Grind.OrderedRing.lt_of_natCast_lt_natCast by_constructive_casts
port_proof Lean.Grind.OrderedRing.mul_lt_mul_of_neg_left by_constructive_casts
port_proof Lean.Grind.OrderedRing.mul_lt_mul_of_neg_right by_constructive_casts
port_proof Lean.Grind.OrderedRing.mul_pos by_constructive_casts
port_alternative_proof Lean.Grind.OrderedRing.mul_neg_of_neg_of_pos from OmegaChecks.InitPort.Alternatives.GrindField
port_alternative_proof Lean.Grind.OrderedRing.mul_neg_of_pos_of_neg from OmegaChecks.InitPort.Alternatives.GrindField
port_proof Lean.Grind.OrderedRing.mul_pos_of_neg_of_neg by_constructive_casts
port_alternative_proof Lean.Grind.OrderedRing.mul_pos_iff from OmegaChecks.InitPort.Alternatives.GrindField
port_proof Lean.Grind.OrderedRing.natCast_le_natCast_of_le by_constructive_casts
port_proof Lean.Grind.OrderedRing.natCast_lt_natCast_of_lt by_constructive_casts
port_proof Lean.Grind.OrderedRing.natCast_nonneg by_constructive_casts
port_proof Lean.Grind.OrderedRing.pos_natCast_of_pos by_constructive_casts
port_alternative_proof Lean.Grind.OrderedRing.pos_intCast_of_pos from OmegaChecks.InitPort.Alternatives.GrindField
port_alternative_proof Lean.Grind.OrderedRing.neg_intCast_of_neg from OmegaChecks.InitPort.Alternatives.GrindField
port_alternative_proof Lean.Grind.OrderedRing.nonneg_intCast_of_nonneg from OmegaChecks.InitPort.Alternatives.GrindField
port_alternative_proof Lean.Grind.OrderedRing.nonpos_intCast_of_nonpos from OmegaChecks.InitPort.Alternatives.GrindField
port_alternative_proof Lean.Grind.OrderedRing.le_of_intCast_le_intCast from OmegaChecks.InitPort.Alternatives.GrindField
port_alternative_proof Lean.Grind.OrderedRing.lt_of_intCast_lt_intCast from OmegaChecks.InitPort.Alternatives.GrindField
port_proof Lean.Grind.OrderedRing.not_one_lt_zero by_constructive_casts
port_alternative_proof Lean.Grind.OrderedRing.sq_pos from OmegaChecks.InitPort.Alternatives.GrindField
port_proof Lean.Grind.OrderedRing.zero_le_one by_constructive_casts

port_alternative_proof Lean.Grind.OrderedRing.instIsCharPOfNatNatOfLawfulOrderLT from OmegaChecks.InitPort.Alternatives.GrindField
attribute [instance] Omega.Lean.Grind.OrderedRing.instIsCharPOfNatNatOfLawfulOrderLT

/- The following original weak inequalities would force ε² to be nonnegative
   in the root order on rational polynomials modulo ε³. The root has 0 ≤ ε
   and compares the quadratic coefficient in reverse order.
   Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left
   Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right
   Lean.Grind.OrderedRing.mul_le_mul_of_nonpos_left
   Lean.Grind.OrderedRing.mul_le_mul_of_nonpos_right
   Lean.Grind.OrderedRing.mul_nonneg
   Lean.Grind.OrderedRing.mul_nonneg_iff
   Lean.Grind.OrderedRing.mul_nonneg_of_nonpos_of_nonpos
   Lean.Grind.OrderedRing.mul_nonpos_of_nonneg_of_nonpos
   Lean.Grind.OrderedRing.mul_nonpos_of_nonpos_of_nonneg
   Lean.Grind.OrderedRing.sq_nonneg
   With propositional extensionality and quotient soundness, each original
   signature is equivalent to double-negation elimination. See the ring reductions in
   OmegaChecks.InitInventory.OrderedFieldModel. -/
