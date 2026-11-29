/-
Copyright (c) 2025 Lean FRO, LLC. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module
prelude
public import OmegaInit.Grind.Module.Basic
public import OmegaInit.Tactics
import OmegaInit.Data.Nat.Dvd
import OmegaInit.Data.Int.DivMod.Bootstrap
import OmegaInit.Data.Int.DivMod.Lemmas
import OmegaInit.Data.Int.Order
import OmegaInit.Data.Int.Pow
import OmegaInit.Data.Int.LemmasAux
import OmegaInit.Data.Nat.Lemmas

port_definition Lean.Grind.Semiring.ofNat_eq_natCast._autoParam
port_definition Lean.Grind.Ring.intCast_neg._autoParam
port_definition Lean.Grind.Semiring.nsmul_eq_natCast_mul._autoParam
port_definition Lean.Grind.Semiring.ofNat_succ._autoParam
port_definition Lean.Grind.CommSemiring.one_mul._autoParam
port_definition Lean.Grind.CommSemiring.right_distrib._autoParam
port_definition Lean.Grind.CommSemiring.mul_zero._autoParam
port_definition Lean.Grind.Ring.zsmul_natCast_eq_nsmul._autoParam
port_definition Lean.Grind.Ring.intCast_ofNat._autoParam

port_native_records Lean.Grind.Semiring, Lean.Grind.Ring, Lean.Grind.CommSemiring, Lean.Grind.CommRing
port_prop_record Lean.Grind.IsCharP
port_prop_record Lean.Grind.PowIdentity

attribute [instance] Omega.Lean.Grind.Semiring.toAdd Omega.Lean.Grind.Semiring.toMul
attribute [instance] Omega.Lean.Grind.Ring.toSemiring Omega.Lean.Grind.Ring.toNeg Omega.Lean.Grind.Ring.toSub
attribute [instance] Omega.Lean.Grind.CommSemiring.toSemiring
port_definition Lean.Grind.CommRing.toCommSemiring
attribute [instance] Omega.Lean.Grind.CommRing.toRing Omega.Lean.Grind.CommRing.toCommSemiring
attribute [instance 100] Omega.Lean.Grind.Semiring.toAdd Omega.Lean.Grind.Semiring.toMul Omega.Lean.Grind.Semiring.npow
attribute [instance 100] Omega.Lean.Grind.Ring.toNeg Omega.Lean.Grind.Ring.toSub Omega.Lean.Grind.Semiring.ofNat


port_private_declaration Lean.Grind.no_int_zero_divisors.match_1_1
port_definition Lean.Grind.CommRing.ctorIdx
port_definition Lean.Grind.CommRing.noConfusionType
port_definition Lean.Grind.CommRing.noConfusion
port_definition Lean.Grind.CommSemiring.ctorIdx
port_proof Lean.Grind.CommSemiring.mul_left_comm
port_proof Lean.Grind.CommSemiring.mul_pow by_constructive_casts
port_definition Lean.Grind.CommSemiring.noConfusionType
port_definition Lean.Grind.CommSemiring.noConfusion
port_proof Lean.Grind.Ring.intCast_natCast
port_proof Lean.Grind.Semiring.toNatModule._proof_1
port_proof Lean.Grind.Semiring.ofNat_add
port_proof Lean.Grind.Semiring.natCast_one
port_proof Lean.Grind.Semiring.toNatModule._proof_2
port_definition Lean.Grind.Semiring.toNatModule
port_proof Lean.Grind.Ring.intCast_zero
port_proof Lean.Grind.Semiring.natCast_add
port_proof Lean.Grind.Ring.intCast_natCast_add_one
port_proof Lean.Grind.Semiring.natCast_zero
port_proof Lean.Grind.Semiring.natCast_succ
port_proof Lean.Grind.Ring.toAddCommGroup._proof_3
port_proof Lean.Grind.Ring.toAddCommGroup._proof_2
port_proof Lean.Grind.Ring.toAddCommGroup._proof_1
port_definition Lean.Grind.Ring.toAddCommGroup
port_proof Lean.Grind.Ring.intCast_nat_add
port_private_declaration Lean.Grind.Ring.intCast_add.match_1_1
port_alternative_proof Lean.Grind.IsCharP.ofNat_eq_zero_iff from OmegaChecks.InitPort.Alternatives.GrindRing
port_private_declaration Lean.Grind.IsCharP.intCast_eq_zero_iff.match_1_1
port_proof Lean.Grind.IsCharP.natCast_ext_iff
port_proof Lean.Grind.IsCharP.natCast_emod by_constructive_casts
port_proof Lean.Grind.IsCharP.natCast_eq_iff_of_lt by_constructive_casts
port_proof Lean.Grind.IsCharP.natCast_eq_zero_iff
port_proof Lean.Grind.IsCharP.natCast_eq_zero_iff_of_lt by_constructive_casts
port_proof Lean.Grind.IsCharP.ofNat_ext
port_proof Lean.Grind.IsCharP.natCast_ext
port_proof Lean.Grind.IsCharP.ofNat_emod
port_proof Lean.Grind.IsCharP.ofNat_eq_iff_of_lt by_constructive_casts
port_proof Lean.Grind.IsCharP.ofNat_eq_zero_iff_of_lt by_constructive_casts
port_proof Lean.Grind.PowIdentity.pow
port_definition Lean.Grind.Ring.ctorIdx
port_proof Lean.Grind.Semiring.ofNat_mul by_constructive_casts
port_proof Lean.Grind.Semiring.natCast_mul
port_private_declaration Lean.Grind.Ring.intCast_mul_aux
port_private_declaration Lean.Grind.Ring.intCast_mul.match_1_1
port_proof Lean.Grind.Ring.intCast_one
port_proof Lean.Grind.Ring.intCast_neg_one
port_proof Lean.Grind.Semiring.natCast_mul_comm by_constructive_casts
port_proof Lean.Grind.Semiring.natCast_mul_left_comm by_constructive_casts
port_proof Lean.Grind.Ring.intCast_negSucc
port_definition Lean.Grind.Ring.noConfusionType
port_definition Lean.Grind.Ring.noConfusion
port_private_declaration Lean.Grind.Ring.zsmul_eq_intCast_mul.match_1_1
port_proof Lean.Grind.Ring.toIntModule._proof_1
port_proof Lean.Grind.Ring.toIntModule._proof_2
port_definition Lean.Grind.Semiring.ctorIdx
port_proof Lean.Grind.Semiring.natCast_eq_ofNat
port_proof Lean.Grind.Semiring.natCast_pow by_constructive_casts
port_definition Lean.Grind.Semiring.noConfusionType
port_definition Lean.Grind.Semiring.noConfusion
port_proof Lean.Grind.Semiring.nsmul_eq_ofNat_mul by_constructive_casts
port_proof Lean.Grind.Semiring.one_pow by_constructive_casts
port_proof Lean.Grind.Semiring.pow_add by_constructive_casts
port_proof Lean.Grind.Semiring.pow_add_congr
port_proof Lean.Grind.Semiring.pow_one
port_proof Lean.Grind.Semiring.pow_two
port_definition Lean.Grind.CommRing.mk.noConfusion
port_definition Lean.Grind.CommSemiring.mk.noConfusion
port_definition Lean.Grind.Ring.mk.noConfusion
port_definition Lean.Grind.Semiring.mk.noConfusion

attribute [instance] Omega.Lean.Grind.Semiring.toNatModule Omega.Lean.Grind.Ring.toAddCommGroup

port_alternative_proof Lean.Grind.Ring.intCast_eq_ofNat_of_nonneg from OmegaChecks.InitPort.Alternatives.GrindRing
port_alternative_proof Lean.Grind.Ring.intCast_eq_ofNat_of_nonpos from OmegaChecks.InitPort.Alternatives.GrindRing

port_alternative_proof Lean.Grind.Ring.neg_mul from OmegaChecks.InitPort.Alternatives.GrindRing
port_alternative_proof Lean.Grind.Ring.mul_neg from OmegaChecks.InitPort.Alternatives.GrindRing
port_alternative_proof Lean.Grind.Ring.neg_eq_neg_one_mul from OmegaChecks.InitPort.Alternatives.GrindRing
port_alternative_proof Lean.Grind.Ring.neg_eq_mul_neg_one from OmegaChecks.InitPort.Alternatives.GrindRing

port_proof Lean.Grind.Ring.intCast_mul
port_proof Lean.Grind.Ring.intCast_mul_comm
port_proof Lean.Grind.Ring.intCast_mul_left_comm
port_proof Lean.Grind.Ring.zsmul_eq_intCast_mul

port_alternative_proof Lean.Grind.no_int_zero_divisors from OmegaChecks.InitPort.Alternatives.GrindRing

port_alternative_proof Lean.Grind.Ring.intCast_nat_sub from OmegaChecks.InitPort.Alternatives.GrindRing

port_alternative_proof Lean.Grind.Ring.intCast_add from OmegaChecks.InitPort.Alternatives.GrindRing

port_proof Lean.Grind.Ring.intCast_sub
port_proof Lean.Grind.Ring.ofNat_sub
port_alternative_proof Lean.Grind.Ring.neg_ofNat_sub from OmegaChecks.InitPort.Alternatives.GrindRing
port_proof Lean.Grind.Ring.toIntModule._proof_3
port_definition Lean.Grind.Ring.toIntModule with_native_code
attribute [instance] Omega.Lean.Grind.Ring.toIntModule

port_alternative_proof Lean.Grind.IsCharP.intCast_eq_zero_iff from OmegaChecks.InitPort.Alternatives.GrindRing
port_alternative_proof Lean.Grind.IsCharP.intCast_emod from OmegaChecks.InitPort.Alternatives.GrindRing
port_proof Lean.Grind.IsCharP.intCast_ext_iff by_constructive_casts

port_alternative_definition Lean.Grind.IsCharP.mk' from OmegaChecks.InitPort.Alternatives.GrindField

port_proof Lean.Grind.Ring.intCast_pow by_constructive_casts
