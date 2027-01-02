/-
Copyright (c) 2024 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Hendrix, Wojciech Nawrocki, Leonardo de Moura, Mario Carneiro, Alex Keizer, Harun Khan, Abdalrhman M Mohamed, Siddharth Bhat
-/
module
prelude
public import OmegaInit.Data.Int.Bitwise.Basic
public import OmegaInit.Data.Bool
public import OmegaInit.Data.Int.DivMod.Basic
public import OmegaInit.WF
public meta import OmegaInit.Prelude
public meta import OmegaInit.Meta.Defs
public import OmegaInit.Data.BitVec.BasicAux
public import OmegaInit.Data.UInt.BasicAux
public import OmegaInit.Data.ToString.Basic
public import OmegaInit.Data.Repr
public import OmegaInit.GetElem
import OmegaInit.Data.Nat.Bitwise.Lemmas
import OmegaInit.Data.Nat.Lemmas
import OmegaInit.Data.Nat.Internal.Linear
import OmegaInit.Data.Int.Lemmas
import OmegaInit.Data.Int.Order
import OmegaInit.Data.Int.DivMod.Bootstrap

port_definition BitVec.instNatCast with_native_code with_pinned_visibility
attribute [instance] Omega.BitVec.instNatCast
port_proof BitVec.ofNat_eq_ofNat by_reflexivity
port_proof BitVec.natCast_eq_ofNat by_reflexivity
port_private_declaration BitVec.instSubsingletonOfNatNat.match_1 keeping_private_names
port_proof BitVec.instSubsingletonOfNatNat by_constructive_casts
attribute [instance] Omega.BitVec.instSubsingletonOfNatNat
port_definition BitVec.nil with_native_code with_pinned_visibility
port_proof BitVec.eq_nil by_constructive_casts
port_definition BitVec.zero with_native_code with_pinned_visibility
port_definition BitVec.instInhabited with_native_code with_pinned_visibility
attribute [instance] Omega.BitVec.instInhabited
port_proof BitVec.allOnes._proof_1 by_constructive_casts
port_definition BitVec.allOnes with_native_code with_pinned_visibility
port_definition BitVec.getLsb with_native_code with_pinned_visibility
port_definition BitVec.getLsb? with_native_code with_pinned_visibility
public theorem Omega.BitVec.getMsb._proof_2 {w : Nat} (i : Omega.Fin w) :
    Nat.lt (Nat.sub (Nat.sub w 1) i.val) w :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_one_lt_of_lt i.isLt)
port_definition BitVec.getMsb with_native_code with_pinned_visibility
port_definition BitVec.getMsb? with_native_code with_pinned_visibility
port_definition BitVec.getLsbD with_native_code with_pinned_visibility
port_definition BitVec.getMsbD with_native_code with_pinned_visibility
port_definition BitVec.msb with_native_code with_pinned_visibility
port_definition BitVec.instGetElemNatBoolLt with_native_code with_pinned_visibility
attribute [instance] Omega.BitVec.instGetElemNatBoolLt
public theorem Omega.BitVec.getLsb_eq_getElem._proof_1 {w : Nat} (i : Omega.Fin w) : Nat.lt i.val w := i.isLt
port_proof BitVec.getLsb_eq_getElem by_constructive_casts
port_proof BitVec.getLsb?_eq_getElem? by_constructive_casts
port_proof BitVec.getElem_eq_testBit_toNat by_reflexivity
port_proof BitVec.getLsbD_eq_getElem by_reflexivity
port_definition BitVec.toInt with_native_code with_pinned_visibility
port_proof BitVec.ofInt._proof_1 by_constructive_casts
port_definition BitVec.ofInt with_native_code with_pinned_visibility
port_definition BitVec.instIntCast with_native_code with_pinned_visibility
attribute [instance] Omega.BitVec.instIntCast
port_definition BitVec.«term__#__» with_meta_code with_pinned_visibility
port_definition BitVec.«term__#'__» with_meta_code with_pinned_visibility
port_definition BitVec.unexpandBitVecOfNat with_meta_code with_pinned_visibility
port_definition BitVec.unexpandBitVecOfNatLt with_meta_code with_pinned_visibility

port_definition BitVec.toHex with_native_code with_pinned_visibility
port_definition BitVec.repr with_native_code with_pinned_visibility
port_definition BitVec.instRepr with_native_code with_pinned_visibility
attribute [instance] Omega.BitVec.instRepr
port_definition BitVec.instToString with_native_code with_pinned_visibility
attribute [instance] Omega.BitVec.instToString
port_definition BitVec.neg with_native_code with_pinned_visibility
port_definition BitVec.instNeg with_native_code with_pinned_visibility
attribute [instance] Omega.BitVec.instNeg
port_definition BitVec.abs with_native_code with_pinned_visibility
port_definition BitVec.mul with_native_code with_pinned_visibility
port_definition BitVec.instMul with_native_code with_pinned_visibility
attribute [instance] Omega.BitVec.instMul
port_definition BitVec.pow.match_1 with_pinned_visibility
port_definition BitVec.pow._f with_pinned_visibility
port_definition BitVec.pow with_pinned_visibility
port_structural_code BitVec.pow on_arg 3
port_definition BitVec.instPowNat with_native_code with_pinned_visibility
attribute [instance] Omega.BitVec.instPowNat
port_proof BitVec.udiv._proof_1 by_constructive_casts
port_definition BitVec.udiv with_native_code with_pinned_visibility
port_definition BitVec.instDiv with_native_code with_pinned_visibility
attribute [instance] Omega.BitVec.instDiv
port_proof BitVec.umod._proof_1 by_constructive_casts
port_definition BitVec.umod with_native_code with_pinned_visibility
port_definition BitVec.instMod with_native_code with_pinned_visibility
attribute [instance] Omega.BitVec.instMod
port_definition BitVec.smtUDiv with_native_code with_pinned_visibility
port_definition BitVec.sdiv.match_1 with_pinned_visibility
port_definition BitVec.sdiv with_native_code with_pinned_visibility
port_definition BitVec.smtSDiv with_native_code with_pinned_visibility
port_definition BitVec.srem with_native_code with_pinned_visibility
port_definition BitVec.smod with_native_code with_pinned_visibility
port_definition BitVec.ofBool with_native_code with_pinned_visibility
port_proof BitVec.ofBool_false by_reflexivity
port_proof BitVec.ofBool_true by_reflexivity
port_definition BitVec.fill with_native_code with_pinned_visibility
port_definition BitVec.ult with_native_code with_pinned_visibility
port_definition BitVec.ule with_native_code with_pinned_visibility
port_definition BitVec.slt with_native_code with_pinned_visibility
port_definition BitVec.sle with_native_code with_pinned_visibility
port_proof BitVec.cast._proof_1 by_constructive_casts
port_definition BitVec.cast with_native_code with_pinned_visibility
port_proof BitVec.cast_ofNat by_constructive_casts
port_proof BitVec.cast_cast by_constructive_casts
port_proof BitVec.cast_eq by_reflexivity
port_definition BitVec.extractLsb' with_native_code with_pinned_visibility
port_definition BitVec.extractLsb with_native_code with_pinned_visibility
port_proof BitVec.setWidth'._proof_1 by_constructive_casts
port_definition BitVec.setWidth' with_native_code with_pinned_visibility
port_proof BitVec.shiftLeftZeroExtend._proof_1 by_constructive_casts
port_proof BitVec.shiftLeftZeroExtend._proof_2 by_constructive_casts
port_definition BitVec.shiftLeftZeroExtend with_native_code with_pinned_visibility
port_definition BitVec.setWidth with_native_code with_pinned_visibility
port_definition BitVec.zeroExtend with_native_code with_pinned_visibility
port_definition BitVec.truncate with_native_code with_pinned_visibility
port_definition BitVec.signExtend with_native_code with_pinned_visibility
port_proof BitVec.and._proof_1 by_constructive_casts
port_definition BitVec.and with_native_code with_pinned_visibility
port_definition BitVec.instAndOp with_native_code with_pinned_visibility
attribute [instance] Omega.BitVec.instAndOp
port_proof BitVec.or._proof_1 by_constructive_casts
port_definition BitVec.or with_native_code with_pinned_visibility
port_definition BitVec.instOrOp with_native_code with_pinned_visibility
attribute [instance] Omega.BitVec.instOrOp
port_proof BitVec.xor._proof_1 by_constructive_casts
port_definition BitVec.xor with_native_code with_pinned_visibility
port_definition BitVec.instXorOp with_native_code with_pinned_visibility
attribute [instance] Omega.BitVec.instXorOp
port_definition BitVec.not with_native_code with_pinned_visibility
port_definition BitVec.instComplement with_native_code with_pinned_visibility
attribute [instance] Omega.BitVec.instComplement
port_definition BitVec.shiftLeft with_native_code with_pinned_visibility
port_definition BitVec.instHShiftLeftNat with_native_code with_pinned_visibility
attribute [instance] Omega.BitVec.instHShiftLeftNat
port_private_declaration BitVec.ushiftRight.match_1 keeping_private_names
public theorem Omega.BitVec.ushiftRight._proof_3 {n : Nat} (x : Omega.BitVec n) (s : Nat) :
    Nat.lt (Nat.shiftRight x.toNat s) (Nat.pow 2 n) :=
  Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) x.isLt
port_definition BitVec.ushiftRight with_native_code with_pinned_visibility
port_definition BitVec.instHShiftRightNat with_native_code with_pinned_visibility
attribute [instance] Omega.BitVec.instHShiftRightNat
port_definition BitVec.sshiftRight with_native_code with_pinned_visibility
port_definition BitVec.instHShiftLeft with_native_code with_pinned_visibility
attribute [instance] Omega.BitVec.instHShiftLeft
port_definition BitVec.instHShiftRight with_native_code with_pinned_visibility
attribute [instance] Omega.BitVec.instHShiftRight
port_definition BitVec.sshiftRight' with_native_code with_pinned_visibility
port_definition BitVec.rotateLeftAux with_native_code with_pinned_visibility
port_definition BitVec.rotateLeft with_native_code with_pinned_visibility
port_definition BitVec.rotateRightAux with_native_code with_pinned_visibility
port_definition BitVec.rotateRight with_native_code with_pinned_visibility
port_definition BitVec.append with_native_code with_pinned_visibility
port_definition BitVec.instHAppendHAddNat with_native_code with_pinned_visibility
attribute [instance] Omega.BitVec.instHAppendHAddNat
port_definition BitVec.replicate.match_1 with_pinned_visibility
public theorem Omega.BitVec.replicate._proof_4 {w : Nat} (n : Nat) :
    Omega.Eq (Nat.add w (Nat.mul w n)) (Nat.mul w (Nat.add n 1)) :=
  (Nat.add_comm ..).trans (Nat.mul_succ w n).symm
port_definition BitVec.replicate._f with_pinned_visibility
port_definition BitVec.replicate with_pinned_visibility
port_structural_code BitVec.replicate on_arg 2
port_definition BitVec.flattenList.match_1 with_pinned_visibility
port_proof BitVec.flattenList._proof_3 by_constructive_casts
port_definition BitVec.flattenList._f with_pinned_visibility
port_definition BitVec.flattenList with_pinned_visibility
port_structural_code BitVec.flattenList on_arg 2 using
  fun {n} xs => Omega.List.casesOn (motive := fun ys => Omega.BitVec (Omega.Nat.mul n (Omega.List.length ys)))
    xs (Omega.BitVec.ofNat 0 0) (fun x rest =>
      Omega.BitVec.cast (Omega.BitVec.flattenList._proof_3 x rest) (Omega.BitVec.append x (Omega.BitVec.flattenList rest)))
port_definition BitVec.concat with_native_code with_pinned_visibility
port_definition BitVec.shiftConcat with_native_code with_pinned_visibility
port_proof BitVec.cons._proof_1 by_constructive_casts
port_definition BitVec.cons with_native_code with_pinned_visibility
port_proof BitVec.append_ofBool by_reflexivity
port_proof BitVec.ofBool_append by_constructive_casts
port_definition BitVec.twoPow with_native_code with_pinned_visibility
port_definition BitVec.intMin with_native_code with_pinned_visibility
port_definition BitVec.intMax with_native_code with_pinned_visibility
port_proof BitVec.append_eq by_reflexivity
port_proof BitVec.shiftLeft_eq by_reflexivity
port_proof BitVec.ushiftRight_eq by_reflexivity
port_proof BitVec.not_eq by_reflexivity
port_proof BitVec.and_eq by_reflexivity
port_proof BitVec.or_eq by_reflexivity
port_proof BitVec.xor_eq by_reflexivity
port_proof BitVec.neg_eq by_reflexivity
port_proof BitVec.add_eq by_reflexivity
port_proof BitVec.sub_eq by_reflexivity
port_proof BitVec.mul_eq by_reflexivity
port_proof BitVec.udiv_eq by_reflexivity
port_proof BitVec.umod_eq by_reflexivity
port_proof BitVec.zero_eq by_reflexivity
private theorem Omega.BitVec.hash.smallerWidth (n : Nat) :
    (bv : Omega.BitVec n) → (h : Omega.Not (Nat.le n 64)) → Nat.lt (Nat.sub n 64) n :=
  fun _ h => Nat.sub_lt (Nat.zero_lt_of_lt (Nat.lt_of_not_ge h)) (Nat.zero_lt_succ 63)

port_proof BitVec.hash._unary._proof_1 using Omega.BitVec.hash.smallerWidth
port_definition BitVec.hash._unary with_native_code with_pinned_visibility
port_definition BitVec.hash with_native_code with_pinned_visibility
port_private_declaration PSigma.casesOn._arg_pusher
port_proof BitVec.hash._unary.eq_def by_pointwise_recursion
port_proof BitVec.hash.eq_def by_constructive_casts
port_definition BitVec.instHashable with_native_code with_pinned_visibility
attribute [instance] Omega.BitVec.instHashable

port_definition BitVec.ofBoolListBE.match_1 with_pinned_visibility
port_definition BitVec.ofBoolListBE._f with_pinned_visibility
port_definition BitVec.ofBoolListBE with_pinned_visibility
port_structural_code BitVec.ofBoolListBE on_arg 1
port_definition BitVec.ofBoolListLE._f with_pinned_visibility
port_definition BitVec.ofBoolListLE with_pinned_visibility
port_structural_code BitVec.ofBoolListLE on_arg 1
port_definition BitVec.uaddOverflow with_native_code with_pinned_visibility
port_definition BitVec.saddOverflow with_native_code with_pinned_visibility
port_definition BitVec.usubOverflow with_native_code with_pinned_visibility
port_definition BitVec.ssubOverflow with_native_code with_pinned_visibility
port_definition BitVec.negOverflow with_native_code with_pinned_visibility
port_definition BitVec.sdivOverflow with_native_code with_pinned_visibility
port_definition BitVec.reverse.match_1 with_pinned_visibility
port_definition BitVec.reverse._f with_pinned_visibility
port_definition BitVec.reverse with_pinned_visibility
port_structural_code BitVec.reverse on_arg 1
port_definition BitVec.umulOverflow with_native_code with_pinned_visibility
port_definition BitVec.smulOverflow with_native_code with_pinned_visibility
port_definition BitVec.clzAuxRec._f with_pinned_visibility
port_definition BitVec.clzAuxRec with_pinned_visibility
port_structural_code BitVec.clzAuxRec on_arg 3
port_definition BitVec.clz with_native_code with_pinned_visibility
port_definition BitVec.ctz with_native_code with_pinned_visibility
port_definition BitVec.cpopNatRec._f with_pinned_visibility
port_definition BitVec.cpopNatRec with_pinned_visibility
port_structural_code BitVec.cpopNatRec on_arg 3
port_definition BitVec.cpop with_native_code with_pinned_visibility
port_definition BitVec.instMin with_native_code with_pinned_visibility
attribute [instance] Omega.BitVec.instMin
port_definition BitVec.instMax with_native_code with_pinned_visibility
attribute [instance] Omega.BitVec.instMax
port_proof BitVec.cast.congr_simp by_constructive_casts
port_congr_kinds BitVec.cast.congr_simp

attribute [term_parser] _root_.BitVec.«term__#__»
namespace Omega.BitVec
attribute [scoped term_parser] _root_.BitVec.«term__#'__»
end Omega.BitVec
attribute [macro BitVec.«term__#__»] OmegaChecks.InitCompiler.HostedBitVec.expandLiteral
attribute [macro BitVec.«term__#'__»] OmegaChecks.InitCompiler.HostedBitVec.expandBounded
attribute [app_unexpander Omega.BitVec.ofNat] _root_.BitVec.unexpandBitVecOfNat
attribute [app_unexpander Omega.BitVec.ofNatLT] _root_.BitVec.unexpandBitVecOfNatLt
