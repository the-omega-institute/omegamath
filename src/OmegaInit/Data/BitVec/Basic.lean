module
public import Init.Data.BitVec.Basic
public import OmegaInit.Data.BitVec.BasicAux
public import OmegaInit.Data.Bool
public import OmegaInit.Data.Int.Bitwise.Basic
public import OmegaInit.Data.Int.DivMod.Basic
public import OmegaInit.Data.Repr
public import OmegaInit.Data.ToString.Basic
public import OmegaInit.Data.UInt.BasicAux
public import OmegaInit.GetElem
public meta import OmegaInit.Meta.Defs
public meta import OmegaInit.Prelude
public import OmegaInit.WF

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (BitVec.cast.congr_simp BitVec.flattenList.match_1 BitVec.hash.eq_def BitVec.ofBoolListBE.match_1 BitVec.pow.match_1 BitVec.replicate.match_1 BitVec.reverse.match_1 BitVec.sdiv.match_1)
end Omega
namespace Omega.BitVec
export _root_.BitVec (abs add_eq allOnes and and_eq append append_eq append_ofBool cast cast_cast cast_eq cast_ofNat clz clzAuxRec concat cons cpop cpopNatRec ctz eq_nil extractLsb extractLsb' fill flattenList getElem_eq_testBit_toNat getLsb getLsb? getLsb?_eq_getElem? getLsbD getLsbD_eq_getElem getLsb_eq_getElem getMsb getMsb? getMsbD hash instAndOp instComplement instDiv instGetElemNatBoolLt instHAppendHAddNat instHShiftLeft instHShiftLeftNat instHShiftRight instHShiftRightNat instHashable instInhabited instIntCast instMax instMin instMod instMul instNatCast instNeg instOrOp instPowNat instRepr instSubsingletonOfNatNat instToString instXorOp intMax intMin msb mul mul_eq natCast_eq_ofNat neg negOverflow neg_eq nil not not_eq ofBool ofBoolListBE ofBoolListLE ofBool_append ofBool_false ofBool_true ofInt ofNat_eq_ofNat or or_eq pow replicate repr reverse rotateLeft rotateLeftAux rotateRight rotateRightAux saddOverflow sdiv sdivOverflow setWidth setWidth' shiftConcat shiftLeft shiftLeftZeroExtend shiftLeft_eq signExtend sle slt smod smtSDiv smtUDiv smulOverflow srem sshiftRight sshiftRight' ssubOverflow sub_eq toHex toInt truncate twoPow uaddOverflow udiv udiv_eq ule ult umod umod_eq umulOverflow unexpandBitVecOfNat unexpandBitVecOfNatLt ushiftRight ushiftRight_eq usubOverflow xor xor_eq zero zeroExtend zero_eq «term__#'__» «term__#__»)
end Omega.BitVec
namespace Omega.BitVec
attribute [scoped term_parser] _root_.BitVec.«term__#'__»
end Omega.BitVec
