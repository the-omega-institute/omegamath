module
public import Init.Data.BitVec.Bitblast
public import OmegaInit.Data.BitVec.Lemmas

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (BitVec.aandRec.congr_simp BitVec.aandRec.eq_1 BitVec.adcb.eq_1 BitVec.carry.eq_1 BitVec.extractAndExtendAux.match_1 BitVec.extractAndExtendBit.eq_1 BitVec.getElem_sdiv.match_1 BitVec.mulRec.eq_1 BitVec.mulRec.eq_2 BitVec.mulRec.match_1 BitVec.resRec.congr_simp BitVec.resRec.match_1 BitVec.resRec.match_3 BitVec.shiftLeftRec.eq_1 BitVec.shiftLeftRec.eq_2 BitVec.sshiftRightRec.eq_1 BitVec.sshiftRightRec.eq_2 BitVec.uppcRec.congr_simp BitVec.uppcRec.eq_1 BitVec.uppcRec.eq_2 BitVec.uppcRec.match_1 BitVec.ushiftRightRec.eq_1 BitVec.ushiftRightRec.eq_2)
end Omega
namespace Omega.BitVec
export _root_.BitVec (aandRec adcb carry extractAndExtendBit msb_intMin_umod_neg_of_msb_true msb_neg_umod_neg_of_msb_true_of_msb_true msb_umod_of_le_of_ne_zero_of_le mulRec mulRec_succ_eq ne_zero_of_msb_true resRec shiftLeftRec sshiftRightRec sshiftRightRec_zero_eq toInt_dvd_toInt_iff toInt_dvd_toInt_iff_of_msb_false_msb_true toInt_dvd_toInt_iff_of_msb_true_msb_false toInt_eq_neg_toNat_neg_of_msb_true toInt_sdiv toInt_smod toInt_srem toInt_sub_neg_umod toInt_umod_neg_add uppcRec ushiftRightRec usubOverflow_eq)
end Omega.BitVec
namespace Omega.Bool
export _root_.Bool (atLeastTwo)
end Omega.Bool
