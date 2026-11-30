module
public import Init.Data.BitVec.Bitblast
public import OmegaInit.Data.BitVec.Folds
public import OmegaInit.Data.BitVec.Lemmas

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (BitVec.DivModArgs.mk.inj BitVec.DivModArgs.mk.noConfusion BitVec.DivModArgs.mk.sizeOf_spec BitVec.DivModState.init.eq_1 BitVec.DivModState.mk.inj BitVec.DivModState.mk.noConfusion BitVec.DivModState.mk.sizeOf_spec BitVec.aandRec.congr_simp BitVec.aandRec.eq_1 BitVec.adc.eq_1 BitVec.adcb.eq_1 BitVec.carry.eq_1 BitVec.cpopLayer.congr_simp BitVec.divSubtractShift.eq_1 BitVec.divSubtractShift.match_1 BitVec.extractAndExtendAux.congr_simp BitVec.extractAndExtendAux.match_1 BitVec.extractAndExtendBit.eq_1 BitVec.getElem_sdiv.match_1 BitVec.mulRec.eq_1 BitVec.mulRec.eq_2 BitVec.mulRec.eq_def BitVec.mulRec.match_1 BitVec.resRec.congr_simp BitVec.resRec.eq_def BitVec.resRec.match_1 BitVec.resRec.match_3 BitVec.shiftLeftRec.eq_1 BitVec.shiftLeftRec.eq_2 BitVec.shiftLeftRec.eq_def BitVec.sshiftRightRec.eq_1 BitVec.sshiftRightRec.eq_2 BitVec.sshiftRightRec.eq_def BitVec.uppcRec.congr_simp BitVec.uppcRec.eq_1 BitVec.uppcRec.eq_2 BitVec.uppcRec.eq_def BitVec.uppcRec.match_1 BitVec.ushiftRightRec.eq_1 BitVec.ushiftRightRec.eq_2 BitVec.ushiftRightRec.eq_def)
end Omega
namespace Omega.BitVec
export _root_.BitVec (DivModArgs DivModState aandRec adc adcb add_not_self add_sub_comm allOnes_sub_eq_not bit_not_eq_not bit_not_testBit carry carry_extractLsb'_eq_carry carry_width carry_zero cpopLayer cpopRec cpopTree divRec divRec_succ divRec_succ' divRec_zero divSubtractShift eq_iff_eq_of_inv extractAndExtend extractAndExtendAux extractAndExtendBit extractLsb'_add extractLsb'_mul getElem_add getElem_add_add_bool getElem_sdiv getElem_smod getElem_srem getElem_sub getElem_udiv getElem_umod getLsbD_add getLsbD_add_add_bool getLsbD_extractAndExtendBit getLsbD_sdiv getLsbD_smod getLsbD_srem getLsbD_sub getLsbD_udiv getLsbD_umod getMsbD_add getMsbD_sdiv getMsbD_smod getMsbD_srem getMsbD_sub getMsbD_udiv getMsbD_umod intMin_eq_neg_two_pow intMin_sdiv_neg_one lawful_divRec lawful_divSubtractShift msb_abs msb_intMin_umod_neg_of_msb_true msb_neg msb_neg_of_ne_intMin_of_ne_zero msb_neg_umod_neg_of_msb_true_of_msb_true msb_smod msb_srem msb_umod_of_le_of_ne_zero_of_le mulRec mulRec_succ_eq mulRec_zero_eq ne_intMin_of_lt_of_msb_false ne_zero_of_msb_true negOverflow_eq neg_sdiv neg_sle_zero neg_toInt_neg_umod_eq_of_msb_true_msb_true not_add_eq_not_neg not_add_one not_sub_eq_not_add not_sub_one_eq_not_add_one resRec sdiv_neg shiftLeftRec shiftLeftRec_succ shiftLeftRec_zero signExtend_neg_of_le signExtend_neg_of_ne_intMin srem_zero_of_dvd sshiftRightRec sshiftRightRec_succ_eq sshiftRightRec_zero_eq sub_add_comm toInt_bmod_cancel toInt_dvd_toInt_iff toInt_dvd_toInt_iff_of_msb_false_msb_true toInt_dvd_toInt_iff_of_msb_true_msb_false toInt_eq_neg_toNat_neg_of_msb_true toInt_eq_neg_toNat_neg_of_nonpos toInt_intMin_eq_bmod toInt_sdiv toInt_sdiv_of_ne_or_ne toInt_smod toInt_srem toInt_sub_neg_umod toInt_umod_neg_add udiv_eq_divRec udiv_eq_of_mul_add_toNat umod_eq_divRec umod_eq_of_mul_add_toNat uppcRec uppcRec_true_iff ushiftRightRec ushiftRightRec_succ ushiftRightRec_zero usubOverflow_eq wn_divRec)
end Omega.BitVec
namespace Omega.BitVec.DivModArgs
export _root_.BitVec.DivModArgs (casesOn ctorIdx d mk n noConfusion noConfusionType rec recOn)
end Omega.BitVec.DivModArgs
namespace Omega.BitVec.DivModState
export _root_.BitVec.DivModState (Lawful Poised casesOn ctorIdx init lawful_init mk noConfusion noConfusionType q r rec recOn toNat_shiftRight_sub_one_eq udiv_eq_of_lawful umod_eq_of_lawful wn wr wr_lt_w)
end Omega.BitVec.DivModState
namespace Omega.BitVec.DivModState.Lawful
export _root_.BitVec.DivModState.Lawful (casesOn hdPos hdiv hqWidth hrLtDivisor hrWidth hw hwrn mk rec recOn)
end Omega.BitVec.DivModState.Lawful
namespace Omega.BitVec.DivModState.Poised
export _root_.BitVec.DivModState.Poised (casesOn hwn_lt mk rec recOn toLawful)
end Omega.BitVec.DivModState.Poised
namespace Omega.Bool
export _root_.Bool (atLeastTwo atLeastTwo_false_left atLeastTwo_false_mid atLeastTwo_false_right atLeastTwo_true_left atLeastTwo_true_mid atLeastTwo_true_right)
end Omega.Bool
