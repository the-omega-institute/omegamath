module
public import Init.Data.BitVec.Lemmas
public import OmegaInit.Data.BitVec.Basic
public import OmegaInit.Data.Order.Classes

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (BitVec.toInt.eq_1)
end Omega
namespace Omega.BitVec
export _root_.BitVec (allOnes_and and_allOnes and_zero eq_of_toInt_eq extractLsb'_append_eq_right getElem_allOnes getElem_and getElem_not getElem_or getElem_xor getElem_zero getLsbD_cons instIsLinearOrder le_antisymm le_def le_refl le_total le_trans le_two_mul_toInt lt_def not_def not_le not_zero or_zero pos_iff_ne_zero setWidth_eq setWidth_succ sle_iff_toInt_le slt_iff_toInt_lt sub_add_bmod_cancel toInt_add toInt_eq_toNat_bmod toInt_mul toInt_neg toInt_not toInt_ofInt toInt_shiftLeft toInt_sshiftRight toInt_sub toInt_zero toNat_add toNat_allOnes toNat_and toNat_eq toNat_mod_cancel toNat_mul toNat_not toNat_ofInt toNat_or toNat_pos toNat_shiftLeft toNat_sub toNat_udiv toNat_umod toNat_ushiftRight toNat_xor toNat_zero two_mul_toInt_lt xor_allOnes xor_self xor_zero zero_and zero_or zero_sub zero_xor)
end Omega.BitVec
