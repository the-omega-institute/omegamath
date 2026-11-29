module
public import Init.Data.BitVec.Lemmas
public import OmegaInit.Data.BitVec.Basic
public import OmegaInit.Data.Order.Classes

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.BitVec
export _root_.BitVec (eq_of_toInt_eq extractLsb'_append_eq_right getLsbD_cons instIsLinearOrder le_antisymm le_def le_refl le_total le_trans le_two_mul_toInt lt_def not_le pos_iff_ne_zero setWidth_eq setWidth_succ sle_iff_toInt_le slt_iff_toInt_lt toNat_add toNat_and toNat_eq toNat_mul toNat_or toNat_pos toNat_shiftLeft toNat_sub toNat_udiv toNat_umod toNat_ushiftRight toNat_xor toNat_zero two_mul_toInt_lt)
end Omega.BitVec
