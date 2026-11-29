module
public import Init.Data.BitVec.Bitblast
public import OmegaInit.Data.BitVec.Lemmas

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.BitVec
export _root_.BitVec (msb_neg_umod_neg_of_msb_true_of_msb_true msb_umod_of_le_of_ne_zero_of_le ne_zero_of_msb_true toInt_dvd_toInt_iff toInt_dvd_toInt_iff_of_msb_false_msb_true toInt_dvd_toInt_iff_of_msb_true_msb_false toInt_eq_neg_toNat_neg_of_msb_true toInt_sdiv toInt_smod toInt_srem toInt_sub_neg_umod toInt_umod_neg_add)
end Omega.BitVec
