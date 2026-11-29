module
public import Init.Data.SInt.Lemmas
public import OmegaInit.Data.BitVec.Lemmas
public import OmegaInit.Data.Int.Order
public import OmegaInit.Data.SInt.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (ISize.maxValue.eq_1 ISize.minValue.eq_1 ISize.toInt.eq_1 ISize.toInt.inj Int16.toInt.eq_1 Int16.toInt.inj Int32.toInt.eq_1 Int32.toInt.inj Int64.toInt.eq_1 Int64.toInt.inj Int8.toInt.eq_1 Int8.toInt.inj instLawfulOrderLTISize instLawfulOrderLTInt16 instLawfulOrderLTInt32 instLawfulOrderLTInt64 instLawfulOrderLTInt8)
end Omega
namespace Omega.ISize
export _root_.ISize (add_assoc add_comm add_left_neg add_mul add_zero eq_iff_toBitVec_eq instIsLinearOrder le_antisymm le_antisymm_iff le_iff_toBitVec_sle le_iff_toInt_le le_refl le_total le_trans lt_iff_toBitVec_slt lt_iff_toInt_lt max_def minValue_le_toInt min_def mul_add mul_assoc mul_comm mul_one mul_zero ne_iff_toBitVec_ne neg_mul not_le ofInt_add ofInt_eq_iff_bmod_eq_toInt ofInt_eq_ofNat ofInt_neg ofNat_add one_mul pow_succ pow_zero sub_eq_add_neg toBitVec_add toBitVec_div toBitVec_inj toBitVec_maxValue toBitVec_minValue toBitVec_mod toBitVec_mul toBitVec_neg toBitVec_ofInt toBitVec_ofNat toBitVec_ofNat' toBitVec_one toBitVec_sub toBitVec_toInt16 toBitVec_toInt32 toBitVec_toInt64 toBitVec_toInt8 toBitVec_toUSize toBitVec_zero toInt_add toInt_inj toInt_lt_two_pow_numBits toInt_maxValue toInt_minValue toInt_neg toInt_ofInt toInt_ofInt_of_le toInt_ofInt_of_two_pow_numBits_le toInt_ofNat_of_lt toInt_toBitVec two_pow_numBits_le_toInt zero_mul)
end Omega.ISize
namespace Omega.Int16
export _root_.Int16 (add_assoc add_comm add_left_neg add_mul add_zero instIsLinearOrder le_antisymm le_antisymm_iff le_iff_toInt_le le_refl le_toInt le_total le_trans lt_iff_toInt_lt minValue_le_toInt mul_add mul_assoc mul_comm mul_one mul_zero neg_mul not_le ofInt_add ofInt_eq_iff_bmod_eq_toInt ofInt_eq_ofNat ofInt_neg ofNat_add one_mul pow_succ pow_zero sub_eq_add_neg toBitVec_add toBitVec_div toBitVec_inj toBitVec_minValue toBitVec_mod toBitVec_mul toBitVec_neg toBitVec_ofInt toBitVec_ofNat toBitVec_ofNat' toBitVec_one toBitVec_sub toBitVec_toISize toBitVec_toInt32 toBitVec_toInt64 toBitVec_toInt8 toBitVec_toUInt16 toBitVec_zero toInt_add toInt_inj toInt_lt toInt_minValue toInt_neg toInt_ofInt toInt_toBitVec zero_mul)
end Omega.Int16
namespace Omega.Int32
export _root_.Int32 (add_assoc add_comm add_left_neg add_mul add_zero instIsLinearOrder le_antisymm le_antisymm_iff le_iff_toInt_le le_refl le_toInt le_total le_trans lt_iff_toInt_lt minValue_le_toInt mul_add mul_assoc mul_comm mul_one mul_zero neg_mul not_le ofInt_add ofInt_eq_iff_bmod_eq_toInt ofInt_eq_ofNat ofInt_neg ofNat_add one_mul pow_succ pow_zero sub_eq_add_neg toBitVec_add toBitVec_div toBitVec_inj toBitVec_minValue toBitVec_mod toBitVec_mul toBitVec_neg toBitVec_ofInt toBitVec_ofNat toBitVec_ofNat' toBitVec_one toBitVec_sub toBitVec_toISize toBitVec_toInt16 toBitVec_toInt64 toBitVec_toInt8 toBitVec_toUInt32 toBitVec_zero toInt_add toInt_inj toInt_lt toInt_minValue toInt_neg toInt_ofInt toInt_toBitVec zero_mul)
end Omega.Int32
namespace Omega.Int64
export _root_.Int64 (add_assoc add_comm add_left_neg add_mul add_zero instIsLinearOrder le_antisymm le_antisymm_iff le_iff_toInt_le le_refl le_toInt le_total le_trans lt_iff_toInt_lt minValue_le_toInt mul_add mul_assoc mul_comm mul_one mul_zero neg_mul not_le ofInt_add ofInt_eq_iff_bmod_eq_toInt ofInt_eq_ofNat ofInt_neg ofNat_add one_mul pow_succ pow_zero sub_eq_add_neg toBitVec_add toBitVec_div toBitVec_inj toBitVec_minValue toBitVec_mod toBitVec_mul toBitVec_neg toBitVec_ofInt toBitVec_ofNat toBitVec_ofNat' toBitVec_one toBitVec_sub toBitVec_toISize toBitVec_toInt16 toBitVec_toInt32 toBitVec_toInt8 toBitVec_toUInt64 toBitVec_zero toInt_add toInt_inj toInt_lt toInt_minValue toInt_neg toInt_ofInt toInt_toBitVec zero_mul)
end Omega.Int64
namespace Omega.Int8
export _root_.Int8 (add_assoc add_comm add_left_neg add_mul add_zero instIsLinearOrder le_antisymm le_antisymm_iff le_iff_toInt_le le_refl le_toInt le_total le_trans lt_iff_toInt_lt minValue_le_toInt mul_add mul_assoc mul_comm mul_one mul_zero neg_mul not_le ofInt_add ofInt_eq_iff_bmod_eq_toInt ofInt_eq_ofNat ofInt_neg ofNat_add one_mul pow_succ pow_zero sub_eq_add_neg toBitVec_add toBitVec_div toBitVec_inj toBitVec_mod toBitVec_mul toBitVec_neg toBitVec_ofInt toBitVec_ofNat toBitVec_ofNat' toBitVec_one toBitVec_sub toBitVec_toISize toBitVec_toInt16 toBitVec_toInt32 toBitVec_toInt64 toBitVec_toUInt8 toBitVec_zero toInt_add toInt_inj toInt_lt toInt_minValue toInt_neg toInt_ofInt toInt_toBitVec zero_mul)
end Omega.Int8
namespace Omega.UInt16
export _root_.UInt16 (toBitVec_toInt16)
end Omega.UInt16
namespace Omega.UInt32
export _root_.UInt32 (toBitVec_toInt32)
end Omega.UInt32
namespace Omega.UInt64
export _root_.UInt64 (toBitVec_toInt64)
end Omega.UInt64
namespace Omega.UInt8
export _root_.UInt8 (toBitVec_toInt8)
end Omega.UInt8
namespace Omega.USize
export _root_.USize (toBitVec_toISize)
end Omega.USize
