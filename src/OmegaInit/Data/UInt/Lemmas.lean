module
public import Init.Data.UInt.Lemmas
public import OmegaInit.Data.Nat.Div.Lemmas
public import OmegaInit.Data.UInt.Basic
public import OmegaInit.Data.UInt.BasicAux

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (UInt32.toNat.inj)
end Omega
namespace Omega.UInt16
export _root_.UInt16 (toBitVec_add toBitVec_div toBitVec_mod toBitVec_mul toBitVec_neg toBitVec_one toBitVec_sub toBitVec_toUInt32 toBitVec_toUInt64 toBitVec_toUInt8 toBitVec_toUSize toBitVec_zero toNat_lt toNat_lt_usizeSize toNat_mod_uSizeSize toNat_toBitVec toNat_toUSize)
end Omega.UInt16
namespace Omega.UInt32
export _root_.UInt32 (le_antisymm le_antisymm_iff le_iff_toNat_le le_refl le_total le_trans lt_asymm lt_iff_toNat_lt lt_irrefl lt_trans ne_of_lt not_le not_lt toBitVec_add toBitVec_div toBitVec_mod toBitVec_mul toBitVec_neg toBitVec_one toBitVec_sub toBitVec_toUInt16 toBitVec_toUInt64 toBitVec_toUInt8 toBitVec_toUSize toBitVec_zero toNat_add toNat_inj toNat_lt toNat_lt_usizeSize toNat_mod_uSizeSize toNat_ofNat toNat_ofNat' toNat_ofNatLT toNat_ofNat_of_lt toNat_ofNat_of_lt' toNat_toBitVec toNat_toUSize)
end Omega.UInt32
namespace Omega.UInt64
export _root_.UInt64 (toBitVec_add toBitVec_div toBitVec_mod toBitVec_mul toBitVec_neg toBitVec_one toBitVec_sub toBitVec_toUInt16 toBitVec_toUInt32 toBitVec_toUInt8 toBitVec_toUSize toBitVec_zero toNat_toBitVec toNat_toUSize)
end Omega.UInt64
namespace Omega.UInt8
export _root_.UInt8 (toBitVec_add toBitVec_div toBitVec_mod toBitVec_mul toBitVec_neg toBitVec_one toBitVec_sub toBitVec_toUInt16 toBitVec_toUInt32 toBitVec_toUInt64 toBitVec_toUSize toBitVec_zero toNat_lt toNat_lt_usizeSize toNat_mod_uSizeSize toNat_toBitVec toNat_toUSize)
end Omega.UInt8
namespace Omega.USize
export _root_.USize (toBitVec_add toBitVec_div toBitVec_mod toBitVec_mul toBitVec_neg toBitVec_one toBitVec_sub toBitVec_toUInt16 toBitVec_toUInt32 toBitVec_toUInt64 toBitVec_toUInt8 toBitVec_zero toNat_lt toNat_mod_uInt64Size toNat_toBitVec toNat_toUInt16 toNat_toUInt32 toNat_toUInt64 toNat_toUInt8)
end Omega.USize
