module
public import Init.Data.SInt.Lemmas
public import OmegaInit.Data.BitVec.Lemmas
public import OmegaInit.Data.Int.Order
public import OmegaInit.Data.SInt.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.ISize
export _root_.ISize (toBitVec_add toBitVec_div toBitVec_mod toBitVec_mul toBitVec_neg toBitVec_ofNat toBitVec_one toBitVec_sub toBitVec_toInt16 toBitVec_toInt32 toBitVec_toInt64 toBitVec_toInt8 toBitVec_toUSize toBitVec_zero)
end Omega.ISize
namespace Omega.Int16
export _root_.Int16 (toBitVec_add toBitVec_div toBitVec_mod toBitVec_mul toBitVec_neg toBitVec_ofNat toBitVec_one toBitVec_sub toBitVec_toISize toBitVec_toInt32 toBitVec_toInt64 toBitVec_toInt8 toBitVec_toUInt16 toBitVec_zero)
end Omega.Int16
namespace Omega.Int32
export _root_.Int32 (toBitVec_add toBitVec_div toBitVec_mod toBitVec_mul toBitVec_neg toBitVec_ofNat toBitVec_one toBitVec_sub toBitVec_toISize toBitVec_toInt16 toBitVec_toInt64 toBitVec_toInt8 toBitVec_toUInt32 toBitVec_zero)
end Omega.Int32
namespace Omega.Int64
export _root_.Int64 (toBitVec_add toBitVec_div toBitVec_mod toBitVec_mul toBitVec_neg toBitVec_ofNat toBitVec_one toBitVec_sub toBitVec_toISize toBitVec_toInt16 toBitVec_toInt32 toBitVec_toInt8 toBitVec_toUInt64 toBitVec_zero)
end Omega.Int64
namespace Omega.Int8
export _root_.Int8 (toBitVec_add toBitVec_div toBitVec_mod toBitVec_mul toBitVec_neg toBitVec_ofNat toBitVec_one toBitVec_sub toBitVec_toISize toBitVec_toInt16 toBitVec_toInt32 toBitVec_toInt64 toBitVec_toUInt8 toBitVec_zero)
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
