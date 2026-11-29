module
public import Init.Data.SInt.Basic
public import OmegaInit.Data.ToString.Extra
public import OmegaInit.Data.UInt.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (ISize Int16 Int32 Int64 Int8)
end Omega
namespace Omega.ISize
export _root_.ISize (casesOn maxValue minValue ofInt ofIntClamp ofIntLE ofUSize rec recOn toBitVec toInt toUSize)
end Omega.ISize
namespace Omega.Int16
export _root_.Int16 (casesOn instNeg instOfNat maxValue minValue neg ofInt ofIntClamp ofIntLE ofNat ofUInt16 rec recOn toBitVec toInt toUInt16)
end Omega.Int16
namespace Omega.Int32
export _root_.Int32 (casesOn instNeg instOfNat maxValue minValue neg ofInt ofIntClamp ofIntLE ofNat ofUInt32 rec recOn toBitVec toInt toUInt32)
end Omega.Int32
namespace Omega.Int64
export _root_.Int64 (casesOn instNeg instOfNat maxValue minValue neg ofInt ofIntClamp ofIntLE ofNat ofUInt64 rec recOn toBitVec toInt toUInt64)
end Omega.Int64
namespace Omega.Int8
export _root_.Int8 (casesOn instNeg instOfNat maxValue minValue neg ofInt ofIntClamp ofIntLE ofNat ofUInt8 rec recOn toBitVec toInt toUInt8)
end Omega.Int8
