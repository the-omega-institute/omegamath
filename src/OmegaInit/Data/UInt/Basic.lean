module
public import Init.Data.UInt.Basic
public import OmegaInit.Data.BitVec.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (instOrOpUInt64 instShiftLeftUInt64)
end Omega
namespace Omega.UInt64
export _root_.UInt64 (lor mod shiftLeft)
end Omega.UInt64
