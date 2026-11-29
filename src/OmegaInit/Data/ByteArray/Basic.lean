module
public import Init.Data.ByteArray.Basic
public import OmegaInit.Data.ByteArray.Bootstrap
public import OmegaInit.GetElem

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.ByteArray
export _root_.ByteArray (get instGetElemNatUInt8LtSize)
end Omega.ByteArray
namespace Omega.ByteArray.get
export _root_.ByteArray.get (match_1)
end Omega.ByteArray.get
