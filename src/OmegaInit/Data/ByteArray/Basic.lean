module
public import Init.Data.ByteArray.Basic
public import OmegaInit.Data.ByteArray.Bootstrap
public import OmegaInit.GetElem

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (ByteArray.get.match_1)
end Omega
namespace Omega.ByteArray
export _root_.ByteArray (append_eq get instAppend instGetElemNatUInt8LtSize)
end Omega.ByteArray
