module
public import Init.Data.ByteArray.Basic
public import OmegaInit.Data.ByteArray.Bootstrap
public import OmegaInit.GetElem

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (ByteArray.fastAppend.eq_1 ByteArray.foldlM.loop ByteArray.foldlM.loop.match_1 ByteArray.get!.match_1 ByteArray.get.match_1 ByteArray.set.match_1 ByteArray.toList.loop)
end Omega
namespace Omega.ByteArray
export _root_.ByteArray (append_eq copySlice ext_iff extract fastAppend fastAppend_eq foldl foldlM get get! instAppend instGetElemNatUInt8LtSize set toList)
end Omega.ByteArray
