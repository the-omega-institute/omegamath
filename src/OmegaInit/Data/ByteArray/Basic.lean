module
public import Init.Data.ByteArray.Basic
public import OmegaInit.Data.Array.Basic
public import OmegaInit.Data.ByteArray.Bootstrap
public import OmegaInit.GetElem

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (ByteArray.Iterator.curr'.match_1 ByteArray.Iterator.forward.match_1 ByteArray.Iterator.hasNext.eq_1 ByteArray.Iterator.remainingBytes.match_1 ByteArray.copySlice.eq_1 ByteArray.fastAppend.eq_1 ByteArray.findFinIdx?.loop ByteArray.findFinIdx?.loop.eq_def ByteArray.findIdx?.loop ByteArray.findIdx?.loop.eq_def ByteArray.foldlM.loop ByteArray.foldlM.loop.match_1 ByteArray.forIn.loop ByteArray.forIn.loop.match_1 ByteArray.forInUnsafe.loop.match_1 ByteArray.get!.match_1 ByteArray.get.match_1 ByteArray.set!.match_1 ByteArray.set.match_1 ByteArray.toList.loop ByteArray.toList.loop.eq_def ByteArray.uget.match_1 ByteArray.uset.match_1 ByteArray.usize.eq_1)
end Omega
namespace Omega.ByteArray
export _root_.ByteArray (Iterator append_eq beq copySlice decEq ext_iff extract fastAppend fastAppend_eq findFinIdx? findIdx? foldl foldlM foldlMUnsafe forIn forInUnsafe get get! hash instAppend instBEq instDecidableEq instEmptyCollection instForInUInt8OfMonad instGetElemNatUInt8LtSize instGetElemUSizeUInt8LtNatValToFinSize instHashable instInhabited isEmpty iter markLinear markLinear_eq mkIterator propagateMark propagateMark_eq set set! size_data toList uget uset usize)
end Omega.ByteArray
namespace Omega.ByteArray.Iterator
export _root_.ByteArray.Iterator (array casesOn curr' forward hasNext idx mk next' rec recOn remainingBytes)
end Omega.ByteArray.Iterator
