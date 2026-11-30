module
public import Init.Data.Array.Subarray
public import OmegaInit.Data.Array.Basic
public import OmegaInit.Data.Slice.Operations
public meta import OmegaInit.Prelude
public meta import OmegaInit.Tactics

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Std.Slice.Internal.SubarrayData.mk.congr_simp Std.Slice.Internal.SubarrayData.mk.inj Std.Slice.Internal.SubarrayData.mk.noConfusion Std.Slice.Internal.SubarrayData.mk.sizeOf_spec Std.Slice.size.eq_1 Subarray Subarray.all Subarray.allM Subarray.any Subarray.anyM Subarray.array Subarray.empty Subarray.findRev? Subarray.findRevM? Subarray.findSomeRevM? Subarray.foldr Subarray.foldrM Subarray.forM Subarray.forRevM Subarray.get Subarray.get! Subarray.getD Subarray.instEmptyCollection Subarray.instGetElemNatLtSizeSubarrayData Subarray.instInhabited Subarray.instSliceSizeSubarrayData Subarray.popFront Subarray.size_eq Subarray.size_le_array_size Subarray.start Subarray.start.eq_1 Subarray.start_le_stop Subarray.stop Subarray.stop.eq_1 Subarray.stop_le_array_size instSelfSliceSubarrayDataSubarray)
end Omega
namespace Omega.Array
export _root_.Array (toSubarray «term__[:_]» «term__[_:]» «term__[_:_]»)
end Omega.Array
namespace Omega.Std.Slice.Internal
export _root_.Std.Slice.Internal (SubarrayData)
end Omega.Std.Slice.Internal
namespace Omega.Std.Slice.Internal.SubarrayData
export _root_.Std.Slice.Internal.SubarrayData (array casesOn ctorIdx mk noConfusion noConfusionType rec recOn start start_le_stop stop stop_le_array_size)
end Omega.Std.Slice.Internal.SubarrayData
